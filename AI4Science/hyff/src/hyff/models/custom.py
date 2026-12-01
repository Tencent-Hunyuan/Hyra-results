"""Base class and template for developing custom HyFF architectures.

Subclass :class:`CustomPotential` when prototyping a new interatomic potential
from scratch (instead of modifying ``l2_potential.py`` / ``efm_backbone.py``):

1. Set ``self.cutoff`` (interaction cutoff in Angstrom).
2. Implement ``forward(self, batch: dict) -> Tensor`` returning per-structure
   energies of shape ``(n_graphs,)`` in eV.
   ``batch`` always provides:
   - ``positions``: ``(N, 3)`` float32 coordinates (with ``requires_grad=True`` during force computation)
   - ``atomic_numbers``: ``(N,)`` int64 atomic numbers ``1..83``
   - ``edge_index``: ``(2, E)`` int64 directed edges ``sender -> receiver`` within ``self.cutoff``
   - ``shifts``: ``(E, 3)`` float32 periodic lattice translation vectors (present when periodic)
   - ``batch``: ``(N,)`` int64 graph index per atom
   - ``ptr``: ``(n_graphs + 1,)`` int64 cumulative atom offsets
   - ``n_atoms``: ``(n_graphs,)`` float32 atom counts per structure
   - ``total_charge``: ``(n_graphs,)`` float32 total molecular charge ``Q``
   - ``multiplicity``: ``(n_graphs,)`` int64 spin multiplicity ``2S + 1``
3. Reference ``"model_id": "hyff.models.<your_module>:build_model"`` in your training
   JSON config (or call :func:`hyff.models.factory.register_model`).

Custom potentials support ``hyff train``, ``hyff finetune`` (including per-element
least-squares offset refitting) and single-structure prediction with ``hyff.load``.
"""
from __future__ import annotations

import math
import torch
from torch import nn

from hyff.graph import PeriodicEdges, lattice_translation, radius_edges


class CustomPotential(nn.Module):
    """Minimal conservative potential base class compatible with all HyFF training & reference MD APIs."""

    architecture = 'hyff_custom_potential'

    def __init__(self, cutoff: float = 6.0, *, max_z: int = 118, include_element_offset: bool = True):
        super().__init__()
        if not (math.isfinite(cutoff) and cutoff > 0):
            raise ValueError('cutoff must be a positive finite radius in Angstrom')
        self.cutoff = float(cutoff)
        if include_element_offset:
            self.element_offset = nn.Embedding(max_z + 1, 1)
            nn.init.zeros_(self.element_offset.weight)
        else:
            self.element_offset = None

    def energy(self, batch: dict, edges=None) -> torch.Tensor:
        """Evaluate total potential energy ``(n_graphs,)`` in eV from ``batch`` and ``edges``."""
        if edges is None:
            edges = radius_edges(batch, self.cutoff)
        inputs = dict(batch)
        if isinstance(edges, PeriodicEdges):
            inputs['edge_index'] = edges.edge_index
            inputs['shifts'] = lattice_translation(
                inputs, edges.unit_shifts, edges.edge_index[1], inputs['positions'].dtype,
            )
        else:
            inputs['edge_index'] = edges
        graph_energy = self(inputs)
        if self.element_offset is not None:
            atom_offsets = self.element_offset(inputs['atomic_numbers']).squeeze(-1)
            offset_sum = graph_energy.new_zeros(graph_energy.shape)
            offset_sum.index_add_(0, inputs['batch'], atom_offsets.to(graph_energy.dtype))
            graph_energy = graph_energy + offset_sum
        from hyff.weights import add_energy_reference
        return add_energy_reference(self, graph_energy, inputs['atomic_numbers'], inputs['batch'])


class PrototypeInvariantMPNN(CustomPotential):
    """Minimal runnable example of a custom message-passing potential for R&D prototyping."""

    def __init__(self, hidden: int = 64, interactions: int = 3, n_rbf: int = 24, cutoff: float = 5.0):
        super().__init__(cutoff=cutoff)
        self.hidden = int(hidden)
        self.n_rbf = int(n_rbf)
        self.embedding = nn.Embedding(119, self.hidden)
        self.state_proj = nn.Linear(2, self.hidden, bias=False)
        nn.init.zeros_(self.state_proj.weight)
        centers = torch.linspace(0.5, float(cutoff), self.n_rbf)
        self.register_buffer('rbf_centers', centers)
        self.rbf_width = float(cutoff) / max(1, self.n_rbf)
        self.edge_mlps = nn.ModuleList([
            nn.Sequential(nn.Linear(2 * self.hidden + self.n_rbf, self.hidden), nn.SiLU(), nn.Linear(self.hidden, self.hidden))
            for _ in range(interactions)
        ])
        self.update_norms = nn.ModuleList([nn.LayerNorm(self.hidden) for _ in range(interactions)])
        self.update_mlps = nn.ModuleList([
            nn.Sequential(nn.Linear(self.hidden, self.hidden), nn.SiLU(), nn.Linear(self.hidden, self.hidden))
            for _ in range(interactions)
        ])
        self.readout_norm = nn.LayerNorm(self.hidden)
        self.readout = nn.Linear(self.hidden, 1)

    def forward(self, batch: dict) -> torch.Tensor:
        pos = batch['positions']
        z = batch['atomic_numbers']
        src, dst = batch['edge_index'][0], batch['edge_index'][1]
        disp = pos[src] - pos[dst]
        if 'shifts' in batch:
            disp = disp + batch['shifts']
        valid = src != dst
        if 'shifts' in batch:
            valid = valid | (batch['shifts'] != 0).any(dim=-1)
        safe_disp = torch.where(valid[:, None], disp, torch.ones_like(disp))
        dist = torch.linalg.vector_norm(safe_disp, dim=-1).clamp_min(1e-8)

        # Smooth cosine cutoff envelope -> exact C^1 conservative forces
        u = (dist / self.cutoff).clamp(0.0, 1.0)
        env = 0.5 * (1.0 + torch.cos(math.pi * u)) * valid.to(dist.dtype) * (dist < self.cutoff).to(dist.dtype)
        rbf = torch.exp(-((dist[:, None] - self.rbf_centers[None, :]) / self.rbf_width).square())

        n_graphs = batch['ptr'].numel() - 1
        counts = (batch['ptr'][1:] - batch['ptr'][:-1]).to(pos.dtype).clamp_min(1.0)
        q = batch.get('total_charge', pos.new_zeros(n_graphs)).to(pos.dtype) / counts
        m = (batch.get('multiplicity', torch.ones(n_graphs, device=pos.device)).to(pos.dtype) - 1.0) / counts
        h = self.embedding(z) + self.state_proj(torch.stack([q, m], dim=-1))[batch['batch']]

        for edge_mlp, norm, upd_mlp in zip(self.edge_mlps, self.update_norms, self.update_mlps):
            msg_in = torch.cat([h[src], h[dst], rbf], dim=-1)
            msg = edge_mlp(msg_in) * env[:, None]
            agg = h.new_zeros(h.shape)
            agg.index_add_(0, dst, msg)
            h = h + upd_mlp(norm(h + agg))

        atom_e = self.readout(self.readout_norm(h)).squeeze(-1)
        out = atom_e.new_zeros((n_graphs,))
        out.index_add_(0, batch['batch'], atom_e)
        return out


def build_prototype_model(config: dict) -> PrototypeInvariantMPNN:
    return PrototypeInvariantMPNN(
        hidden=config.get('hidden', 64),
        interactions=config.get('interactions', 3),
        n_rbf=config.get('n_rbf', 24),
        cutoff=config.get('cutoff', 5.0),
    )
