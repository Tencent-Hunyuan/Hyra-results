"""Batched, differentiable Gaussian Ewald and periodic BJ dispersion.

Cells contain lattice vectors in ROWS; positions are Cartesian Angstroms.
Energies are eV per graph.  Electrostatics use the same zero-k / tin-foil,
kernel-consistent neutralizing background as ``GaussianSPME(split=None)``:

    E / k_e = (4 pi / V) sum_{half k != 0} exp(-sigma^2 k^2/2) |S(k)|^2/k^2
              - sum(q^2)/(sigma sqrt(2 pi))
              - sum(|mu|^2)/(3 sigma^3 sqrt(2 pi))
    S(k) = sum_i (q_i + i k.mu_i) exp(i k.r_i).

The self term follows K(r)=erf(r/(sqrt(2)*sigma))/r.  An atomic density
width convention would give a different self term; do not mix the two.
There is no separate real-space sum or background correction when split=sigma.
The element-width edge correction and QEq charging penalty belong to the caller.

Topology construction is vectorized over crystals on CPU, with bounded work
tiles rather than a maximum-sized box shared by all graphs.  Integer basis
reduction avoids large candidate boxes for strongly sheared cell bases.  The
only Python loops traverse basis-reduction iterations or bounded work tiles,
never crystals.  Topology construction synchronizes if cells reside on CUDA;
include that cost when timing a fresh training batch.  Reusing topology is
optional and must not reuse detached geometric factors.

A hard reciprocal cutoff is piecewise differentiable.  Cell and position
derivatives are exact derivatives of the retained finite sum, away from mode
crossings.  The default cutoff is 5.5 A^-1 at sigma=1.15 A.  See the verification
table for truncation and SPME mesh errors rather than assuming either is zero.
"""
from __future__ import annotations

from dataclasses import dataclass
import math

import torch

COULOMB_EV_A = 14.39964547842567
SQRT_2PI = math.sqrt(2.0 * math.pi)


@dataclass(frozen=True)
class ReciprocalTopology:
    """Discrete half-space modes; all cell-dependent floats are recomputed.

    ``basis`` is an integer unimodular row transformation. ``modes`` refer to
    that reduced basis. A supplied topology defines a fixed finite sum: rebuild
    it when cells change enough to change the desired cutoff sphere.
    """

    modes: torch.Tensor
    graph_idx: torch.Tensor
    basis: torch.Tensor
    k_cut: float
    candidates: int

    def to(self, device: torch.device | str) -> "ReciprocalTopology":
        return ReciprocalTopology(self.modes.to(device), self.graph_idx.to(device),
                                  self.basis.to(device), self.k_cut, self.candidates)


def _positive(value: float, name: str) -> float:
    value = float(value)
    if not math.isfinite(value) or value <= 0:
        raise ValueError(f"{name} must be finite and positive")
    return value


def _reduce_basis(cell: torch.Tensor) -> tuple[torch.Tensor, torch.Tensor]:
    """Batched integer row reduction (selection only, no autograd geometry)."""
    basis = torch.eye(3, dtype=cell.dtype).expand(len(cell), 3, 3).clone()
    reduced = cell.clone()
    # Each operation is a row permutation or integer row subtraction, hence
    # unimodular even if the bounded reduction ends before a minimal basis.
    for _ in range(32):
        previous = basis.clone()
        order = reduced.square().sum(-1).argsort(dim=1, stable=True)
        basis = basis.gather(1, order[..., None].expand(-1, -1, 3))
        reduced = basis @ cell
        for j, i in ((1, 0), (2, 1), (2, 0)):
            multiple = ((reduced[:, j] * reduced[:, i]).sum(-1)
                        / reduced[:, i].square().sum(-1)).round()
            basis[:, j] -= multiple[:, None] * basis[:, i]
            reduced[:, j] -= multiple[:, None] * reduced[:, i]
        if torch.equal(basis, previous):
            break
    return basis.to(torch.long), basis @ cell


@torch.no_grad()
def build_reciprocal_topology(
    cell: torch.Tensor, k_cut: float, *, candidate_tile: int = 131072,
    reduce_basis: bool = True, max_modes: int = 4_000_000,
) -> ReciprocalTopology:
    """Select all half-space modes inside each graph's reciprocal sphere.

    |n_i| <= k_cut |a_i|/(2 pi) follows from n_i=k.a_i/(2 pi), also for
    triclinic cells. CSR offsets enumerate each graph's OWN integer box.
    Candidate tiles bound temporary memory independently of basis skew.
    ``max_modes`` rejects an intrinsically oversized problem before allocation
    of its atom-mode products; it does not truncate the physical sum.
    """
    k_cut = _positive(k_cut, "k_cut")
    if cell.ndim != 3 or cell.shape[1:] != (3, 3) or len(cell) == 0:
        raise ValueError("cell must have shape [B, 3, 3] with B > 0")
    if candidate_tile < 1 or max_modes < 1:
        raise ValueError("candidate_tile and max_modes must be positive")
    work = cell.detach().to(device="cpu", dtype=torch.float64)
    determinants = torch.linalg.det(work)
    if not bool(torch.isfinite(work).all() & torch.isfinite(determinants).all()
                & determinants.ne(0).all()):
        raise ValueError("cells must be finite and nonsingular")
    if reduce_basis:
        basis, reduced = _reduce_basis(work)
    else:
        basis = torch.eye(3, dtype=torch.long).expand(len(work), 3, 3).clone()
        reduced = work
    inverse = torch.linalg.inv(reduced)
    bounds = torch.floor(k_cut * reduced.norm(dim=-1) / (2 * math.pi) + 1e-12).long()
    sides = 2 * bounds + 1
    box_sizes = sides.prod(-1)
    if bool((box_sizes <= 0).any()):
        raise ValueError("reciprocal candidate box exceeds integer range")
    ends = box_sizes.cumsum(0)
    starts = ends - box_sizes
    total = int(ends[-1])
    pieces, owners, retained = [], [], 0
    for start in range(0, total, candidate_tile):
        linear = torch.arange(start, min(start + candidate_tile, total))
        graphs = torch.searchsorted(ends, linear, right=True)
        local = linear - starts[graphs]
        size = sides[graphs]
        integers = torch.stack((local // (size[:, 1] * size[:, 2]),
                                (local // size[:, 2]) % size[:, 1],
                                local % size[:, 2]), -1) - bounds[graphs]
        x, y, z = integers.unbind(-1)
        half = (x > 0) | ((x == 0) & (y > 0)) | ((x == 0) & (y == 0) & (z > 0))
        integers, graphs = integers[half], graphs[half]
        k = 2 * math.pi * torch.bmm(integers.double()[:, None],
                                     inverse[graphs].transpose(1, 2)).squeeze(1)
        keep = k.square().sum(-1) <= k_cut * k_cut * (1 + 8e-15)
        integers, graphs = integers[keep], graphs[keep]
        retained += len(graphs)
        if retained > max_modes:
            raise ValueError(f"reciprocal sum exceeds max_modes={max_modes}; use a mesh solver")
        pieces.append(integers)
        owners.append(graphs)
    topology = ReciprocalTopology(torch.cat(pieces), torch.cat(owners), basis, k_cut, total)
    return topology.to(cell.device)


def _layout(batch_idx: torch.Tensor, n_graphs: int) -> tuple[torch.Tensor, torch.Tensor, torch.Tensor]:
    if batch_idx.ndim != 1 or batch_idx.dtype != torch.long:
        raise ValueError("batch_idx must be a one-dimensional int64 tensor")
    counts = torch.bincount(batch_idx, minlength=n_graphs)
    if len(counts) != n_graphs:
        raise ValueError("batch_idx contains a graph outside n_graphs")
    atoms = torch.argsort(batch_idx, stable=True)
    starts = counts.cumsum(0) - counts
    return atoms, counts, starts


def _working_dtype(*values: torch.Tensor | None) -> torch.dtype:
    return torch.float64 if any(v is not None and v.dtype == torch.float64 for v in values) else torch.float32


def _mode_tiles(owners: torch.Tensor, counts: torch.Tensor, budget: int):
    """Pack whole modes by their actual atom counts, not the largest crystal."""
    prefix = torch.cat((counts.new_zeros(1), counts[owners].cumsum(0))).cpu()
    start = 0
    while start < len(owners):
        end = int(torch.searchsorted(prefix, prefix[start] + budget, right=True)) - 1
        # One mode of a graph larger than budget necessarily exceeds budget.
        end = max(start + 1, end)
        yield start, end
        start = end


def batched_periodic_ewald_energy(
    pos: torch.Tensor, cell: torch.Tensor, q: torch.Tensor, batch_idx: torch.Tensor,
    n_graphs: int, sigma: float = 1.15, k_cut: float | None = None,
    mu: torch.Tensor | None = None, *, topology: ReciprocalTopology | None = None,
    max_pairs_per_tile: int = 262144,
) -> torch.Tensor:
    """Per-graph Gaussian electrostatic energy, including optional dipoles.

    Fully differentiable in pos, cell, q and mu, including double backward.
    Sorting supports interleaved atom batches and empty graphs. ``mu`` is a
    Cartesian dipole in e*A; the caller decides its strain response. There is
    no loop over graphs and no interaction between different graphs.
    ``max_pairs_per_tile`` bounds temporary products; autograd storage still
    scales with the total number of atom-mode interactions.
    """
    sigma = _positive(sigma, "sigma")
    k_cut = _positive(6.325 / sigma if k_cut is None else k_cut, "k_cut")
    if pos.shape != (len(q), 3) or cell.shape != (n_graphs, 3, 3) or batch_idx.shape != q.shape:
        raise ValueError("expected pos [N,3], cell [B,3,3], q and batch_idx [N]")
    if mu is not None and mu.shape != pos.shape:
        raise ValueError("mu must have shape [N,3]")
    if max_pairs_per_tile < 1:
        raise ValueError("max_pairs_per_tile must be positive")
    atoms, counts, starts = _layout(batch_idx, n_graphs)
    if topology is None:
        topology = build_reciprocal_topology(cell, k_cut)
    if topology.basis.shape != cell.shape or topology.modes.device != pos.device:
        raise ValueError("topology must match the batch size and device")
    if not math.isclose(topology.k_cut, k_cut, rel_tol=1e-12):
        raise ValueError("topology and requested k_cut differ")
    dtype = _working_dtype(pos, cell, q, mu)
    # Only integer topology is detached. Both inverse and volume remain live.
    reduced = topology.basis.double() @ cell.double()
    inverse = torch.linalg.inv_ex(reduced)[0]
    volume = torch.linalg.det(cell.double()).abs()
    fractional = torch.bmm(pos.double()[:, None], inverse[batch_idx]).squeeze(1)
    fractional = fractional - fractional.detach().floor()
    self_atom = -q.double().square() / (sigma * SQRT_2PI)
    if mu is not None:
        self_atom = self_atom - mu.double().square().sum(-1) / (3 * sigma ** 3 * SQRT_2PI)
    energy = q.new_zeros(n_graphs, dtype=torch.float64).index_add(0, batch_idx, self_atom)
    # Keep well-defined zero derivatives even for tiny cells with no modes.
    energy = energy + (pos.sum().double() + cell.sum().double()) * 0
    for start, end in _mode_tiles(topology.graph_idx, counts, max_pairs_per_tile):
        integers = topology.modes[start:end]
        owners = topology.graph_idx[start:end]
        k = 2 * math.pi * torch.bmm(integers.double()[:, None],
                                     inverse[owners].transpose(1, 2)).squeeze(1)
        k2 = k.square().sum(-1)
        sizes = counts[owners]
        pair_starts = sizes.cumsum(0) - sizes
        mode = torch.repeat_interleave(torch.arange(len(owners), device=pos.device), sizes)
        local_atom = torch.arange(len(mode), device=pos.device) - pair_starts[mode]
        atom = atoms[starts[owners[mode]] + local_atom]
        cycles = (fractional[atom] * integers[mode]).sum(-1)
        # Reduce the phase in FP64 before FP32 trigonometry for long cells.
        phase = ((cycles - cycles.detach().round()) * (2 * math.pi)).to(dtype)
        cosine, sine = phase.cos(), phase.sin()
        real, imag = q[atom].to(dtype) * cosine, q[atom].to(dtype) * sine
        if mu is not None:
            projection = (mu[atom].to(dtype) * k[mode].to(dtype)).sum(-1)
            real, imag = real - projection * sine, imag + projection * cosine
        sf_real = q.new_zeros(len(owners), dtype=dtype).index_add(0, mode, real)
        sf_imag = q.new_zeros(len(owners), dtype=dtype).index_add(0, mode, imag)
        weight = (4 * math.pi / volume[owners]) * torch.exp(-.5 * sigma ** 2 * k2) / k2
        per_mode = weight * (sf_real.double().square() + sf_imag.double().square())
        energy = energy.index_add(0, owners, per_mode)
    return COULOMB_EV_A * energy


def _unordered_pairs(batch_idx: torch.Tensor, n_graphs: int) -> tuple[torch.Tensor, torch.Tensor]:
    atoms, counts, starts = _layout(batch_idx, n_graphs)
    sizes = counts.square()
    offsets = sizes.cumsum(0) - sizes
    owners = torch.repeat_interleave(torch.arange(n_graphs, device=batch_idx.device), sizes)
    local = torch.arange(len(owners), device=batch_idx.device) - offsets[owners]
    n = counts[owners]
    i, j = local // n, local % n
    keep = i < j
    owners, i, j = owners[keep], i[keep], j[keep]
    return atoms[starts[owners] + i], atoms[starts[owners] + j]


def batched_periodic_dispersion_energy(
    pos: torch.Tensor, cell: torch.Tensor, b6: torch.Tensor, batch_idx: torch.Tensor,
    n_graphs: int, *, s6: torch.Tensor | float = .85, r0: float = 3.8,
    r_cut: float = 9.5, switch_width: float = 1.5,
    edge_index: torch.Tensor | None = None, edge_cell_shifts: torch.Tensor | None = None,
    edge_valid: torch.Tensor | None = None, edge_cutoff: float | None = None,
) -> torch.Tensor:
    """BJ pair energy plus -2*pi*s6*(sum b)^2/(3*V*r_cut^3).

    Without edges, uses unordered intra-graph pairs and fractional-coordinate
    rounding, exactly the existing SPME MD convention. This convention is NOT
    a full periodic image sum, nor always the closest image in a skewed cell.
    It is kept explicitly for train/inference parity; its tail is the existing
    continuum approximation, not an exact BJ lattice sum.

    With edges, accepts a complete directed cutoff neighbor list (including
    both directions and nonzero self images), and INTEGER lattice shifts.
    ``edge_cutoff >= r_cut`` is mandatory: shorter model edges silently omit
    dispersion pairs otherwise. The caller owns neighbor-list completeness.
    The same function can thus evaluate an image-complete cutoff sum. All cell
    shifts and the volume are live autograd tensors, also for double backward.
    """
    r_cut, r0 = _positive(r_cut, "r_cut"), _positive(r0, "r0")
    switch_width = _positive(switch_width, "switch_width")
    if switch_width > r_cut:
        raise ValueError("switch_width must not exceed r_cut")
    if pos.shape != (len(b6), 3) or cell.shape != (n_graphs, 3, 3) or batch_idx.shape != b6.shape:
        raise ValueError("expected pos [N,3], cell [B,3,3], b6 and batch_idx [N]")
    geometry = cell.double()
    if edge_index is None:
        if any(v is not None for v in (edge_cell_shifts, edge_valid, edge_cutoff)):
            raise ValueError("edge metadata requires edge_index")
        src, dst = _unordered_pairs(batch_idx, n_graphs)
        owners = batch_idx[dst]
        displacement = pos[src].double() - pos[dst].double()
        inverse = torch.linalg.inv_ex(geometry)[0]
        frac = torch.bmm(displacement.detach()[:, None], inverse.detach()[owners]).squeeze(1)
        images = frac.round()
        displacement = displacement - torch.bmm(images[:, None], geometry[owners]).squeeze(1)
        factor = 1.0
    else:
        if edge_cutoff is None or edge_cutoff < r_cut:
            raise ValueError("a complete directed edge list with edge_cutoff >= r_cut is required")
        if edge_index.ndim != 2 or edge_index.shape[0] != 2:
            raise ValueError("edge_index must have shape [2,E]")
        if edge_cell_shifts is None or edge_cell_shifts.shape != (edge_index.shape[1], 3):
            raise ValueError("edge_cell_shifts [E,3] is required for periodic cutoff edges")
        if edge_cell_shifts.is_floating_point():
            raise ValueError("edge_cell_shifts must contain integer lattice coordinates")
        if edge_valid is not None:
            edge_index, edge_cell_shifts = edge_index[:, edge_valid], edge_cell_shifts[edge_valid]
        src, dst = edge_index
        owners = batch_idx[dst]
        valid = (src != dst) | edge_cell_shifts.ne(0).any(-1)
        src, dst, owners, shifts = src[valid], dst[valid], owners[valid], edge_cell_shifts[valid]
        displacement = (pos[src].double() - pos[dst].double()
                        + torch.bmm(shifts.double()[:, None], geometry[owners]).squeeze(1))
        factor = .5
    r2 = displacement.square().sum(-1).clamp_min(1e-8)
    u = ((r_cut - r2.sqrt()) / switch_width).clamp(0, 1)
    switch = u.pow(3) * (10 - 15 * u + 6 * u.square())
    s6 = torch.as_tensor(s6, dtype=torch.float64, device=pos.device)
    pairs = -factor * s6 * b6[src].double() * b6[dst].double() * switch / (r2.pow(3) + r0 ** 6)
    energy = b6.new_zeros(n_graphs, dtype=torch.float64).index_add(0, owners, pairs)
    total_b = b6.new_zeros(n_graphs, dtype=torch.float64).index_add(0, batch_idx, b6.double())
    volume = torch.linalg.det(geometry).abs()
    tail = -2 * math.pi * s6 * total_b.square() / (3 * volume * r_cut ** 3)
    return energy + tail + pos.sum().double() * 0
