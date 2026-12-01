"""Next-Gen HyFF Molecular Foundation Force Field (`HyFF-Next-Mol` / `NextMolPotential`).

Designed from first-hand H20 profiling & `OMol25`/`MolLR25`/`Transition1x` error diagnosis to break
Gen-1's `moderato (3.97 ms, 16.6 meV/A) -> andante (29.1 ms, 7.77 meV/A)` speed cliff and fix Gen-1
`largo`'s collapsed electrostatics + open-shell/charged dilution + Pauli-wall core-overlap blowup:

1. **Cutoff Compression (`8.0 A -> 5.0 A`, `4.03x` Fewer Outer Edges) + Active Physical Long-Range**:
   Local equivariant blocks operate on compact multi-scale shells (e.g. `[3.6, 4.2, 5.0, 5.0]`),
   while `PhysicalLongRangeModule` (`next_mol_lr.py`) captures true `5..infinity A` electrostatics
   (softness-weighted exact QEq + zero-real-space SPME in periodic MD) + BJ London dispersion +
   optional `l=1` atomic dipoles.
2. **Compact Edge Transport + Heavy `O(N)` Equivariant Node Architecture**:
   Moves multi-layer nonlinear channel mixing from `E ~ 50N-200N` edges onto `N` atoms via:
   - Bidirectional Sender + Receiver + Bessel-Radial gated 7-path `l <= 2` Cartesian message passing
   - Optional zero-sync (`no torch.nonzero`) single-layer `StaticProjectorEFM` (`mmax=1`) ONLY on
     short inner covalent/H-bond shells (`<= 4.2 A`) and/or `StaticAngularBranch` (`l=3, 4` harmonics)
   - Stabilized (`asinh`) 5-invariant Clebsch-Gordan node updates + stacked `L2AtomicRefinement`
   - Choice of ultra-fast 2D `ChemSwiGLU` or `HybridMuon`-orthogonalized 3D `BatchedChemMoE` (`K=4..8`
     stacked `(K, D_in, 2*D_ff)` basis experts executed as two pure 2D cuBLAS GEMMs, zero Python loops!)
3. **Per-Block Undiluted Charge & Spin Graph-Softmax Attention (`ElectronicStateAttention`)**:
   Fixes Gen-1's `9.2x` open-shell and `3.2x` charged E MAE degradation caused by `[Q/N, (M-1)/N]`
   dilution in 100-350 atom complexes by localizing `sum_i q_i^attn = Q` and `sum_i s_i^attn = 2S`
   at every block.
4. **Exact Parameter-Free C2-Switched ZBL Nuclear Repulsion (`r < 0.65 * (R_cov_i + R_cov_j)`)**:
   Eliminates Gen-1 `andante`'s `2,732 eV/A` Pauli core-overlap blowup while remaining identically
   zero (`0.0 eV`) at all equilibrium covalent and `Transition1x` bond lengths.
5. **CUDA-Graph & TorchInductor Frozen-Inference Acceleration**:
   Zero dynamic `torch.nonzero` shapes, zero host syncs inside forward; optional TorchInductor
   kernel fusion of frozen edge/node contractions when `requires_grad == False` so
   `create_engine("reference_cuda_graph", ...)` and `hyff.Simulation` run fast out of the box.
"""
from __future__ import annotations

import math
from typing import Mapping

import torch
from torch import nn
import torch.nn.functional as F

from hyff.models.angular_branch import harmonics_l3, harmonics_l4
from hyff.models.base_model import install as install_fp64_layernorm
from hyff.models.custom import CustomPotential
from hyff.models.electronic_embedding import graph_atom_softmax
from hyff.models.l2_potential import (
    L2AtomicRefinement,
    RadialBasis,
    _channel_tensor_square,
    _channel_tensor_vector,
    _channel_vector_tensor,
    _linear,
    _quadrupole,
    _tensor_dot_direction,
    _vector_tensor_product,
    smooth_switch,
)
from hyff.models.next_mol_lr import COULOMB_EV_A, COVALENT_RADII_A, PhysicalLongRangeModule

BOHR_A = 0.529177210903
ZBL_A0_PREF = 0.8854 * BOHR_A


def _build_ptable_luts(max_z: int = 118):
    period = torch.zeros(max_z + 1, dtype=torch.long)
    group = torch.zeros(max_z + 1, dtype=torch.long)
    block = torch.zeros(max_z + 1, dtype=torch.long)
    priors = torch.zeros((max_z + 1, 4), dtype=torch.float32)
    row_bounds = [(1, 2, 1), (3, 10, 2), (11, 18, 3), (19, 36, 4), (37, 54, 5), (55, 86, 6), (87, 118, 7)]
    for z in range(1, max_z + 1):
        p = 7
        for lo, hi, r in row_bounds:
            if lo <= z <= hi:
                p = r
                break
        period[z] = p
        if z == 1:
            g, b, val = 1, 1, 1
        elif z == 2:
            g, b, val = 18, 1, 2
        elif p in (2, 3):
            idx = z - (2 if p == 2 else 10)
            g = idx if idx <= 2 else idx + 10
            b = 1 if idx <= 2 else 2
            val = idx
        elif p in (4, 5):
            idx = z - (18 if p == 4 else 36)
            g = idx
            b = 1 if idx <= 2 else (3 if idx <= 12 else 2)
            val = idx
        elif p == 6:
            if z <= 56:
                g, b, val = z - 54, 1, z - 54
            elif 57 <= z <= 71:
                g, b, val = 19, 4, z - 54
            else:
                g = z - 68
                b = 3 if g <= 12 else 2
                val = g
        else:
            if z <= 88:
                g, b, val = z - 86, 1, z - 86
            elif 89 <= z <= 103:
                g, b, val = 20, 4, z - 86
            else:
                g = min(18, z - 100)
                b = 3 if g <= 12 else 2
                val = g
        group[z] = g
        block[z] = b
        rcov = COVALENT_RADII_A[z]
        priors[z, 0] = rcov / 2.5
        priors[z, 1] = z / 100.0
        priors[z, 2] = (z ** 0.23) / 3.0
        priors[z, 3] = val / 18.0
    return period, group, block, priors


class MolChemicalEmbedding(nn.Module):
    """Factorized Periodic-Table + per-element embedding across Z = 1..118."""

    def __init__(self, chem_dim: int = 64, max_z: int = 118):
        super().__init__()
        self.chem_dim = int(chem_dim)
        self.max_z = int(max_z)
        period, group, block, priors = _build_ptable_luts(self.max_z)
        self.register_buffer("period_lut", period, persistent=False)
        self.register_buffer("group_lut", group, persistent=False)
        self.register_buffer("block_lut", block, persistent=False)
        self.register_buffer("priors_lut", priors, persistent=False)

        self.elem_emb = nn.Embedding(self.max_z + 1, self.chem_dim)
        self.period_emb = nn.Embedding(8, self.chem_dim)
        self.group_emb = nn.Embedding(21, self.chem_dim)
        self.block_emb = nn.Embedding(5, self.chem_dim)
        self.prior_proj = _linear(4, self.chem_dim, bias=True)
        nn.init.normal_(self.elem_emb.weight, std=0.10)
        nn.init.normal_(self.period_emb.weight, std=0.16)
        nn.init.normal_(self.group_emb.weight, std=0.16)
        nn.init.normal_(self.block_emb.weight, std=0.12)

    def forward(self, z: torch.Tensor) -> torch.Tensor:
        zc = z.clamp(0, self.max_z)
        return (
            self.elem_emb(zc)
            + self.period_emb(self.period_lut[zc])
            + self.group_emb(self.group_lut[zc])
            + self.block_emb(self.block_lut[zc])
            + self.prior_proj(self.priors_lut[zc])
        )


class BesselGaussianRBF(nn.Module):
    """Orthonormal spherical-Bessel + short-range Gaussian radial basis with C2 envelope."""

    def __init__(self, count: int = 32, cutoff: float = 5.0, switch_width: float = 1.0):
        super().__init__()
        self.count = int(count)
        self.cutoff = float(cutoff)
        self.switch_width = float(min(switch_width, cutoff))
        n_bessel = count // 2
        n_gauss = count - n_bessel
        freqs = math.pi * torch.arange(1, n_bessel + 1, dtype=torch.float32) / self.cutoff
        # Log-spaced Gaussian centers concentrated at covalent / H-bond regime [0.65, cutoff]
        centers = torch.exp(torch.linspace(math.log(0.65), math.log(self.cutoff), n_gauss))
        widths = 0.35 * centers
        self.register_buffer("freqs", freqs, persistent=False)
        self.register_buffer("centers", centers, persistent=False)
        self.register_buffer("inv_widths", 1.0 / widths, persistent=False)
        self.norm = math.sqrt(2.0 / self.cutoff)

    def forward(self, distance: torch.Tensor) -> torch.Tensor:
        d = distance.clamp_min(1.0e-6)[:, None]
        bessel = self.norm * torch.sin(self.freqs[None, :] * d) / d
        gauss = torch.exp(-((d - self.centers[None, :]) * self.inv_widths[None, :]).square())
        env = smooth_switch(distance, self.cutoff, self.switch_width) * (distance < self.cutoff).to(distance.dtype)
        return torch.cat((bessel, gauss), dim=-1) * env[:, None]


class ZBLShortRangeRepulsion(nn.Module):
    """Exact parameter-free C2-switched ZBL nuclear repulsion active only at core overlap."""

    def __init__(self, max_z: int = 118, outer_cov_scale: float = 0.65, switch_fraction: float = 0.40, max_cutoff: float = 5.0):
        super().__init__()
        self.outer_cov_scale = float(outer_cov_scale)
        self.switch_fraction = float(switch_fraction)
        self.max_cutoff = float(max_cutoff)
        rcov = torch.tensor(COVALENT_RADII_A[: max_z + 1], dtype=torch.float32)
        zf = torch.arange(0, max_z + 1, dtype=torch.float32)
        zpow = zf.clamp_min(1.0).pow(0.23)
        self.register_buffer("rcov", rcov, persistent=False)
        self.register_buffer("z_float", zf, persistent=False)
        self.register_buffer("z_pow", zpow, persistent=False)
        self.register_buffer("zbl_c", torch.tensor([0.18175, 0.50986, 0.28022, 0.02817], dtype=torch.float32), persistent=False)
        self.register_buffer("zbl_d", torch.tensor([3.19980, 0.94229, 0.40290, 0.20162], dtype=torch.float32), persistent=False)

    def forward(self, z_src: torch.Tensor, z_dst: torch.Tensor, distance: torch.Tensor, valid: torch.Tensor) -> torch.Tensor:
        r_cut = (self.outer_cov_scale * (self.rcov[z_src] + self.rcov[z_dst])).clamp(0.4, self.max_cutoff).to(distance.dtype)
        width = (self.switch_fraction * r_cut).clamp_min(0.15)
        active = valid & (distance < r_cut)
        sw = smooth_switch(distance, r_cut, width) * active.to(distance.dtype)
        d_safe = torch.where(active, distance.clamp_min(0.05), torch.ones_like(distance))
        zi = self.z_float[z_src].to(distance.dtype)
        zj = self.z_float[z_dst].to(distance.dtype)
        a_ij = (ZBL_A0_PREF / (self.z_pow[z_src] + self.z_pow[z_dst])).to(distance.dtype)
        x = (d_safe / a_ij)[:, None]
        phi = (self.zbl_c.to(distance.dtype)[None, :] * torch.exp(-self.zbl_d.to(distance.dtype)[None, :] * x)).sum(dim=-1)
        return 0.5 * COULOMB_EV_A * (zi * zj / d_safe) * phi * sw


class ElectronicStateAttention(nn.Module):
    """Static-shape graph-softmax localizer of undiluted total charge `Q` and spin `2S = M - 1`."""

    def __init__(self, hidden: int, chem_dim: int, attn_hidden: int = 16):
        super().__init__()
        self.hidden = int(hidden)
        self.norm = nn.LayerNorm(self.hidden)
        self.score_mlp = nn.Sequential(
            _linear(self.hidden + chem_dim + 3, attn_hidden),
            nn.SiLU(),
            _linear(attn_hidden, 2),
        )
        self.inject = nn.Linear(2, 2 * self.hidden, bias=False)
        nn.init.zeros_(self.inject.weight)

    def forward(
        self,
        scalar: torch.Tensor,
        chem: torch.Tensor,
        batch_idx: torch.Tensor,
        totals_qm: torch.Tensor,
        graph_state_per_atom: torch.Tensor,
        n_graphs: int,
    ) -> tuple[torch.Tensor, torch.Tensor]:
        ns = self.norm(scalar)
        logits = self.score_mlp(torch.cat((ns, chem, graph_state_per_atom), dim=-1))
        if n_graphs == 1:
            weights = F.softmax(logits, dim=0)
            alloc = weights * totals_qm
        else:
            weights = graph_atom_softmax(logits, batch_idx, n_graphs)
            alloc = weights * totals_qm.index_select(0, batch_idx)  # exact sum_i alloc == [Q_g, M_g - 1]
        gamma, beta = self.inject(alloc).chunk(2, dim=-1)
        return scalar * (1.0 + torch.tanh(gamma) * 0.25) + beta, alloc


class ChemSwiGLUMLP(nn.Module):
    """Fast static-shape 2D SwiGLU node update MLP modulated by chemical + electronic embeddings."""

    def __init__(self, in_dim: int, ff_dim: int, out_dim: int, cond_dim: int, gate_init: float = 1.0):
        super().__init__()
        self.gate_up = _linear(in_dim, 2 * ff_dim, bias=True)
        self.cond_proj = nn.Linear(cond_dim, 2 * ff_dim, bias=False)
        nn.init.zeros_(self.cond_proj.weight)
        self.down = _linear(ff_dim, out_dim, bias=True)
        self.out_gate = nn.Parameter(torch.full((out_dim,), float(gate_init)))

    def forward(self, x: torch.Tensor, cond: torch.Tensor) -> torch.Tensor:
        g, u = (self.gate_up(x) + self.cond_proj(cond)).chunk(2, dim=-1)
        return self.down(F.silu(g) * u) * self.out_gate[None, :]


class BatchedChemMoESwiGLU(nn.Module):
    """K stacked 3D SwiGLU experts (`HybridMuon` orthogonalized slices) executed as two pure 2D GEMMs."""

    def __init__(self, in_dim: int, ff_dim: int, out_dim: int, cond_dim: int, num_experts: int = 8, gate_init: float = 1.0):
        super().__init__()
        self.in_dim = int(in_dim)
        self.ff_dim = int(ff_dim)
        self.out_dim = int(out_dim)
        self.num_experts = int(num_experts)

        # Stored as 3D tensors (K, D_in, 2*D_ff) and (K, D_ff, D_out) -> routed to HybridMuon batched_matrix_slices!
        w1 = torch.empty((self.num_experts, self.in_dim, 2 * self.ff_dim), dtype=torch.float32)
        w2 = torch.empty((self.num_experts, self.ff_dim, self.out_dim), dtype=torch.float32)
        b1_bound = math.sqrt(6.0 / (self.in_dim + 2 * self.ff_dim))
        b2_bound = math.sqrt(6.0 / (self.ff_dim + self.out_dim))
        w1.uniform_(-b1_bound, b1_bound)
        w2.uniform_(-b2_bound, b2_bound)
        self.w_gate_up = nn.Parameter(w1)
        self.b_gate_up = nn.Parameter(torch.zeros(self.num_experts, 2 * self.ff_dim))
        self.w_down = nn.Parameter(w2)
        self.b_down = nn.Parameter(torch.zeros(self.out_dim))

        self.router = _linear(cond_dim, self.num_experts, bias=True)
        self.out_gate = nn.Parameter(torch.full((self.out_dim,), float(gate_init)))

    def forward(self, x: torch.Tensor, cond: torch.Tensor) -> torch.Tensor:
        n = x.shape[0]
        k = self.num_experts
        probs = F.softmax(self.router(cond), dim=-1)  # (N, K), smooth C^infinity
        w1_2d = self.w_gate_up.permute(1, 0, 2).reshape(self.in_dim, k * 2 * self.ff_dim)
        gu = (x @ w1_2d).view(n, k, 2 * self.ff_dim) + self.b_gate_up[None, :, :]
        g, u = gu.chunk(2, dim=-1)
        h = (F.silu(g) * u) * probs[:, :, None]  # (N, K, ff_dim)
        out = h.reshape(n, k * self.ff_dim) @ self.w_down.reshape(k * self.ff_dim, self.out_dim) + self.b_down[None, :]
        return out * self.out_gate[None, :]


class StaticProjectorEFM(nn.Module):
    """Zero-sync (`no torch.nonzero`) single-pass Cartesian SO(2) projector EFM (`mmax=1`)."""

    def __init__(self, scalar_hidden: int, tensor_hidden: int, n_rbf: int, channels: int = 32, input_is_scalar: bool = False):
        super().__init__()
        C = int(channels)
        self.channels = C
        self.input_is_scalar = bool(input_is_scalar)
        self.node_scalar = _linear(scalar_hidden, C)
        self.dst_scalar = nn.Linear(scalar_hidden, 3 * C, bias=False)
        nn.init.zeros_(self.dst_scalar.weight)
        if not self.input_is_scalar:
            self.node_vector = _linear(tensor_hidden, C, bias=False)
            self.node_tensor = _linear(tensor_hidden, C, bias=False)
        radial_out = C if self.input_is_scalar else 3 * C
        self.radial = nn.Sequential(_linear(n_rbf, C), nn.SiLU(), _linear(C, radial_out))
        self.m0 = _linear(2 * C if self.input_is_scalar else 4 * C, 3 * C)
        n_gates = 2 if self.input_is_scalar else 4
        self.gate = _linear(C, n_gates * C)
        with torch.no_grad():
            self.gate.weight.mul_(0.1)
        if not self.input_is_scalar:
            self.m1 = _linear(2 * C, 2 * C, bias=False)
        self.exit_scalar = nn.Linear(C, scalar_hidden, bias=False)
        self.exit_vector = nn.Linear(C, tensor_hidden, bias=False)
        self.exit_tensor = nn.Linear(C, tensor_hidden, bias=False)
        nn.init.zeros_(self.exit_scalar.weight)
        nn.init.zeros_(self.exit_vector.weight)
        nn.init.zeros_(self.exit_tensor.weight)

    def forward(
        self,
        norm_scalar: torch.Tensor,
        vector: torch.Tensor,
        tensor: torch.Tensor,
        radial: torch.Tensor,
        u: torch.Tensor,
        quad: torch.Tensor,
        src: torch.Tensor,
        dst: torch.Tensor,
        weight: torch.Tensor,
    ) -> tuple[torch.Tensor, torch.Tensor, torch.Tensor]:
        n_atoms = norm_scalar.shape[0]
        C = self.channels
        sqrt2 = math.sqrt(2.0)
        sqrt_3_2 = math.sqrt(1.5)

        rad = self.radial(radial)
        r0 = rad[:, :C]
        s_src = self.node_scalar(norm_scalar)[src]
        dst_mod = self.dst_scalar(norm_scalar)[dst]
        if self.input_is_scalar:
            m0_in = torch.cat((s_src, r0), dim=-1)
        else:
            v_src = self.node_vector(vector)[src]
            t_src = self.node_tensor(tensor)[src]
            a0 = (u[:, :, None] * v_src).sum(dim=1)
            w, tzz = _tensor_dot_direction(t_src, u)
            c0 = sqrt_3_2 * tzz
            v_perp = v_src - a0[:, None, :] * u[:, :, None]
            w_perp = sqrt2 * (w - tzz[:, None, :] * u[:, :, None])
            x1 = torch.cat((v_perp, w_perp), dim=-1) * rad[:, None, C:]
            m0_in = torch.cat((s_src, r0, a0, c0), dim=-1)

        s1, a1, c1 = (self.m0(m0_in) + dst_mod).split(C, dim=-1)
        gates = torch.sigmoid(self.gate(s1)).split(C, dim=-1)
        s_e = F.silu(s1)
        v_e = (a1 * gates[0])[:, None, :] * u[:, :, None]
        t_e = (c1 * gates[1])[:, None, :] * (sqrt_3_2 * quad)[:, :, None]
        if not self.input_is_scalar:
            yv, yw = self.m1(x1).split(C, dim=-1)
            v_e = v_e + yv * gates[2][:, None, :]
            p = yw * gates[3][:, None, :]
            t_e = t_e + sqrt2 * _vector_tensor_product(p, u)[0]

        agg_s = norm_scalar.new_zeros((n_atoms, C)).index_add_(0, dst, s_e * weight[:, None])
        agg_v = norm_scalar.new_zeros((n_atoms, 3, C)).index_add_(0, dst, v_e * weight[:, None, None])
        agg_t = norm_scalar.new_zeros((n_atoms, 5, C)).index_add_(0, dst, t_e * weight[:, None, None])
        return self.exit_scalar(agg_s), self.exit_vector(agg_v), self.exit_tensor(agg_t)


class StaticAngularBranch(nn.Module):
    """Zero-sync (`no torch.nonzero`) real `l=3, 4` spherical-harmonic moment powers."""

    def __init__(self, hidden: int, n_rbf: int, channels: int = 16, init_scale: float = 0.08):
        super().__init__()
        self.channels = int(channels)
        self.node = _linear(hidden, self.channels)
        self.radial = nn.Sequential(_linear(n_rbf, self.channels), nn.SiLU(), _linear(self.channels, self.channels))
        self.proj = _linear(2 * self.channels, hidden, bias=False)
        with torch.no_grad():
            self.proj.weight.mul_(float(init_scale))

    def forward(
        self,
        norm_scalar: torch.Tensor,
        radial: torch.Tensor,
        u: torch.Tensor,
        src: torch.Tensor,
        dst: torch.Tensor,
        weight: torch.Tensor,
    ) -> torch.Tensor:
        n_atoms = norm_scalar.shape[0]
        coeff = self.node(norm_scalar)[src] * self.radial(radial) * weight[:, None]
        y3 = harmonics_l3(u)  # (E, 7)
        y4 = harmonics_l4(u)  # (E, 9)
        a3 = coeff.new_zeros((n_atoms, 7, self.channels)).index_add_(0, dst, y3[:, :, None] * coeff[:, None, :])
        a4 = coeff.new_zeros((n_atoms, 9, self.channels)).index_add_(0, dst, y4[:, :, None] * coeff[:, None, :])
        p3 = a3.square().sum(dim=1)
        p4 = a4.square().sum(dim=1)
        f3 = p3 / (torch.sqrt(1.0 + p3) + 1.0)
        f4 = p4 / (torch.sqrt(1.0 + p4) + 1.0)
        return self.proj(torch.cat((f3, f4), dim=-1))


class NextMolBlock(nn.Module):
    """Compact-Edge + Heavy-Equivariant-Node molecular interaction block."""

    def __init__(
        self,
        hidden: int,
        tensor_hidden: int,
        edge_hidden: int,
        mlp_hidden: int,
        chem_dim: int,
        n_rbf: int,
        *,
        cutoff: float,
        switch_width: float = 1.0,
        input_is_scalar: bool = False,
        terminal: bool = False,
        mlp_mode: str = "chem_swiglu",
        num_experts: int = 8,
        use_edge_mlp: bool = False,
        use_coord_features: bool = True,
        use_efm: bool = False,
        efm_channels: int = 32,
        use_angular: bool = False,
        angular_channels: int = 16,
        residual_scale: float = 1.0,
    ):
        super().__init__()
        self.hidden = int(hidden)
        self.tensor_hidden = int(tensor_hidden)
        self.edge_hidden = int(edge_hidden)
        self.cutoff = float(cutoff)
        self.switch_width = float(min(switch_width, cutoff))
        self.input_is_scalar = bool(input_is_scalar)
        self.terminal = bool(terminal)
        self.use_coord_features = bool(use_coord_features)
        self.local_cross = True  # active even on terminal block if dipoles consume final vector stream!

        self.paths = 3 if self.input_is_scalar else 7
        msg_dim = self.paths * self.edge_hidden
        rad_hid = max(64, 2 * self.edge_hidden)

        self.scalar_norm = nn.LayerNorm(self.hidden)
        self.update_norm = nn.LayerNorm(self.hidden)

        self.sender_proj = nn.Sequential(
            _linear(self.hidden, self.hidden),
            nn.SiLU(),
            _linear(self.hidden, msg_dim),
        )
        # T7 receiver filter factored onto (agg_s, agg_v, agg_t) -> O(N) GEMM, 100% CSR-compatible!
        self.receiver_proj = nn.Linear(self.hidden, 3 * self.edge_hidden, bias=False)
        nn.init.zeros_(self.receiver_proj.weight)

        self.radial_fc1 = _linear(n_rbf, rad_hid)
        self.radial_fc2 = _linear(rad_hid, msg_dim)

        # Optional T8 bilinear/additive sender-receiver-radial edge MLP
        if use_edge_mlp:
            self.edge_src = _linear(self.hidden, rad_hid, bias=False)
            self.edge_dst = _linear(self.hidden, rad_hid, bias=True)
            self.edge_rad = _linear(rad_hid, rad_hid, bias=False)
            self.edge_exit = nn.Linear(rad_hid, msg_dim, bias=False)
            nn.init.zeros_(self.edge_exit.weight)
        else:
            self.edge_exit = None

        if not self.input_is_scalar:
            self.edge_vector_in = _linear(self.tensor_hidden, self.edge_hidden, bias=False)
            self.edge_tensor_in = _linear(self.tensor_hidden, self.edge_hidden, bias=False)

        self.edge_scalar_out = _linear(self.edge_hidden, self.hidden, bias=False)
        self.edge_vector_out = _linear(self.edge_hidden, self.tensor_hidden, bias=False)
        self.edge_tensor_out = _linear(self.edge_hidden, self.tensor_hidden, bias=False)

        self.efm = (
            StaticProjectorEFM(self.hidden, self.tensor_hidden, n_rbf, channels=efm_channels, input_is_scalar=self.input_is_scalar)
            if use_efm
            else None
        )
        self.angular = (
            StaticAngularBranch(self.hidden, n_rbf, channels=angular_channels)
            if use_angular
            else None
        )

        # Joined local tensor basis projections (single GEMM per irrep order)
        self.vector_uv = _linear(self.tensor_hidden, 2 * self.tensor_hidden, bias=False)
        self.tensor_uv = _linear(self.tensor_hidden, 2 * self.tensor_hidden, bias=False)
        self.vector_tensor_gain = nn.Parameter(torch.full((self.tensor_hidden,), math.atanh(0.05)))
        self.vector_vector_gain = nn.Parameter(torch.zeros(self.tensor_hidden))

        coord_dim = 2 if self.use_coord_features else 0
        upd_in = self.hidden + 5 * self.tensor_hidden + coord_dim
        upd_out = self.hidden + 4 * self.tensor_hidden
        cond_dim = chem_dim + 2  # chemical embedding + undiluted [alloc_q, alloc_spin]
        if mlp_mode == "chem_swiglu":
            self.update_mlp = ChemSwiGLUMLP(upd_in, mlp_hidden, upd_out, cond_dim=cond_dim, gate_init=residual_scale)
        elif mlp_mode == "chem_moe":
            self.update_mlp = BatchedChemMoESwiGLU(
                upd_in, mlp_hidden, upd_out, cond_dim=cond_dim, num_experts=num_experts, gate_init=residual_scale
            )
        else:
            raise ValueError(f"Unsupported mlp_mode {mlp_mode!r}")

        self.invariant_out = _linear(2 * self.tensor_hidden, self.hidden, bias=False)
        self.elec_attn = ElectronicStateAttention(self.hidden, chem_dim=chem_dim)
        self.message_scale = 0.25

    def _edge_aggregate(
        self,
        norm_s: torch.Tensor,
        vector: torch.Tensor,
        tensor: torch.Tensor,
        radial: torch.Tensor,
        direction: torch.Tensor,
        quadrupole: torch.Tensor,
        src: torch.Tensor,
        dst: torch.Tensor,
        envelope: torch.Tensor,
    ) -> tuple[torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor | None]:
        n_atoms = norm_s.shape[0]
        M = self.edge_hidden
        deg = norm_s.new_zeros((n_atoms,)).index_add_(0, dst, envelope) if self.use_coord_features else None
        w = self.message_scale * envelope

        phi_src = self.sender_proj(norm_s)
        g_s, g_v, g_t = (1.0 + self.receiver_proj(norm_s)).chunk(3, dim=-1)
        rad_h = F.silu(self.radial_fc1(radial))
        phi_rad = self.radial_fc2(rad_h)

        edge_msg = phi_src[src] * phi_rad
        if self.edge_exit is not None:
            e_add = self.edge_exit(F.silu(self.edge_src(norm_s)[src] + self.edge_dst(norm_s)[dst] + self.edge_rad(rad_h)))
            edge_msg = edge_msg + e_add
        edge_msg = edge_msg * w[:, None]

        if self.input_is_scalar:
            msg_s, msg_vr, msg_tr = edge_msg.chunk(3, dim=-1)
            edge_v = msg_vr[:, None, :] * direction[:, :, None]
            edge_t = msg_tr[:, None, :] * quadrupole[:, :, None]
        else:
            mv = self.edge_vector_in(vector)[src]
            mt = self.edge_tensor_in(tensor)[src]
            msg_s, msg_vr, msg_v, msg_tv, msg_tr, msg_t, msg_vt = edge_msg.chunk(7, dim=-1)
            tv_vec, tv_proj = _tensor_dot_direction(mt, direction)
            vt_ten, vt_proj = _vector_tensor_product(mv, direction)
            msg_s = msg_s + msg_vt * vt_proj + msg_tv * tv_proj
            edge_v = msg_v[:, None, :] * mv + msg_vr[:, None, :] * direction[:, :, None] + msg_tv[:, None, :] * tv_vec
            edge_t = msg_t[:, None, :] * mt + msg_tr[:, None, :] * quadrupole[:, :, None] + msg_vt[:, None, :] * vt_ten

        agg_s = norm_s.new_zeros((n_atoms, M)).index_add_(0, dst, msg_s) * g_s
        agg_v = vector.new_zeros((n_atoms, 3, M)).index_add_(0, dst, edge_v) * g_v[:, None, :]
        agg_t = tensor.new_zeros((n_atoms, 5, M)).index_add_(0, dst, edge_t) * g_t[:, None, :]
        return agg_s, agg_v, agg_t, deg

    def _node_core(
        self,
        scalar: torch.Tensor,
        vector: torch.Tensor,
        tensor: torch.Tensor,
        deg: torch.Tensor | None,
        cond: torch.Tensor,
    ) -> tuple[torch.Tensor, torch.Tensor, torch.Tensor]:
        vu, vv = self.vector_uv(vector).chunk(2, dim=-1)
        tu, tv = self.tensor_uv(tensor).chunk(2, dim=-1)

        vv_sq = vv.square().sum(dim=1)
        tv_sq = tv.square().sum(dim=1)
        v_norm = torch.asinh(torch.sqrt(vv_sq + 1.0e-8))
        t_norm = torch.asinh(torch.sqrt(tv_sq + 1.0e-8))
        v_unit = vv * torch.rsqrt(1.0 + vv_sq)[:, None, :]
        t_unit = tv * torch.rsqrt(1.0 + tv_sq)[:, None, :]
        vt = _channel_tensor_vector(t_unit, v_unit)
        tt = _channel_tensor_square(t_unit)

        parts = [
            self.update_norm(scalar),
            v_norm,
            t_norm,
            (tt * t_unit).sum(dim=1),
            (v_unit * vt).sum(dim=1),
            vt.square().sum(dim=1),
        ]
        if self.use_coord_features and deg is not None:
            parts.append(torch.stack((torch.log1p(deg / 12.0), deg / (deg + 12.0)), dim=-1))
        upd_in = torch.cat(parts, dim=-1)
        upd = self.update_mlp(upd_in, cond)
        upd_s, upd_vdot, upd_v, upd_tdot, upd_t = upd.split((self.hidden,) + (self.tensor_hidden,) * 4, dim=-1)

        v_dot = (vu * vv).sum(dim=1)
        t_dot = (tu * tv).sum(dim=1)
        scalar = scalar + upd_s + self.invariant_out(torch.cat((upd_vdot * v_dot, upd_tdot * t_dot), dim=-1))

        v_cross = _channel_tensor_vector(tu, vv)
        t_cross = _channel_vector_tensor(vu, vv)
        vector = vector + upd_v[:, None, :] * (vu + torch.tanh(self.vector_tensor_gain)[None, None, :] * v_cross)
        tensor = tensor + upd_t[:, None, :] * (tu + torch.tanh(self.vector_vector_gain)[None, None, :] * t_cross)
        return scalar, vector, tensor

    def _node_step(
        self,
        scalar: torch.Tensor,
        vector: torch.Tensor,
        tensor: torch.Tensor,
        deg: torch.Tensor,
        chem: torch.Tensor,
        batch_idx: torch.Tensor,
        totals_qm: torch.Tensor,
        graph_state_per_atom: torch.Tensor,
        n_graphs: int,
    ) -> tuple[torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor]:
        scalar, alloc = self.elec_attn(scalar, chem, batch_idx, totals_qm, graph_state_per_atom, n_graphs)
        cond = torch.cat((chem, alloc), dim=-1)
        scalar, vector, tensor = self._node_core(scalar, vector, tensor, deg, cond)
        return scalar, vector, tensor, alloc

    def forward(
        self,
        scalar: torch.Tensor,
        vector: torch.Tensor,
        tensor: torch.Tensor,
        chem: torch.Tensor,
        radial: torch.Tensor,
        direction: torch.Tensor,
        quadrupole: torch.Tensor,
        src: torch.Tensor,
        dst: torch.Tensor,
        envelope: torch.Tensor,
        batch_idx: torch.Tensor,
        totals_qm: torch.Tensor,
        graph_state_per_atom: torch.Tensor,
        n_graphs: int,
    ) -> tuple[torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor]:
        norm_s = self.scalar_norm(scalar)
        w = self.message_scale * envelope

        efm_terms = (
            self.efm(norm_s, vector, tensor, radial, direction, quadrupole, src, dst, w)
            if self.efm is not None
            else None
        )
        ang_term = (
            self.angular(norm_s, radial, direction, src, dst, w)
            if self.angular is not None
            else None
        )

        agg_s, agg_v, agg_t, deg = self._edge_aggregate(
            norm_s, vector, tensor, radial, direction, quadrupole, src, dst, envelope
        )
        scalar = scalar + self.edge_scalar_out(agg_s)
        vector = vector + self.edge_vector_out(agg_v)
        tensor = tensor + self.edge_tensor_out(agg_t)
        if ang_term is not None:
            scalar = scalar + ang_term
        if efm_terms is not None:
            scalar = scalar + efm_terms[0]
            vector = vector + efm_terms[1]
            tensor = tensor + efm_terms[2]

        return self._node_step(
            scalar, vector, tensor, deg, chem, batch_idx, totals_qm, graph_state_per_atom, n_graphs
        )


class NextMolPotential(CustomPotential):
    """Next-Gen Molecular Foundation Potential (`HyFF-Next-Mol`)."""

    architecture = "hyff_next_mol"

    def __init__(
        self,
        *,
        hidden: int = 192,
        tensor_hidden: int = 96,
        edge_hidden: int = 24,
        mlp_hidden: int = 384,
        chem_dim: int = 64,
        n_rbf: int = 32,
        interactions: int = 4,
        cutoff: float = 5.0,
        layer_cutoffs: tuple[float, ...] | list[float] | None = None,
        switch_width: float = 1.0,
        rbf_type: str = "bessel_gaussian",
        mlp_mode: str = "chem_swiglu",
        num_experts: int = 8,
        atomic_refinements: int = 1,
        use_edge_mlp: bool = False,
        use_coord_features: bool = True,
        efm_blocks: tuple[int, ...] | list[int] = (),
        efm_channels: int = 32,
        angular_blocks: tuple[int, ...] | list[int] = (),
        angular_channels: int = 16,
        use_zbl: bool = True,
        zbl_cov_scale: float = 0.65,
        use_physical_lr: bool = True,
        use_dispersion: bool = True,
        use_dipoles: bool = False,
        sigma_spme: float = 1.15,
        charge_bound: float = 4.5,
        chi_prior_scale: float = 0.04,
        residual_scale_mode: str = "inv_sqrt_blocks",
        compile_frozen_inference: bool = False,
        max_z: int = 118,
    ):
        super().__init__(cutoff=cutoff, max_z=max_z, include_element_offset=True)
        self.hidden = int(hidden)
        self.tensor_hidden = int(tensor_hidden)
        self.edge_hidden = int(edge_hidden)
        self.mlp_hidden = int(mlp_hidden)
        self.chem_dim = int(chem_dim)
        self.n_rbf = int(n_rbf)
        self.interactions = int(interactions)
        self.switch_width = float(min(switch_width, cutoff))
        self.max_z = int(max_z)
        self.compile_frozen_inference = bool(compile_frozen_inference)
        self._frozen_compiled_ready = False

        if layer_cutoffs is None:
            self.layer_cutoffs = (float(cutoff),) * self.interactions
        else:
            if len(layer_cutoffs) != self.interactions:
                raise ValueError("layer_cutoffs length must match interactions")
            self.layer_cutoffs = tuple(float(r) for r in layer_cutoffs)

        self.register_buffer("padding_displacement", torch.tensor([1.0, 0.0, 0.0]), persistent=False)

        self.chem_embedding = MolChemicalEmbedding(chem_dim=self.chem_dim, max_z=self.max_z)
        self.init_scalar = _linear(self.chem_dim, self.hidden, bias=True)
        self.state_proj = nn.Linear(3, self.hidden, bias=False)
        nn.init.zeros_(self.state_proj.weight)

        if rbf_type == "bessel_gaussian":
            self.rbf = BesselGaussianRBF(self.n_rbf, self.cutoff, switch_width=self.switch_width)
        elif rbf_type == "gaussian":
            self.rbf = RadialBasis(self.n_rbf, self.cutoff)
        else:
            raise ValueError(f"Unsupported rbf_type {rbf_type!r}")

        res_scale = 1.0 / math.sqrt(self.interactions) if residual_scale_mode == "inv_sqrt_blocks" else 1.0
        efm_set = {int(b) for b in efm_blocks}
        ang_set = {int(b) for b in angular_blocks}

        self.blocks = nn.ModuleList([
            NextMolBlock(
                hidden=self.hidden,
                tensor_hidden=self.tensor_hidden,
                edge_hidden=self.edge_hidden,
                mlp_hidden=self.mlp_hidden,
                chem_dim=self.chem_dim,
                n_rbf=self.n_rbf,
                cutoff=self.layer_cutoffs[idx],
                switch_width=min(self.switch_width, self.layer_cutoffs[idx]),
                input_is_scalar=(idx == 0),
                terminal=(idx == self.interactions - 1),
                mlp_mode=mlp_mode,
                num_experts=num_experts,
                use_edge_mlp=use_edge_mlp,
                use_coord_features=use_coord_features,
                use_efm=(idx in efm_set),
                efm_channels=efm_channels,
                use_angular=(idx in ang_set),
                angular_channels=angular_channels,
                residual_scale=res_scale,
            )
            for idx in range(self.interactions)
        ])

        self.refinements = (
            nn.ModuleList([
                nn.ModuleList([L2AtomicRefinement(self.hidden, self.tensor_hidden) for _ in range(int(atomic_refinements))])
                for _ in range(self.interactions)
            ])
            if atomic_refinements > 0
            else nn.ModuleList()
        )

        self.readout_norms = nn.ModuleList([nn.LayerNorm(self.hidden) for _ in range(self.interactions)])
        self.readouts = nn.ModuleList([
            nn.Sequential(
                _linear(self.hidden + self.chem_dim + 2, self.hidden),
                nn.SiLU(),
                _linear(self.hidden, 1),
            )
            for _ in range(self.interactions)
        ])
        for rd in self.readouts:
            nn.init.normal_(rd[-1].weight, std=1.0e-3)
            nn.init.zeros_(rd[-1].bias)

        # Bilinear chemical two-body bond pair spline
        self.pair_proj = _linear(self.chem_dim, self.n_rbf, bias=False)
        with torch.no_grad():
            self.pair_proj.weight.mul_(0.05)

        self.zbl = (
            ZBLShortRangeRepulsion(max_z=self.max_z, outer_cov_scale=zbl_cov_scale, max_cutoff=self.cutoff)
            if use_zbl
            else None
        )
        self.physical_lr = (
            PhysicalLongRangeModule(
                hidden=self.hidden,
                chem_dim=self.chem_dim,
                tensor_hidden=self.tensor_hidden,
                local_cutoff=self.cutoff,
                switch_width=self.switch_width,
                sigma_spme=sigma_spme,
                charge_bound=charge_bound,
                chi_prior_scale=chi_prior_scale,
                use_dispersion=use_dispersion,
                use_dipoles=use_dipoles,
                max_z=self.max_z,
            )
            if use_physical_lr
            else None
        )

    def forward(self, batch: dict) -> torch.Tensor:

        pos = batch["positions"]
        z = batch["atomic_numbers"].clamp(0, self.max_z)
        edge_index = batch["edge_index"]
        src, dst = edge_index[0], edge_index[1]
        graph_ids = batch["batch"]
        n_graphs = int(batch["ptr"].numel() - 1)

        disp = pos[src] - pos[dst]
        if "shifts" in batch:
            disp = disp + batch["shifts"]
        valid = src != dst
        if "edge_valid" in batch:
            valid = batch["edge_valid"]
        elif "shifts" in batch:
            valid = valid | (batch["shifts"] != 0).any(dim=-1)

        safe_disp = torch.where(valid[:, None], disp, self.padding_displacement.to(disp))
        dist = torch.linalg.vector_norm(safe_disp, dim=-1).clamp_min(1.0e-9)
        direction = safe_disp / dist[:, None]
        quadrupole = _quadrupole(direction)
        radial = self.rbf(dist)
        valid_f = valid.to(dist.dtype)
        outer_env = smooth_switch(dist, self.cutoff, self.switch_width) * valid_f

        chem = self.chem_embedding(z)

        counts = (batch["ptr"][1:] - batch["ptr"][:-1]).to(pos.dtype).clamp_min(1.0)
        q_tot = batch.get("total_charge", pos.new_zeros((n_graphs,))).to(pos.dtype).reshape(n_graphs)
        mult = batch.get("multiplicity", torch.ones((n_graphs,), device=pos.device)).to(pos.dtype).reshape(n_graphs)
        spin_unpaired = mult - 1.0

        totals_qm = torch.stack((q_tot, spin_unpaired), dim=-1)  # (G, 2)
        graph_state = torch.stack((q_tot, spin_unpaired, torch.log1p(counts)), dim=-1)  # (G, 3)
        graph_state_per_atom = graph_state.index_select(0, graph_ids)

        intensive_state = torch.stack((q_tot / counts, spin_unpaired / counts, torch.log1p(counts) * 0.1), dim=-1)
        scalar = self.init_scalar(chem) + self.state_proj(intensive_state).index_select(0, graph_ids)
        vector = scalar.new_zeros((scalar.shape[0], 3, self.tensor_hidden))
        tensor = scalar.new_zeros((scalar.shape[0], 5, self.tensor_hidden))

        atom_energy = scalar.new_zeros((scalar.shape[0],))
        readout_scale = 1.0 / math.sqrt(self.interactions)
        last_alloc = totals_qm.index_select(0, graph_ids) / counts.index_select(0, graph_ids)[:, None]

        for b_idx, (block, norm, readout) in enumerate(zip(self.blocks, self.readout_norms, self.readouts)):
            lcut = self.layer_cutoffs[b_idx]
            env = (
                outer_env
                if lcut == self.cutoff
                else smooth_switch(dist, lcut, min(self.switch_width, lcut)) * valid_f
            )
            scalar, vector, tensor, last_alloc = block(
                scalar, vector, tensor, chem, radial, direction, quadrupole,
                src, dst, env, graph_ids, totals_qm, graph_state_per_atom, n_graphs,
            )
            if b_idx < len(self.refinements):
                for ref in self.refinements[b_idx]:
                    scalar, vector, tensor = ref(scalar, vector, tensor)
            atom_energy = atom_energy + readout_scale * readout(
                torch.cat((norm(scalar), chem, last_alloc), dim=-1)
            ).squeeze(-1)

        p_feat = self.pair_proj(chem)
        pair_e = 0.5 * (p_feat[src] * p_feat[dst] * radial).sum(dim=-1) * outer_env
        if self.zbl is not None:
            pair_e = pair_e + self.zbl(z[src], z[dst], dist, valid)

        e_graph = torch.zeros((n_graphs,), dtype=torch.float64, device=pos.device)
        e_graph.index_add_(0, graph_ids, atom_energy.double())
        e_graph.index_add_(0, graph_ids[dst], pair_e.double())

        if self.physical_lr is not None:
            cell = batch.get("cell")
            e_lr = self.physical_lr(
                pos=pos,
                scalar=scalar,
                vector=vector,
                chem=chem,
                elec_alloc=last_alloc,
                z=z,
                src=src,
                dst=dst,
                dist=dist,
                outer_env=outer_env,
                batch_idx=graph_ids,
                total_charge=q_tot,
                n_graphs=n_graphs,
                cell=cell,
            )
            e_graph = e_graph + e_lr

        return e_graph.to(pos.dtype)


def build_next_mol_model(config: Mapping) -> NextMolPotential:
    """Factory entrypoint ``hyff.models.next_mol:build_next_mol_model``."""
    cfg = dict(config)
    cfg.pop("atomic_numbers", None)
    model = NextMolPotential(**cfg)
    return install_fp64_layernorm(model)
