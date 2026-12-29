"""HyFF-Next-v2: one config-parameterized O(3)-equivariant architecture for OMat and OMol.

Atom state: wide scalars s [N, H] plus a propagating equivariant state
x [N, (L+1)^2, C] holding every order l = 0..L (L = ``lmax``, default 4).

Edge transport (every layer, full cutoff, one shared edge cache):
  1. node-level pre-norm + per-order channel projection of x to C_e edge channels,
     plus a scalar (l = 0) injection from s;
  2. gather to edges and rotate into the edge frame (u -> z) with exact
     Wigner-D blocks; keep |m| <= ``mmax`` (eSCN truncation);
  3. receiver scalar injection on (l, m) = (0, 0), per-(m, l, channel) radial
     modulation (shared by +m/-m), SO(2)-equivariant linear mixing across
     orders and channels inside each m (complex structure for m > 0);
     ``so2_layers`` = 2 inserts a gated nonlinearity and a second SO(2) map;
  4. rotate back, weight by the C^2 envelope (and, with ``attention``, by
     envelope-gated invariant attention), scatter to receivers.
Node update (O(N)): bilinear per-order invariants -> SwiGLU scalar update,
scalar-gated equivariant residual update, and (with ``grid_ffn``) an exactly
equivariant spherical-grid FFN: per-order channel maps -> Lebedev grid ->
polynomial products -> exact quadrature back to orders <= L.
Energy: per-layer scalar readouts + symmetric species pair term + analytical
ZBL + optional physical long range (``long_range_mode``):
  'none'                 local model only
  'periodic_ewald'       QEq charges + batched Gaussian Ewald (exact analytical
                         cell derivatives) + BJ dispersion for 3D-periodic graphs,
                         isolated all-pairs Coulomb/BJ for molecules
  'spme_qeq_dipole_bj'   QEq charges + l=1 atomic dipoles + BJ, SPME for periodic
                         graphs and all-pairs for molecules (OMol25 mode)
Forces and stress are autograd derivatives of the returned energy.
"""
from __future__ import annotations

import math
from typing import Mapping, Sequence

import torch
import torch.utils.checkpoint
from torch import nn
import torch.nn.functional as F

from hyff._device import is_nvidia_cuda
from hyff.models.custom import CustomPotential
from hyff.graph import PeriodicEdges, radius_edges
from hyff.models.hyff_next import (
    AnalyticalZBL, ConservativeLongRange, PeriodicTableEmbedding,
)
from hyff.models.periodic_ewald import ReciprocalTopology

from hyff.models.switches import shell_switch
from . import so3
from hyff.models import edge_kernels
from hyff.models.periodic_ewald import (
    COULOMB_EV_A, SQRT_2PI, batched_periodic_dispersion_energy, batched_periodic_ewald_energy,
    build_reciprocal_topology,
)

LONG_RANGE_MODES = ('none', 'periodic_ewald', 'spme_qeq_dipole_bj')


def exact_lattice_translation(batch, unit_shifts, receiver, dtype):
    """Cartesian lattice translations n @ cell WITHOUT a matmul.

    hyff.graph.lattice_translation uses shifts @ cell (or a batched einsum), which runs as a TF32 GEMM when
    torch.backends.cuda.matmul.allow_tf32 is on (training with tf32=True, TF32 inference): the cell is rounded
    to a 10-bit mantissa (measured: 29.620 A -> 29.625 A, 5 mA errors on boundary-crossing edges).  Here the
    product is an elementwise multiply-add in the working dtype (exact integer shifts, full-precision cell),
    still differentiable in the (strained) cell for stress.
    """
    shifts = unit_shifts.to(dtype)
    cell = batch['cell'].to(dtype)
    if len(batch['ptr']) == 2:
        c = cell[0]
        return shifts[:, 0:1] * c[0] + shifts[:, 1:2] * c[1] + shifts[:, 2:3] * c[2]
    cells = cell.index_select(0, batch['batch'].index_select(0, receiver))          # [E, 3, 3]
    return shifts[:, 0:1] * cells[:, 0] + shifts[:, 1:2] * cells[:, 1] + shifts[:, 2:3] * cells[:, 2]


# --------------------------------------------------------------------------------------
# small building blocks
# --------------------------------------------------------------------------------------

def clamped_distance(r, r_in=0.55, r_out=0.95):
    """C^3 septic bridge: constant below r_in, exactly r above r_out (as hyff_next.ClampedRadialBasis)."""
    width = r_out - r_in
    t = ((r - r_in) / width).clamp(0.0, 1.0)
    bridge = r_in + width * t.pow(4) * (20 + t * (-45 + t * (36 - 10 * t)))
    return torch.where(r >= r_out, r, bridge)


def lin(fan_in, fan_out, bias=True, scale=1.0):
    layer = nn.Linear(fan_in, fan_out, bias=bias)
    nn.init.normal_(layer.weight, std=scale / math.sqrt(fan_in))
    if bias:
        nn.init.zeros_(layer.bias)
    return layer


class GaussianRBF(nn.Module):
    """Gaussian radial basis on the clamped distance (smooth everywhere; the envelope is applied by users)."""

    def __init__(self, count, cutoff):
        super().__init__()
        self.register_buffer('centers', torch.linspace(0.0, cutoff, count), persistent=False)
        spacing = cutoff / (count - 1)
        self.gamma = 0.5 / spacing ** 2

    def forward(self, r):
        d = clamped_distance(r)[:, None] - self.centers.to(r.dtype)
        return torch.exp(-self.gamma * d.square())


class EqLinear(nn.Module):
    """Per-order channel mixing [N, (L+1)^2, C_in] -> [N, (L+1)^2, C_out]."""

    def __init__(self, lmax, c_in, c_out, scale=1.0):
        super().__init__()
        self.lmax = lmax
        self.weight = nn.Parameter(torch.randn(lmax + 1, c_in, c_out) * (scale / math.sqrt(c_in)))

    def forward(self, x):
        return torch.cat([x[:, l * l:(l + 1) ** 2] @ self.weight[l] for l in range(self.lmax + 1)], dim=1)


class EqRMSNorm(nn.Module):
    """Per-order RMS normalization over (m, channel) with a learned per-(l, channel) gain."""

    def __init__(self, lmax, channels, eps=1e-6):
        super().__init__()
        self.lmax, self.eps, self.channels = lmax, eps, channels
        # 1-D so the hybrid Muon optimizer routes it to AdamW (gains are not weight matrices)
        self.gain = nn.Parameter(torch.ones((lmax + 1) * channels))

    def forward(self, x):
        out = []
        for l in range(self.lmax + 1):
            xl = x[:, l * l:(l + 1) ** 2]
            ms = xl.square().mean(dim=(1, 2), keepdim=True)
            out.append(xl * torch.rsqrt(ms + self.eps) * self.gain[l * self.channels:(l + 1) * self.channels])
        return torch.cat(out, dim=1)


def per_order_dot(a, b, lmax):
    """sum_m a_lm b_lm per order and channel: [N, nsh, C] x2 -> [N, L+1, C]."""
    ab = a * b
    return torch.stack([ab[:, l * l:(l + 1) ** 2].sum(1) for l in range(lmax + 1)], dim=1)


class ElementLowRank(nn.Module):
    """Element-routed low-rank residual linear map: dy = (x U_z) V_z, U_z [d_in, r], V_z [r, d_out].

    Stored as lookup tables (nn.Embedding -> AdamW route, so elements absent from a batch are not given
    Muon-normalized full-size updates).  V is zero-initialized: the layer starts as the shared map.
    """

    def __init__(self, n_species, d_in, d_out, rank):
        super().__init__()
        self.d_in, self.d_out, self.rank = d_in, d_out, rank
        self.u = nn.Embedding(n_species, d_in * rank)
        self.v = nn.Embedding(n_species, rank * d_out)
        nn.init.normal_(self.u.weight, std=1.0 / math.sqrt(d_in))
        nn.init.zeros_(self.v.weight)

    def forward(self, x, z):
        n = x.shape[0]
        t = torch.bmm(x[:, None, :], self.u(z).view(n, self.d_in, self.rank))          # [N, 1, r]
        return torch.bmm(t, self.v(z).view(n, self.rank, self.d_out)).squeeze(1)       # [N, d_out]


class SwiGLU(nn.Module):
    def __init__(self, d_in, d_hidden, d_out, out_scale=0.1, n_species=0, expert_rank=0):
        super().__init__()
        self.inp = lin(d_in, 2 * d_hidden)
        self.out = lin(d_hidden, d_out, scale=out_scale)
        self.expert = ElementLowRank(n_species, d_in, 2 * d_hidden, expert_rank) if expert_rank else None

    def forward(self, x, z=None):
        h = self.inp(x)
        if self.expert is not None:
            h = h + self.expert(x, z)
        a, b = h.chunk(2, -1)
        return self.out(F.silu(a) * b)


# --------------------------------------------------------------------------------------
# SO(2) edge convolution
# --------------------------------------------------------------------------------------

class SO2Linear(nn.Module):
    """SO(2)-equivariant linear map on m-truncated edge-frame features [E, n_kept, C_in] -> [E, n_kept, C_out].

    m = 0: one dense map over (order, channel).  m > 0: the same real map on the +m and -m rows
    (parity-exact O(3) version).  ``chiral=True`` adds the imaginary coupling (+m <-> -m), which is
    SO(3)- but NOT inversion-equivariant (eSCN / EquiformerV2 convention).
    """

    def __init__(self, layout: so3.EdgeLayout, c_in, c_out, extra_scalar_out=0, chiral=False):
        super().__init__()
        self.layout, self.c_in, self.c_out, self.extra, self.chiral = layout, c_in, c_out, extra_scalar_out, chiral
        n0 = layout.lmax + 1
        self.w0 = nn.Parameter(torch.randn(n0 * c_in, n0 * c_out + extra_scalar_out) / math.sqrt(n0 * c_in))
        self.b0 = nn.Parameter(torch.zeros(c_out))  # bias on the (l=0, m=0) output only (invariant)
        self.wm = nn.ParameterList()
        for m, _, n_l in layout.blocks[1:]:
            k = (2 if chiral else 1) * n_l * c_out
            self.wm.append(nn.Parameter(torch.randn(n_l * c_in, k) / math.sqrt((2 if chiral else 1) * n_l * c_in)))

    def split_sizes(self):
        sizes = [self.layout.blocks[0][2]]
        for _, _, n_l in self.layout.blocks[1:]:
            sizes += [n_l, n_l]
        return sizes

    def forward(self, x, rad=None, inject=None):
        """x [E, n_kept, C_in]; rad [E, n_radial_groups, C_in] multiplies x (shared by +m/-m);
        inject [E, C_in] is added to the (l, m) = (0, 0) row BEFORE the radial modulation."""
        e = x.shape[0]
        lay = self.layout
        n0 = lay.blocks[0][2]
        n_ls = tuple(b[2] for b in lay.blocks[1:])
        sizes = [n0]
        for n_l in n_ls:
            sizes.append(n_l)
            sizes.append(n_l)
        parts = torch.split(x, sizes, dim=1)
        rads = None
        if rad is not None:
            rads = torch.split(rad, [n0] + list(n_ls), dim=1)
        p0 = parts[0] if rads is None else parts[0] * rads[0]
        y0 = p0.reshape(e, n0 * self.c_in) @ self.w0
        if inject is not None:
            if rads is not None:
                y0 = y0 + (inject * rads[0][:, 0]) @ self.w0[:self.c_in]
            else:
                y0 = y0 + inject @ self.w0[:self.c_in]
        extra = None
        if self.extra:
            y0, extra = torch.split(y0, [n0 * self.c_out, self.extra], dim=-1)
        y0 = y0.reshape(e, n0, self.c_out)
        outs = [y0[:, :1] + self.b0, y0[:, 1:]]
        for k in range(len(n_ls)):
            n_l = n_ls[k]
            w = self.wm[k]
            xp, xm = parts[1 + 2 * k], parts[2 + 2 * k]
            if rads is not None:
                xp, xm = xp * rads[1 + k], xm * rads[1 + k]
            zp = xp.reshape(e, n_l * self.c_in) @ w
            zm = xm.reshape(e, n_l * self.c_in) @ w
            if self.chiral:
                kk = n_l * self.c_out
                zp, zm = zp[:, :kk] - zm[:, kk:], zp[:, kk:] + zm[:, :kk]
            outs.append(zp.reshape(e, n_l, self.c_out))
            outs.append(zm.reshape(e, n_l, self.c_out))
        return torch.cat(outs, dim=1), extra


class EdgeAttention(nn.Module):
    """Envelope-gated invariant attention over the neighbors of each receiver.

    logits_h = <q_i, k_ij>_h / sqrt(d), k_ij = K s_j + K_r phi(r_ij) + K_x x~_j(m=0) (edge-frame invariants)
    a_ij,h   = env_ij exp(logit) * D_i / sum_k env_ik exp(logit_k),  D_i = sum_k env_ik
    With zero logits a_ij = env_ij exactly (the attention-free transport).  a is C^2 in
    positions because env is C^2 and the normalizer stays positive wherever edges are active.
    """

    def __init__(self, hidden, radial_dim, inv_dim, heads, dim, kind='softmax'):
        super().__init__()
        self.heads, self.dim, self.kind = heads, dim, kind
        self.q = lin(hidden, heads * dim, bias=False, scale=0.0)
        self.k = lin(hidden, heads * dim, bias=False)
        self.kr = lin(radial_dim, heads * dim, bias=False)
        self.kx = lin(inv_dim, heads * dim, bias=False)

    def forward(self, s_norm, radial_feat, inv_edge, src, dst, env, n_atoms):
        e = src.shape[0]
        q = self.q(s_norm).index_select(0, dst).view(e, self.heads, self.dim)
        k = (self.k(s_norm).index_select(0, src) + self.kr(radial_feat) + self.kx(inv_edge)).view(e, self.heads, self.dim)
        logit = (q * k).sum(-1) / math.sqrt(self.dim)                 # [E, H]
        if self.kind == 'sigmoid':
            return env[:, None] * 2.0 * torch.sigmoid(logit)
        # numerically stable segment softmax; the subtracted max cancels exactly
        mx = torch.full((n_atoms, self.heads), -1e30, dtype=logit.dtype, device=logit.device)
        masked = torch.where((env > 0)[:, None], logit.detach(), torch.full_like(logit, -1e30))
        mx = mx.scatter_reduce(0, dst[:, None].expand(-1, self.heads), masked, reduce='amax', include_self=True)
        w = env[:, None] * torch.exp(logit - mx.index_select(0, dst))
        denom = torch.zeros(n_atoms, self.heads, dtype=w.dtype, device=w.device).index_add_(0, dst, w)
        degree = torch.zeros(n_atoms, dtype=env.dtype, device=env.device).index_add_(0, dst, env)
        return w * (degree[:, None] / (denom + 1e-30)).index_select(0, dst)


class GridFFN(nn.Module):
    """Exactly equivariant spherical-grid FFN.

    a, b (, c) = per-order maps of the normalized state (b's l=0 row also gets a scalar term from s);
    f(n) = a(n) b(n) [c(n)] on an exact quadrature grid; out_lm = mean_n f(n) Y_lm(n) (exact
    because the integrand degree (order+1) L is integrated exactly by the grid), then a per-order
    output map.  Optional ``act='silu'`` replaces the product by silu(a) b (NOT exactly equivariant).
    """

    def __init__(self, lmax, channels, ffn_channels, hidden, order=2, act='poly', grid_degree=None, bound=None,
                 norm_eps=1e-6):
        super().__init__()
        if order not in (2, 3) or act not in ('poly', 'silu'):
            raise ValueError('grid FFN order must be 2 or 3 and act poly|silu')
        self.lmax, self.order, self.act = lmax, order, act
        # optional smooth per-channel output bound: P * rsqrt(1 + |P|^2 / bound^2) (|P| = invariant norm over
        # all orders; analytic at 0, exactly equivariant) -- guards against quadratic blow-up on outliers
        self.bound = None if bound is None else float(bound)
        degree = grid_degree or (order + 1) * lmax
        pts, w, name = so3.sphere_grid(degree)
        self.grid_name = name
        y = so3.spherical_harmonics(torch.from_numpy(pts), lmax)          # [P, nsh] float64
        self.register_buffer('to_grid', y.clone(), persistent=False)                          # [P, nsh]
        self.register_buffer('from_grid', (y * torch.from_numpy(w)[:, None]).T.contiguous(), persistent=False)  # [nsh, P]
        self.norm = EqRMSNorm(lmax, channels, eps=norm_eps)
        self.maps = EqLinear(lmax, channels, order * ffn_channels)
        self.scalar_in = lin(hidden, ffn_channels)
        self.out = EqLinear(lmax, ffn_channels, channels, scale=0.1)
        self.to_scalar = lin(ffn_channels, hidden, bias=False, scale=0.1)
        self.ffn_channels = ffn_channels

    def forward(self, x, s_norm):
        h = self.maps(self.norm(x))
        parts = list(h.chunk(self.order, dim=-1))
        b = parts[1]
        parts[1] = torch.cat((b[:, :1] + self.scalar_in(s_norm)[:, None], b[:, 1:]), dim=1)
        tg = self.to_grid.to(x.dtype)
        grids = [torch.einsum('pk,nkf->npf', tg, p) for p in parts]
        if self.act == 'silu':
            f = F.silu(grids[0]) * grids[1]
        else:
            f = grids[0] * grids[1]
        if self.order == 3:
            f = f * grids[2]
        out = torch.einsum('kp,npf->nkf', self.from_grid.to(x.dtype), f)
        if self.bound is not None:
            out = out * torch.rsqrt(1.0 + out.square().sum(1, keepdim=True) / self.bound ** 2)
        return self.out(out), self.to_scalar(out[:, 0])


# --------------------------------------------------------------------------------------
# interaction block
# --------------------------------------------------------------------------------------

class V2Block(nn.Module):
    def __init__(self, *, layout, hidden, channels, edge_channels, mlp_hidden, radial_dim, radial_hidden,
                 cutoff, switch_width, avg_neighbors, so2_layers, attention, attn_heads, attn_dim, attn_kind,
                 grid_ffn, ffn_channels, grid_order, grid_act, state_dim, typical_degree, residual_scale,
                 chiral=False, ffn_bound=None, msg_receiver=False, chem_dim=0, edge_radial_cond=False,
                 n_species=0, expert_rank=0, robust=False, norm_eps=1e-6):
        super().__init__()
        self.layout, self.lmax = layout, layout.lmax
        self.cutoff, self.switch_width = float(cutoff), float(switch_width)
        self.inv_avg = 1.0 / float(avg_neighbors)
        self.typical_degree = float(typical_degree)
        L, ce = layout.lmax, edge_channels
        self.edge_channels, self.channels, self.hidden = ce, channels, hidden
        self.s_norm = nn.LayerNorm(hidden)
        # norm_eps: at high-symmetry (Wyckoff) sites odd/low orders of x vanish exactly; with eps=1e-6 the
        # normalization has slope 1/sqrt(eps) there -> energy cusp, forces up to 7.6e4 eV/A on a near-equilibrium
        # crystal (OMat24 train #2372957, scripts/probe_cusp.py).  eps >= 0.1 removes it (soft normalization).
        self.x_norm = EqRMSNorm(L, channels, eps=norm_eps)
        self.src_proj = EqLinear(L, channels, ce)
        # optional receiver equivariant features in the message (eSCN/EquiformerV2 use [x_i, x_j]; here summed)
        self.dst_proj = EqLinear(L, channels, ce, scale=0.5) if msg_receiver else None
        self.chem_dim = int(chem_dim)
        # robust=True: smooth degree normalization of the aggregate ((1 + d_typ)/(1 + D_i), D_i = sum_j env_ij)
        # and asinh-bounded invariants into the node MLP (analytic at 0, exactly equivariant).  Targets the
        # blow-ups seen on dense/compressed OMat24 batches (spike-skips |g| up to 2e7 in the ap1 probes).
        self.robust = bool(robust)
        self.src_scalar = lin(hidden, ce)
        self.dst_scalar = lin(hidden, ce, bias=False)
        n_groups = layout.n_radial_groups
        self.radial = nn.Sequential(lin(radial_dim, radial_hidden), nn.SiLU(), lin(radial_hidden, radial_hidden), nn.SiLU())
        # optional species/state-conditioned radial filters: hidden_1 = SiLU(W_r phi(r) + W_d s_i + W_s s_j)
        # (node projections are O(N); every (m, l, c) radial filter becomes (Z_i, Z_j, env)-specific)
        self.edge_radial_cond = bool(edge_radial_cond)
        if self.edge_radial_cond:
            self.rad_dst = lin(hidden, radial_hidden, bias=False, scale=0.5)
            self.rad_src = lin(hidden, radial_hidden, bias=False, scale=0.5)
        self.radial_out = lin(radial_hidden, (1 + n_groups) * ce, bias=False)
        self.register_buffer('radial_group', torch.tensor(layout.radial_group), persistent=False)
        self.so2_layers = int(so2_layers)
        if self.so2_layers not in (1, 2):
            raise ValueError('so2_layers must be 1 or 2')
        self.so2 = nn.ModuleList([SO2Linear(layout, ce, ce, extra_scalar_out=(L * ce if (i == 0 and self.so2_layers == 2) else 0),
                                            chiral=chiral)
                                  for i in range(self.so2_layers)])
        self.register_buffer('kept_degree', torch.tensor([so3.degree_index(L)[f] for f in layout.kept_flat]), persistent=False)
        self.attention = None
        if attention:
            if ce % attn_heads:
                raise ValueError('edge_channels must be divisible by attn_heads')
            self.attention = EdgeAttention(hidden, radial_hidden, (L + 1) * ce, attn_heads, attn_dim, attn_kind)
            self.attn_heads = attn_heads
        # node update
        self.inv_u = EqLinear(L, ce, ce)
        self.inv_v = EqLinear(L, ce, ce)
        n_in = hidden + ce + (L + 1) * ce + 2 + state_dim + self.chem_dim
        self.mlp = SwiGLU(n_in, mlp_hidden, hidden + (L + 1) * channels, out_scale=residual_scale,
                          n_species=n_species, expert_rank=expert_rank)
        self.agg_out = EqLinear(L, ce, channels, scale=residual_scale)
        self.register_buffer('deg', torch.tensor(so3.degree_index(L)), persistent=False)
        self.ffn = GridFFN(L, channels, ffn_channels, hidden, grid_order, grid_act, bound=ffn_bound,
                           norm_eps=norm_eps) if grid_ffn else None

    checkpoint_edges = False   # runtime inference/memory option (HyFFNextV2.set_checkpoint_edges); not architecture
    two_source = True          # fused path: single two-source gather-rotate for (src, receiver) features

    def forward(self, s, x, edge, state_atoms, n_atoms, chem=None, z=None):
        L = self.lmax
        sn = self.s_norm(s)
        if self.checkpoint_edges and torch.is_grad_enabled():
            # recompute the per-edge path in backward: only (x, sn) and the shared edge cache stay saved
            agg = torch.utils.checkpoint.checkpoint(self._edge_path, x, sn, edge, n_atoms, use_reentrant=False)
        else:
            agg = self._edge_path(x, sn, edge, n_atoms)
        return self._node_update(s, x, sn, agg, edge, state_atoms, n_atoms, chem, z)

    def _edge_path(self, x, sn, edge, n_atoms):
        src, dst = edge['src'], edge['dst']
        e = src.shape[0]
        if e == 0:
            return x.new_zeros(n_atoms, (self.lmax + 1) ** 2, self.edge_channels)
        L = self.lmax
        # 1. node-level source features
        xs = self.src_proj(self.x_norm(x))
        xs = torch.cat((xs[:, :1] + self.src_scalar(sn)[:, None], xs[:, 1:]), dim=1)
        # 2. gather + rotate into the edge frame (one bmm with the dense kept-row Wigner matrix)
        dmat = edge['wigner_dense']                                             # [E, n_kept, nsh]
        fused = edge.get('wigner_compact') is not None
        xr = self.dst_proj(self.x_norm(x)) if self.dst_proj is not None else None
        if fused and xr is not None and self.two_source:
            # one pass D (x_src + x_dst) instead of D x_src + D x_dst (saves one gather-rotate and one rotation grad)
            xe = edge_kernels.gather2_rotate(edge['wigner_compact'], xs, src, xr, dst, L, self.layout.mmax)
        else:
            if fused:                                                           # fused gather+rotate kernel
                xe = edge_kernels.gather_rotate(edge['wigner_compact'], xs, src, L, self.layout.mmax)
            else:
                xe = torch.bmm(dmat, xs.index_select(0, src))                   # [E, n_kept, C_e]
            if xr is not None:
                if fused:
                    xe = xe + edge_kernels.gather_rotate(edge['wigner_compact'], xr, dst, L, self.layout.mmax)
                else:
                    xe = xe + torch.bmm(dmat, xr.index_select(0, dst))
        # 3. receiver injection on (0,0), radial modulation, SO(2) mixing (fused in SO2Linear)
        if self.edge_radial_cond:
            r0, act0, r1, act1 = self.radial
            pre = r0(edge['rbf']) + self.rad_dst(sn).index_select(0, dst) + self.rad_src(sn).index_select(0, src)
            feat = act1(r1(act0(pre)))
        else:
            feat = self.radial(edge['rbf'])
        rad = self.radial_out(feat).view(e, 1 + self.layout.n_radial_groups, self.edge_channels)
        inv_edge = xe[:, :L + 1].reshape(e, -1)                                  # m=0 rows: invariants
        ye, extra = self.so2[0](xe, rad[:, 1:], self.dst_scalar(sn).index_select(0, dst) * rad[:, 0])
        if self.so2_layers == 2:
            gates = torch.sigmoid(extra.view(e, L, self.edge_channels))
            gate_rows = torch.cat((torch.ones_like(gates[:, :1]), gates), 1)[:, self.kept_degree]
            ye = torch.cat((F.silu(ye[:, :1]), ye[:, 1:] * gate_rows[:, 1:]), 1)
            ye, _ = self.so2[1](ye)
        # 4. envelope / attention weights (applied in the edge frame), rotate back, aggregate
        env = edge['env'][self.cutoff]
        if self.attention is not None:
            a = self.attention(sn, feat, inv_edge, src, dst, env, n_atoms)      # [E, H]
            wgt = a.repeat_interleave(self.edge_channels // self.attn_heads, dim=1) * self.inv_avg
            ye = ye * wgt[:, None, :]
        else:
            ye = ye * (env * self.inv_avg)[:, None, None]
        if edge.get('wigner_compact') is not None:                              # fused rotate+scatter kernel
            agg = edge_kernels.rotate_scatter(edge['wigner_compact'], ye, dst, n_atoms, L, self.layout.mmax)
        else:
            msg = torch.bmm(dmat.transpose(1, 2), ye)                           # [E, nsh, C_e]
            agg = torch.zeros(n_atoms, msg.shape[1], msg.shape[2], dtype=msg.dtype, device=msg.device).index_add_(0, dst, msg)
        return agg

    def _node_update(self, s, x, sn, agg, edge, state_atoms, n_atoms, chem, z):
        L = self.lmax
        # node update
        degree = edge['degree'][self.cutoff]
        coord = torch.stack((torch.log1p(degree / self.typical_degree), degree / (degree + self.typical_degree)), -1)
        if self.robust:
            agg = agg * ((1.0 + self.typical_degree) / (1.0 + degree))[:, None, None] * (self.inv_avg ** -1) / (
                1.0 + self.typical_degree)
        q = per_order_dot(self.inv_u(agg), self.inv_v(agg), L).flatten(1)       # [N, (L+1) C_e]
        a0 = agg[:, 0]
        if self.robust:
            q, a0 = torch.asinh(q), torch.asinh(a0)
        parts = (sn, a0, q, coord, state_atoms) + ((chem,) if self.chem_dim else ())
        upd = self.mlp(torch.cat(parts, -1), z)
        ds, gate = upd.split((self.hidden, (L + 1) * self.channels), -1)
        gate = gate.view(n_atoms, L + 1, self.channels)[:, self.deg]
        s = s + ds
        x = x + self.agg_out(agg) * (1.0 + gate)
        if self.ffn is not None:
            dx, ds2 = self.ffn(x, self.s_norm(s))
            x, s = x + dx, s + ds2
        return s, x


# --------------------------------------------------------------------------------------
# potential
# --------------------------------------------------------------------------------------

class FlagshipPotential(CustomPotential):
    """E = sum_t readout_t(s^t) + E_pair + E_ZBL + E_long_range (see module docstring)."""

    architecture = 'hyff_next_v2_unified'
    static_edges = False   # set True for CUDA-graph / torch.compile inference (mask instead of filter)

    def __init__(self, *, lmax=4, mmax=2, hidden=256, channels=64, edge_channels=32, mlp_hidden=512,
                 layers=4, cutoff=6.0, layer_cutoffs=None, switch_width=1.0, n_rbf=24, radial_hidden=64,
                 chem_dim=64, avg_neighbors=None, typical_degree=None, so2_layers=1,
                 attention=False, attn_heads=4, attn_dim=16, attn_kind='softmax',
                 grid_ffn=False, ffn_channels=None, grid_order=2, grid_act='poly',
                 long_range_mode='none', charge_bound=4.5, sigma_spme=1.15, ewald_k_cut=None,
                 use_dispersion=True, dipole_bound=1.5, zbl=True, pair=True, chiral=False, max_z=118,
                 ffn_bound=None, msg_receiver=False, chem_condition=False,
                 edge_radial_cond=False, expert_rank=0, exact_shifts=True, robust=False, norm_eps=1e-6, switch='c2'):
        self.shell_switch = shell_switch(switch)
        if long_range_mode not in LONG_RANGE_MODES:
            raise ValueError(f'long_range_mode must be one of {LONG_RANGE_MODES}')
        layer_cutoffs = tuple(float(r) for r in (layer_cutoffs or [cutoff] * layers))
        if len(layer_cutoffs) != layers or max(layer_cutoffs) > cutoff or min(layer_cutoffs) <= switch_width:
            raise ValueError('need one layer cutoff per layer within (switch_width, cutoff]')
        super().__init__(cutoff=cutoff, max_z=max_z, include_element_offset=True)
        self.config = dict(lmax=lmax, mmax=mmax, hidden=hidden, channels=channels, edge_channels=edge_channels,
                           layers=layers, long_range_mode=long_range_mode, attention=attention, grid_ffn=grid_ffn)
        self.lmax, self.hidden, self.channels = lmax, hidden, channels
        self.max_z = int(max_z)
        self.exact_shifts = bool(exact_shifts)   # False reproduces hyff's (TF32-GEMM) lattice_translation
        self.layout = so3.EdgeLayout(lmax, mmax)
        # constant SO(3) tables as non-persistent buffers (not in state_dict; .to()/.float() aware; fullgraph-safe)
        w_pts, w_kept, w_pfull, w_mask = so3.dense_table_tensors(lmax, self.layout.mmax)
        self.register_buffer('w_pts', w_pts, persistent=False)
        self.register_buffer('w_kept', w_kept, persistent=False)
        self.register_buffer('w_pfull', w_pfull, persistent=False)
        self.register_buffer('w_mask', w_mask, persistent=False)
        self.register_buffer('w_compact', edge_kernels.compact_index(lmax, self.layout.mmax), persistent=False)
        edge_kernels.prepare(lmax, self.layout.mmax, load_kernels=False)
        self.layer_cutoffs, self.switch_width = layer_cutoffs, float(switch_width)
        self.long_range_mode = long_range_mode
        self.chem = PeriodicTableEmbedding(max_z, chem_dim)
        self.init_scalar = lin(chem_dim, hidden)
        self.state_dim = 4
        self.state_proj = nn.Linear(self.state_dim, hidden, bias=False)
        nn.init.zeros_(self.state_proj.weight)
        self.rbf = GaussianRBF(n_rbf, cutoff)
        if avg_neighbors is None:
            avg_neighbors = [max(4.0, 0.25 * r ** 3) for r in layer_cutoffs]
        elif not isinstance(avg_neighbors, (list, tuple)):
            avg_neighbors = [float(avg_neighbors)] * layers
        typical_degree = typical_degree or avg_neighbors[-1]
        res = 1.0 / math.sqrt(layers)
        self.blocks = nn.ModuleList([
            V2Block(layout=self.layout, hidden=hidden, channels=channels, edge_channels=edge_channels,
                    mlp_hidden=mlp_hidden, radial_dim=n_rbf, radial_hidden=radial_hidden, cutoff=rc,
                    switch_width=switch_width, avg_neighbors=avg_neighbors[t], so2_layers=so2_layers,
                    attention=attention, attn_heads=attn_heads, attn_dim=attn_dim, attn_kind=attn_kind,
                    grid_ffn=grid_ffn, ffn_channels=ffn_channels or 2 * channels, grid_order=grid_order,
                    grid_act=grid_act, state_dim=self.state_dim, typical_degree=typical_degree,
                    residual_scale=res, chiral=chiral, ffn_bound=ffn_bound, msg_receiver=msg_receiver,
                    chem_dim=chem_dim if chem_condition else 0, edge_radial_cond=edge_radial_cond,
                    n_species=max_z + 1, expert_rank=expert_rank, robust=robust, norm_eps=norm_eps)
            for t, rc in enumerate(layer_cutoffs)])
        self.readout_norms = nn.ModuleList([nn.LayerNorm(hidden) for _ in layer_cutoffs])
        self.chem_condition = bool(chem_condition)
        r_in = hidden + (chem_dim if chem_condition else 0)
        self.readouts = nn.ModuleList([nn.Sequential(lin(r_in, hidden // 2), nn.SiLU(), lin(hidden // 2, 1, scale=1e-2))
                                       for _ in layer_cutoffs])
        self.pair = bool(pair)
        if pair:
            self.pair_proj = lin(chem_dim, 2 * n_rbf, bias=False, scale=0.05)
        self.zbl = AnalyticalZBL(max_z=max_z, outer_cov_scale=.65, max_cutoff=cutoff) if zbl else None
        self.physical_lr = None
        self.ewald_k_cut = ewald_k_cut
        if long_range_mode != 'none':
            self.physical_lr = ConservativeLongRange(
                hidden, chem_dim, channels, local_cutoff=cutoff, switch_width=self.switch_width,
                use_dipoles=long_range_mode == 'spme_qeq_dipole_bj', dipole_bound=dipole_bound,
                charge_bound=charge_bound, sigma_spme=sigma_spme, use_dispersion=use_dispersion, max_z=max_z)
        self.register_buffer('padding_displacement', torch.tensor([1., 0., 0.]), persistent=False)

    def set_checkpoint_edges(self, blocks='all'):
        """Runtime memory option: recompute the per-edge path of the selected blocks in backward (non-reentrant
        torch.utils.checkpoint). blocks: 'all' | 'none' | iterable of block indices. Numerics unchanged."""
        sel = set(range(len(self.blocks))) if blocks == 'all' else set() if blocks in (None, 'none') else set(blocks)
        for i, blk in enumerate(self.blocks):
            blk.checkpoint_edges = i in sel
        return self

    # ---------------------------------------------------------------- energy entry point (exact shifts)
    def energy(self, batch: dict, edges=None) -> torch.Tensor:
        """As CustomPotential.energy, but periodic translations are formed exactly (no TF32 GEMM)."""
        if not self.exact_shifts:
            return CustomPotential.energy(self, batch, edges)
        if edges is None:
            edges = radius_edges(batch, self.cutoff)
        inputs = dict(batch)
        if isinstance(edges, PeriodicEdges):
            inputs['edge_index'] = edges.edge_index
            inputs['shifts'] = exact_lattice_translation(inputs, edges.unit_shifts, edges.edge_index[1],
                                                         inputs['positions'].dtype)
        else:
            inputs['edge_index'] = edges
        graph_energy = self(inputs)
        if self.element_offset is not None:
            atom_offsets = self.element_offset(inputs['atomic_numbers']).squeeze(-1)
            graph_energy = graph_energy + graph_sum(atom_offsets, inputs['batch'], graph_energy.shape[0]).to(
                graph_energy.dtype)
        from hyff.weights import add_energy_reference
        return add_energy_reference(self, graph_energy, inputs['atomic_numbers'], inputs['batch'])

    # ---------------------------------------------------------------- geometry
    def edge_cache(self, batch):
        pos = batch['positions']
        src, dst = batch['edge_index']
        shifts = batch.get('shifts')
        valid = batch.get('edge_valid')
        if valid is None:
            valid = src != dst
            if shifts is not None:
                valid = valid | shifts.ne(0).any(-1)
        disp = pos.index_select(0, src) - pos.index_select(0, dst)
        if shifts is not None:
            disp = disp + shifts
        if self.static_edges:
            # inference fast path: no data-dependent filtering (static shapes, no host sync);
            # padding/out-of-range edges get exactly zero envelope and zero derivatives
            disp = torch.where(valid[:, None], disp, self.padding_displacement.to(disp))
            r = torch.linalg.vector_norm(disp, dim=-1)
            active = valid & (r < self.cutoff)
        else:
            r = torch.linalg.vector_norm(torch.where(valid[:, None], disp, self.padding_displacement.to(disp)), dim=-1)
            keep = valid & (r < self.cutoff)
            src, dst, disp, r = src[keep], dst[keep], disp[keep], r[keep]
            active = None
        u = disp / r[:, None]
        rot = so3.edge_frame(u)
        n_atoms = pos.shape[0]
        env, degree = {}, {}
        for rc in set(self.layer_cutoffs):
            env[rc] = self.shell_switch(r, rc, self.switch_width)
            if active is not None:
                env[rc] = env[rc] * active
            degree[rc] = torch.zeros(n_atoms, dtype=r.dtype, device=r.device).index_add_(0, dst, env[rc])
        dense = so3.wigner_dense_from_tables(rot, self.lmax, self.w_pts, self.w_kept, self.w_pfull, self.w_mask)
        use_fused = is_nvidia_cuda(dense.device) and dense.dtype == torch.float32 and not self.training
        return dict(src=src, dst=dst, r=r, u=u, rbf=self.rbf(r), env=env, degree=degree, active=active,
                    wigner_dense=dense,
                    wigner_compact=(edge_kernels.compact(dense, self.lmax, self.layout.mmax, self.w_compact)
                                    if use_fused else None))

    # ---------------------------------------------------------------- forward
    def forward(self, batch):
        pos, z = batch['positions'], batch['atomic_numbers']
        ids = batch['batch']
        n_graphs = batch['ptr'].numel() - 1
        n_atoms = pos.shape[0]
        counts = (batch['ptr'][1:] - batch['ptr'][:-1]).to(pos.dtype).clamp_min(1)
        charge = batch.get('total_charge', pos.new_zeros(n_graphs)).to(pos.dtype).reshape(n_graphs)
        spin = batch.get('multiplicity', pos.new_ones(n_graphs)).to(pos.dtype).reshape(n_graphs) - 1
        state = torch.stack((charge / counts, spin / counts, 0.25 * charge, 0.25 * spin), -1)[ids]
        edge = self.edge_cache(batch)
        chem = self.chem(z)
        s = self.init_scalar(chem) + self.state_proj(state)
        x = s.new_zeros(n_atoms, so3.n_sh(self.lmax), self.channels)
        atom_e = s.new_zeros(n_atoms)
        scale = 1.0 / math.sqrt(len(self.blocks))
        for block, norm, readout in zip(self.blocks, self.readout_norms, self.readouts):
            s, x = block(s, x, edge, state, n_atoms, chem if self.chem_condition else None, z)
            r_in = torch.cat((norm(s), chem), -1) if self.chem_condition else norm(s)
            atom_e = atom_e + scale * readout(r_in).squeeze(-1)
        energy = graph_sum(atom_e, ids, n_graphs)
        src, dst, r = edge['src'], edge['dst'], edge['r']
        outer = edge['env'][max(self.layer_cutoffs)]
        if self.pair:
            pu, pv = self.pair_proj(chem).chunk(2, -1)
            pus, pud, pvs, pvd = (t.index_select(0, i) for t, i in ((pu, src), (pu, dst), (pv, src), (pv, dst)))
            pair = 0.25 * ((pus * pvd + pvs * pud) * edge['rbf']).sum(-1) * outer
            energy = energy + graph_sum(pair, ids[dst], n_graphs)
        if self.zbl is not None:
            act = edge['active'] if edge['active'] is not None else torch.ones_like(r, dtype=torch.bool)
            e_zbl = self.zbl(z[src], z[dst], r, act)
            # exact no-op in eager (inactive edges are 0); prevents an inductor-compiled NaN on inactive edges
            # (measured: compiled energy NaN with finite forces before this guard, tests/debug_zbl2.py)
            e_zbl = torch.where(act, e_zbl, torch.zeros_like(e_zbl))
            energy = energy + graph_sum(e_zbl, ids[dst], n_graphs)
        if self.physical_lr is not None:
            energy = energy + self.long_range(batch, s, x, chem, z, src, dst, r, outer, ids, charge, n_graphs)
        return energy

    # ---------------------------------------------------------------- long range
    # ---------------------------------------------------------------- fixed-system inference binding
    def bind_fixed_system(self, batch):
        """Specialize long-range branches for ONE fixed system (MD / CUDA-graph capture): resolves the
        periodicity branch, the reciprocal-mode topology and the dispersion pair list once, so the forward
        has no host syncs.  Bound tensors are NON-PERSISTENT registered buffers (fixed_*) so .to() and capture
        adapters see/hash them; scalar metadata lives in self._fixed.  The forward reads the buffers directly.
        Validate a new system with check_fixed_system(batch) (untimed); rebinding requires a new captured graph."""
        cell, pbc = batch.get('cell'), batch.get('pbc')
        n = batch['positions'].shape[0]
        if batch['ptr'].numel() != 2:
            raise ValueError('bind_fixed_system requires a single graph')
        periodic = cell is not None and (pbc is None or bool(pbc.any()))
        if periodic and pbc is not None and not bool(pbc.all()):
            raise ValueError('partially periodic systems are not supported')
        self.unbind_fixed_system()
        meta = dict(periodic=periodic, n=n, k_cut=None, candidates=None)
        dev = batch['positions'].device
        if periodic and self.long_range_mode == 'periodic_ewald':
            lr = self.physical_lr
            k_cut = 6.325 / lr.sigma_spme if self.ewald_k_cut is None else self.ewald_k_cut
            topo = build_reciprocal_topology(cell.reshape(1, 3, 3), k_cut)
            meta.update(k_cut=topo.k_cut, candidates=topo.candidates)
            i, j = torch.triu_indices(n, n, 1, device=dev)
            for name, value in (('modes', topo.modes), ('graph_idx', topo.graph_idx), ('basis', topo.basis),
                                ('pair_i', i), ('pair_j', j)):
                self.register_buffer('fixed_' + name, value, persistent=False)
        if cell is not None:
            self.register_buffer('fixed_cell', cell.detach().clone(), persistent=False)
        if pbc is not None:
            self.register_buffer('fixed_pbc', pbc.detach().clone(), persistent=False)
        self._fixed = meta
        self.static_edges = True
        return meta

    def check_fixed_system(self, batch):
        """Untimed validation that ``batch`` matches the bound system (atom count, cell, pbc)."""
        meta = getattr(self, '_fixed', None)
        if meta is None:
            raise ValueError('no system bound')
        if batch['positions'].shape[0] != meta['n'] or batch['ptr'].numel() != 2:
            raise ValueError('atom count / graph count differs from the bound system')
        cell, pbc = batch.get('cell'), batch.get('pbc')
        if (cell is None) != (getattr(self, 'fixed_cell', None) is None) or (
                cell is not None and not torch.equal(cell.detach(), self.fixed_cell)):
            raise ValueError('cell differs from the bound system; rebind (and recapture)')
        bound_pbc = getattr(self, 'fixed_pbc', None)
        if (pbc is None) != (bound_pbc is None) or (pbc is not None and not torch.equal(pbc, bound_pbc)):
            raise ValueError('pbc differs from the bound system (presence or value)')
        return True

    def unbind_fixed_system(self):
        for name in ('modes', 'graph_idx', 'basis', 'pair_i', 'pair_j', 'cell', 'pbc'):
            if 'fixed_' + name in self._buffers:
                del self._buffers['fixed_' + name]
        self._fixed = None

    def _fixed_topology(self):
        meta = self._fixed
        return ReciprocalTopology(self.fixed_modes, self.fixed_graph_idx, self.fixed_basis, meta['k_cut'],
                                  meta['candidates'])

    def long_range(self, batch, s, x, chem, z, src, dst, r, outer, ids, charge, n_graphs):
        lr = self.physical_lr
        pos = batch['positions']
        cell, pbc = batch.get('cell'), batch.get('pbc')
        vector = x[:, [3, 1, 2], :]          # l = 1 rows (y, z, x) -> Cartesian (x, y, z)
        alloc = s.new_zeros(s.shape[0], 2)
        fixed = getattr(self, '_fixed', None)
        if fixed is not None:
            periodic = fixed['periodic']
        else:
            periodic = cell is not None and (pbc is None or bool(pbc.any()))
        if self.long_range_mode == 'spme_qeq_dipole_bj' or not periodic:
            return lr(pos=pos, scalar=s, vector=vector, chem=chem, elec_alloc=alloc, z=z, src=src, dst=dst,
                      dist=r, outer_env=outer, batch_idx=ids, total_charge=charge, n_graphs=n_graphs,
                      cell=cell, pbc=pbc)
        mixed_pbc = fixed is None and pbc is not None and not bool(pbc.all())
        if mixed_pbc:
            if bool((pbc.any(-1) & ~pbc.all(-1)).any()):
                raise ValueError('periodic_ewald requires each graph to be fully 3D-periodic or fully isolated')
        cell = cell.reshape(n_graphs, 3, 3)
        k_cut = 6.325 / lr.sigma_spme if self.ewald_k_cut is None else self.ewald_k_cut
        with torch.autocast(device_type=pos.device.type, enabled=False):
            q, self_atom, b6, mu = lr.predict_atomic_multipoles(s, vector, chem, alloc, z, ids, charge, n_graphs)
            short = lr._short_range_element_coulomb_correction(q, z, src, dst, r, outer)
            energy = graph_sum(self_atom, ids, n_graphs)
            energy = energy + graph_sum(short, ids.index_select(0, dst), n_graphs)
            if fixed is not None:
                energy = energy + dense_ewald_single(pos, cell, q, lr.sigma_spme, self.ewald_k_cut,
                                                     topology=self._fixed_topology())
                if b6 is not None:
                    energy = energy + pair_dispersion_single(pos, cell, b6, (self.fixed_pair_i, self.fixed_pair_j),
                                                             lr.disp_s6, lr.disp_r0_pow6, lr.periodic_disp_cutoff)
                return energy
            # Estimate half-space reciprocal mode count: (k_cut^3 * V) / (12 * pi^2).
            # Fall back smoothly to exact SPME FFT mesh for huge vacuum cells (e.g. 50 A diatomics/slabs)
            # or large periodic batches whose direct Ewald mode count would exceed memory/mode budgets.
            volumes = torch.linalg.det(cell.detach().double()).abs()
            est_modes = volumes * (k_cut ** 3 / (12.0 * math.pi ** 2))
            if not mixed_pbc and n_graphs == 1:
                if float(est_modes[0]) <= 200_000:
                    energy = energy + dense_ewald_single(pos, cell, q, lr.sigma_spme, self.ewald_k_cut)
                else:
                    energy = energy + lr._periodic_single_system(pos, cell, q, None, mu)
                if b6 is not None:
                    energy = energy + batched_periodic_dispersion_energy(
                        pos, cell, b6, ids, n_graphs, s6=lr.disp_s6, r0=lr.disp_r0_pow6 ** (1 / 6),
                        r_cut=lr.periodic_disp_cutoff)
            elif not mixed_pbc and float(est_modes.sum()) <= 500_000:
                energy = energy + batched_periodic_ewald_energy(pos, cell, q, ids, n_graphs, sigma=lr.sigma_spme,
                                                                k_cut=self.ewald_k_cut, mu=mu)
                if b6 is not None:
                    energy = energy + batched_periodic_dispersion_energy(
                        pos, cell, b6, ids, n_graphs, s6=lr.disp_s6, r0=lr.disp_r0_pow6 ** (1 / 6),
                        r_cut=lr.periodic_disp_cutoff)
            else:
                values = []
                for g in range(n_graphs):
                    sel = ids == g
                    pg, qg = pos[sel], q[sel]
                    bg = b6[sel] if b6 is not None else None
                    mug = mu[sel] if mu is not None else None
                    is_per = pbc is None or bool(pbc[g].all())
                    if not is_per:
                        g_ids = torch.zeros(len(pg), device=pos.device, dtype=torch.long)
                        values.append(lr._isolated_all_pairs(pg, qg, bg, mug, g_ids, 1)[0])
                    else:
                        cg = cell[g:g + 1]
                        if float(est_modes[g]) <= 200_000:
                            eg = dense_ewald_single(pg, cg, qg, lr.sigma_spme, self.ewald_k_cut)[0]
                        else:
                            eg = lr._periodic_single_system(pg, cg, qg, None, mug)[0]
                        if bg is not None:
                            g_ids = torch.zeros(len(pg), device=pos.device, dtype=torch.long)
                            eg = eg + batched_periodic_dispersion_energy(
                                pg, cg, bg, g_ids, 1, s6=lr.disp_s6, r0=lr.disp_r0_pow6 ** (1 / 6),
                                r_cut=lr.periodic_disp_cutoff)[0]
                        values.append(eg)
                energy = energy + torch.stack(values)
        return energy

    def parameter_summary(self):
        groups = {}
        for name, p in self.named_parameters():
            key = name.split('.')[0]
            if key == 'blocks':
                parts = name.split('.')
                key = 'blocks.' + parts[2]
            groups[key] = groups.get(key, 0) + p.numel()
        return dict(total=sum(p.numel() for p in self.parameters()), groups=groups)


def graph_sum(values, index, n_graphs):
    """Per-graph float64 sum of per-atom / per-edge energies.

    One graph -> a plain reduction. torch 2.7.1 Inductor miscompiles the single-graph scatter (index_add into a
    length-1 buffer) when the row count is not a multiple of its block: padded lanes are added unmasked to the
    energy (water-2586 L5m2 s2500: compiled energy +4.23 eV unbound, +77.63 eV with bind_fixed_system, forces
    correct; Si-2048 exact; results/compile_energy_check_L5m2_s2500.json). Several graphs -> index_add (eager
    training path)."""
    v = values.double()
    if n_graphs == 1:
        return v.sum().reshape(1)
    return v.new_zeros(n_graphs).index_add(0, index, v)


_TOPOLOGY_CACHE = {}


def dense_ewald_single(pos, cell, q, sigma, k_cut=None, mode_chunk=16384, topology=None):
    """Gaussian Ewald energy of ONE periodic graph via dense mode x atom phases (inference fast path).

    Same convention and finite mode set as ``batched_periodic_ewald_energy`` (half-space modes of the
    reduced basis inside |k| <= k_cut, tin-foil, kernel-consistent background), but phases are formed
    by a dense [modes, atoms] product instead of packed scatter.  Exact cell/position derivatives.
    ``topology`` (from bind_fixed_system) skips the host-side mode selection entirely.
    """
    k_cut = 6.325 / sigma if k_cut is None else k_cut
    topo = topology
    if topo is None:
        # integer mode selection depends only on the cell; cache it for fixed-cell inference (MD)
        key = (tuple(cell.detach().reshape(-1).double().cpu().tolist()), float(k_cut), str(cell.device))
        topo = _TOPOLOGY_CACHE.get(key)
        if topo is None:
            topo = build_reciprocal_topology(cell, k_cut)
            if len(_TOPOLOGY_CACHE) > 8:
                _TOPOLOGY_CACHE.clear()
            _TOPOLOGY_CACHE[key] = topo
    reduced = topo.basis.double() @ cell.double()
    inverse = torch.linalg.inv_ex(reduced)[0][0]
    volume = torch.linalg.det(cell.double()).abs()[0]
    frac = pos.double() @ inverse
    frac = frac - frac.detach().floor()
    energy = -q.double().square().sum() / (sigma * SQRT_2PI)
    energy = energy + (pos.sum().double() + cell.sum().double()) * 0
    dtype = torch.float64 if pos.dtype == torch.float64 else torch.float32
    modes = topo.modes
    qd = q.to(dtype)
    for start in range(0, modes.shape[0], mode_chunk):
        n = modes[start:start + mode_chunk].double()
        k = 2 * math.pi * (n @ inverse.T)
        k2 = k.square().sum(-1)
        cycles = frac @ n.T                                  # [N, M] fp64
        phase = ((cycles - cycles.detach().round()) * (2 * math.pi)).to(dtype)
        re = qd @ torch.cos(phase)
        im = qd @ torch.sin(phase)
        weight = (4 * math.pi / volume) * torch.exp(-.5 * sigma ** 2 * k2) / k2
        energy = energy + (weight * (re.double().square() + im.double().square())).sum()
    return (COULOMB_EV_A * energy).reshape(1)


def pair_dispersion_single(pos, cell, b6, pairs, s6, r0_pow6, r_cut, switch_width=1.5):
    """Single-graph BJ dispersion with a pre-bound unordered pair list; identical to
    batched_periodic_dispersion_energy(edge_index=None) (fractional-rounding image, continuum tail)."""
    src, dst = pairs
    geometry = cell.double().reshape(3, 3)
    displacement = pos.index_select(0, src).double() - pos.index_select(0, dst).double()
    inverse = torch.linalg.inv_ex(geometry)[0]
    images = (displacement.detach() @ inverse.detach()).round()
    displacement = displacement - images @ geometry
    r2 = displacement.square().sum(-1).clamp_min(1e-8)
    u = ((r_cut - r2.sqrt()) / switch_width).clamp(0, 1)
    switch = u.pow(3) * (10 - 15 * u + 6 * u.square())
    s6 = torch.as_tensor(s6, dtype=torch.float64, device=pos.device)
    energy = (-s6 * b6.index_select(0, src).double() * b6.index_select(0, dst).double() * switch
              / (r2.pow(3) + r0_pow6)).sum()
    volume = torch.linalg.det(geometry).abs()
    tail = -2 * math.pi * s6 * b6.double().sum().square() / (3 * volume * r_cut ** 3)
    return (energy + tail + pos.sum().double() * 0).reshape(1)


RUNGS = {
    'v2_a_l4_full6': dict(attention=False, grid_ffn=False, long_range_mode='none'),
    'v2_b_attn': dict(attention=True, grid_ffn=False, long_range_mode='none'),
    'v2_c_lebedev_wbn': dict(attention=True, grid_ffn=True, long_range_mode='none'),
    'v2_d_periodic_lr': dict(attention=True, grid_ffn=True, long_range_mode='periodic_ewald'),
}


def build_model(config: Mapping) -> FlagshipPotential:
    """Factory entry point: ``"model_id": "hyff.models.c160_unified:build_model"``.

    Accepts an optional ``rung`` key that applies one of RUNGS before explicit overrides.
    """
    values = dict(config)
    values.pop('atomic_numbers', None)
    rung = values.pop('rung', None)
    if rung is not None:
        values = {**RUNGS[rung], **values}
    for key in ('layer_cutoffs',):
        if values.get(key) is not None:
            values[key] = tuple(values[key])
    return FlagshipPotential(**values)


MODEL_ID = 'hyff-next-v2-unified'
