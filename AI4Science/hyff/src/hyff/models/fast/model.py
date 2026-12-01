"""Charge-conditioned equivariant interactions shared by the two fast force fields."""
from __future__ import annotations

import math
from typing import Mapping, Sequence

import torch
from torch import nn
import torch.nn.functional as F

from hyff.models.switches import shell_switch
from hyff.models.custom import CustomPotential
from hyff.models.base_model import install as install_fp64_layernorm
from hyff.models.hyff_next import (
    AnalyticalZBL, ClampedRadialBasis, ConservativeLongRange, HyFFNextBlock,
    PeriodicTableEmbedding,
)
from hyff.models.l2_potential import (
    _channel_tensor_square, _channel_tensor_vector, _channel_vector_tensor,
    _linear, _quadrupole, _tensor_dot_direction, smooth_switch,
)
from hyff.models.next_element import ElementSwiGLU, element_groups
from hyff.models.next_node import smooth_norm


class SmoothNextBlock(HyFFNextBlock):
    """HyFFNextBlock with the cancellation-free smooth invariants (production choice).

    Optional ``gram`` (additive option, default off): append the off-diagonal cross-channel Gram invariants
    v^_a.v^_b and t^_a.t^_b (a<b) of the normalized node vectors/tensors to the node-MLP input
    (O(3)-invariant, bounded, smooth; T(T-1) extra features).
    """

    smooth_invariants = True
    gram = False

    def _node_step(self, scalar, vector, tensor, degree, chem, batch_idx,
                   totals_qm, graph_state, n_graphs, *routing):
        scalar, alloc = self.elec_attn(scalar, chem, batch_idx, totals_qm, graph_state, n_graphs)
        vu, vv = self.vector_uv(vector).chunk(2, -1)
        tu, tv = self.tensor_uv(tensor).chunk(2, -1)
        v_sq, t_sq = vv.double().square().sum(1), tv.double().square().sum(1)
        v_unit = (vv.double() * torch.rsqrt(1 + v_sq)[:, None]).to(vv.dtype)
        t_unit = (tv.double() * torch.rsqrt(1 + t_sq)[:, None]).to(tv.dtype)
        vt, tt = _channel_tensor_vector(t_unit, v_unit), _channel_tensor_square(t_unit)
        invariants = (smooth_norm(v_sq).to(scalar.dtype), smooth_norm(t_sq).to(scalar.dtype),
                      (tt * t_unit).sum(1), (v_unit * vt).sum(1), vt.square().sum(1))
        coord = torch.stack((torch.log1p(degree / self.typical_degree),
                             degree / (degree + self.typical_degree)), -1)
        if self.gram:
            iu = torch.triu_indices(self.tensor_hidden, self.tensor_hidden, 1, device=scalar.device)
            gv = torch.einsum('nca,ncb->nab', v_unit, v_unit)[:, iu[0], iu[1]]
            gt = torch.einsum('nca,ncb->nab', t_unit, t_unit)[:, iu[0], iu[1]]
            invariants = invariants + (gv.to(scalar.dtype), gt.to(scalar.dtype))
        update = self.update_mlp(torch.cat((self.update_norm(scalar), *invariants, coord), -1),
                                 torch.cat((chem, alloc), -1), *routing)
        us, uvd, uv, utd, ut = update.split((self.hidden,) + (self.tensor_hidden,) * 4, -1)
        vd = torch.asinh((vu.double() * vv.double()).sum(1)).to(scalar.dtype)
        td = torch.asinh((tu.double() * tv.double()).sum(1)).to(scalar.dtype)
        scalar = scalar + us + self.invariant_out(torch.cat((uvd * vd, utd * td), -1))
        vc = _channel_tensor_vector(tu, v_unit)
        tc = _channel_vector_tensor(vu, v_unit)
        vector = vector + torch.tanh(uv)[:, None] * (vu + torch.tanh(self.vector_tensor_gain)[None, None] * vc)
        tensor = tensor + torch.tanh(ut)[:, None] * (tu + torch.tanh(self.vector_vector_gain)[None, None] * tc)
        return scalar, vector, tensor, alloc


class RankedElementSwiGLU(ElementSwiGLU):
    """ElementSwiGLU with an explicit low-rank width (stock: rank = ff//8)."""

    def __init__(self, in_dim, ff_dim, out_dim, cond_dim, chemistry, gate_init, rank):
        nn.Module.__init__(self)
        rank = int(rank)
        self.condition = _linear(cond_dim, rank, bias=False)
        with torch.no_grad():
            gain = 1 + .1 * F.linear(chemistry, self.condition.weight[:, :-2]).tanh()

            def bank(rows, cols, scale):
                template = nn.init.xavier_uniform_(chemistry.new_empty(rows, cols))
                weights = chemistry.new_empty(len(chemistry), rows, cols)
                weights.normal_(std=.02 * (2 / (rows + cols)) ** .5)
                return nn.Parameter(weights.add_(template * scale))
            self.w_in = bank(rank, in_dim, gain[:, :, None])
            self.w_gate_up = bank(2 * ff_dim, rank, gain[:, None, :])
            self.w_down = bank(rank, ff_dim, gain[:, :, None])
            self.w_out = bank(out_dim, rank, gain[:, None, :])
        self.bias = nn.Parameter(chemistry.new_zeros(len(chemistry), 2 * ff_dim))
        self.out_gate = nn.Parameter(chemistry.new_full((out_dim,), gate_init))


def leanify(block, sender_layers=2, identity_edge_io=False):
    """Lean node-path options (fewer node GEMMs); equations stay O(3)-equivariant."""
    if sender_layers == 1:
        msg_dim = block.sender_proj[-1].weight.shape[0]
        block.sender_proj = _linear(block.hidden, msg_dim)
    elif sender_layers != 2:
        raise ValueError('sender_layers must be 1 or 2')
    if identity_edge_io:
        if block.tensor_hidden != block.edge_hidden:
            raise ValueError('identity_edge_io requires tensor_hidden == edge_hidden')
        for name in ('edge_vector_in', 'edge_tensor_in', 'edge_vector_out', 'edge_tensor_out'):
            if hasattr(block, name):
                setattr(block, name, nn.Identity())
    return block


def _smooth_unit_invariants(vv, tv, dtype):
    """Five smooth O(3) invariants of per-channel vectors/tensors (same as SmoothNextBlock)."""
    v_sq, t_sq = vv.double().square().sum(1), tv.double().square().sum(1)
    v_unit = (vv.double() * torch.rsqrt(1 + v_sq)[:, None]).to(vv.dtype)
    t_unit = (tv.double() * torch.rsqrt(1 + t_sq)[:, None]).to(tv.dtype)
    vt, tt = _channel_tensor_vector(t_unit, v_unit), _channel_tensor_square(t_unit)
    return torch.cat((smooth_norm(v_sq).to(dtype), smooth_norm(t_sq).to(dtype), (tt * t_unit).sum(1),
                      (v_unit * vt).sum(1), vt.square().sum(1)), -1)


class LiteFirstBlock(HyFFNextBlock):
    """MLP-free first hop (design-panel arch P1). Keeps the 3-path scalar-source transport, degree rescale,
    receiver gate and exits; replaces the node step by s1 = s + W_s(a g_s) + W_inv phi(v1, t1) (zero-init W_inv),
    v1 = W_v(b g_v), t1 = W_t(c g_t). No UV mixes, no update MLP, no tails.
    """

    kind = 'lite'

    def __init__(self, *args, **kwargs):
        super().__init__(*args, **kwargs)
        del self.update_mlp, self.vector_uv, self.tensor_uv, self.invariant_out, self.update_norm
        del self.vector_tensor_gain, self.vector_vector_gain
        self.lite_inv = nn.Linear(5 * self.tensor_hidden, self.hidden, bias=False)
        nn.init.zeros_(self.lite_inv.weight)

    def forward(self, scalar, vector, tensor, chem, radial, direction, quadrupole,
                src, dst, envelope, batch_idx, totals_qm, graph_state, n_graphs, *routing):
        norm = self.scalar_norm(scalar)
        n, c = len(scalar), self.edge_hidden
        degree = scalar.new_zeros(n).index_add(0, dst, envelope)
        weight = self.message_scale * envelope
        messages = (self.sender_proj(norm)[src] * self.radial_fc2(F.silu(self.radial_fc1(radial))) * weight[:, None])
        ms, vr, tr = messages.chunk(3, -1)
        a = scalar.new_zeros(n, c).index_add(0, dst, ms)
        b = vector.new_zeros(n, 3, c).index_add(0, dst, vr[:, None] * direction[:, :, None])
        c_out = tensor.new_zeros(n, 5, c).index_add(0, dst, tr[:, None] * quadrupole[:, :, None])
        a, b, c_out = self._scale_aggregates(a, b, c_out, degree)
        gs, gv, gt = (1 + self.receiver_proj(norm)).chunk(3, -1)
        ds = self.edge_scalar_out(a * gs)
        v1 = vector + self.edge_vector_out(b * gv[:, None])
        t1 = tensor + self.edge_tensor_out(c_out * gt[:, None])
        scalar = scalar + ds
        scalar, alloc = self.elec_attn(scalar, chem, batch_idx, totals_qm, graph_state, n_graphs)
        scalar = scalar + self.lite_inv(_smooth_unit_invariants(v1, t1, scalar.dtype))
        return scalar, v1, t1, alloc


class ScalarTerminalBlock(HyFFNextBlock):
    """Scalar-output last rich block (design-panel codesign P1, MACE-style last layer).
    Edge messages keep only the scalar closures: m = ms + vt (v_j.u) + tg (u.T_j.u) (3C channels instead of 7C);
    only the C-channel scalar aggregate is scattered; s1 = s + W_s(a g_s); s2 = s1 + MLP([LN(s1), coord], cond).
    Vector/tensor states pass through unchanged (they are not consumed after this block when readout is final-only
    and dipoles are off).
    """

    kind = 'scalar_terminal'

    def __init__(self, hidden, tensor_hidden, edge_hidden, mlp_hidden, chem_dim, n_rbf, *, mlp_factory, **kwargs):
        super().__init__(hidden, tensor_hidden, edge_hidden, mlp_hidden, chem_dim, n_rbf, **kwargs)
        if self.input_is_scalar:
            raise ValueError('scalar terminal cannot be the first block')
        c = edge_hidden
        self.sender_proj = _linear(hidden, 3 * c)
        self.radial_fc2 = _linear(self.radial_fc1.out_features, 3 * c)
        self.receiver_proj = nn.Linear(hidden, c, bias=False)
        nn.init.zeros_(self.receiver_proj.weight)
        self.deg_logit = nn.Parameter(torch.zeros(c))
        del self.edge_vector_out, self.edge_tensor_out, self.vector_uv, self.tensor_uv, self.invariant_out
        del self.vector_tensor_gain, self.vector_vector_gain
        self.update_mlp = mlp_factory(hidden + 2, hidden)

    def forward(self, scalar, vector, tensor, chem, radial, direction, quadrupole,
                src, dst, envelope, batch_idx, totals_qm, graph_state, n_graphs, *routing):
        norm = self.scalar_norm(scalar)
        n, c = len(scalar), self.edge_hidden
        degree = scalar.new_zeros(n).index_add(0, dst, envelope)
        weight = self.message_scale * envelope
        messages = (self.sender_proj(norm)[src] * self.radial_fc2(F.silu(self.radial_fc1(radial))) * weight[:, None])
        ms, vt, tg = messages.chunk(3, -1)
        v, t = self.edge_vector_in(vector)[src], self.edge_tensor_in(tensor)[src]
        _, ts = _tensor_dot_direction(t, direction)
        vs = (v * direction[:, :, None]).sum(1)
        a = scalar.new_zeros(n, c).index_add(0, dst, ms + vt * vs + tg * ts)
        log_ratio = torch.log((1 + self.typical_degree) / (1 + degree))
        a = a * torch.exp(log_ratio[:, None] * torch.sigmoid(self.deg_logit)[None])
        scalar = scalar + self.edge_scalar_out(a * (1 + self.receiver_proj(norm)))
        scalar, alloc = self.elec_attn(scalar, chem, batch_idx, totals_qm, graph_state, n_graphs)
        coord = torch.stack((torch.log1p(degree / self.typical_degree), degree / (degree + self.typical_degree)), -1)
        scalar = scalar + self.update_mlp(torch.cat((self.update_norm(scalar), coord), -1),
                                          torch.cat((chem, alloc), -1), *routing)
        return scalar, vector, tensor, alloc


class ThinScalarShell(nn.Module):
    """Scalar-only outer shell: a_i = g(s_i) * sum_j f(s_j) * R(r_ij) * env; s_i += W a_i.

    O(E*C) with C ~ 4-8 channels and a single path; no vector/tensor state.
    """

    kind = 'thin0'

    def __init__(self, hidden, n_rbf, channels, *, cutoff, switch_width, typical_degree, residual_scale):
        super().__init__()
        self.hidden, self.channels = hidden, channels
        self.cutoff, self.switch_width = float(cutoff), float(min(switch_width, cutoff))
        self.typical_degree = float(typical_degree)
        self.norm = nn.LayerNorm(hidden)
        self.sender = nn.Sequential(_linear(hidden, hidden), nn.SiLU(), _linear(hidden, channels))
        self.receiver = nn.Linear(hidden, channels, bias=False)
        nn.init.zeros_(self.receiver.weight)
        rad = max(32, 4 * channels)
        self.radial_fc1, self.radial_fc2 = _linear(n_rbf, rad), _linear(rad, channels)
        self.out = nn.Sequential(_linear(channels, hidden), nn.SiLU(), _linear(hidden, hidden))
        with torch.no_grad():
            self.out[-1].weight.mul_(residual_scale)

    def forward(self, scalar, radial, src, dst, envelope):
        n = self.norm(scalar)
        msg = self.sender(n)[src] * self.radial_fc2(F.silu(self.radial_fc1(radial))) * (0.25 * envelope)[:, None]
        agg = scalar.new_zeros(len(scalar), self.channels).index_add(0, dst, msg)
        agg = agg * math.sqrt(1.0 / (1.0 + self.typical_degree))
        agg = agg * (1 + self.receiver(n))
        return scalar + self.out(agg)


class DSFLongRange(ConservativeLongRange):
    """QEq charges (O(N), exactly charge-conserving) + Gaussian-consistent damped-shifted-force Coulomb.

    v2 (after r-161 code review 2026-11-20): Ewald-style split of the Gaussian pair kernel
    b0(r; s) = erf(r/(sqrt2 s))/r (s = sigma_spme) into short phi(r) = b0(r; s) - erf(r/g)/r and a
    smooth long part erf(r/g)/r, g = sqrt(2 s^2 + 1/alpha^2). The long part is replaced by the DSF
    neutralizing self term (exact for a compact neutral cluster up to O(alpha^3)):
      E_C = 1/2 K sum_{i!=j, r<rc} q_i q_j S(r) [phi_sf(r) + D_ij(r)]
            - K (phi(rc)/2 + 1/(sqrt(pi) g)) sum_i q_i^2
      phi_sf = phi(r) - phi(rc) - (r - rc) phi'(rc)    (shift constants from the FULL phi, float64)
      D_ij   = b0(r; sigma_ij) - b0(r; s)               (element-width correction, inside rc, not
                                                         on the short local graph)
      S      = smooth_switch(r, rc, 1.0)                (makes the pair term C2 at rc)
    + BJ dispersion -s6 b6_i b6_j smooth_switch(r, rc, 1.5)/(r^6 + r0^6) on the same pairs,
    + QEq self energy 1/2 eta0 dq^2/softness.  mode='self' keeps ONLY the QEq self energy.
    Same equations for isolated and periodic (minimum image, rc <= L_perp/2 enforced) systems.
    """

    def __init__(self, *args, rc=8.0, alpha=0.2, mode='dsf', **kwargs):
        kwargs['use_dipoles'] = False
        super().__init__(*args, **kwargs)
        self.rc, self.alpha, self.mode = float(rc), float(alpha), str(mode)
        if self.mode not in ('dsf', 'self'):
            raise ValueError("DSF mode must be 'dsf' or 'self'")
        s = math.sqrt(2.0) * self.sigma_spme            # b0(r; sigma) = erf(r/s)/r
        g = math.sqrt(s * s + 1.0 / self.alpha ** 2)     # long-range Gaussian width
        self.g = g
        rc_ = self.rc

        def phi_and_dphi(r):
            a = math.erf(r / s) / r - math.erf(r / g) / r
            da = (2 / (math.sqrt(math.pi) * s) * math.exp(-(r / s) ** 2) / r - math.erf(r / s) / r ** 2
                  - 2 / (math.sqrt(math.pi) * g) * math.exp(-(r / g) ** 2) / r + math.erf(r / g) / r ** 2)
            return a, da
        self.phi_rc, self.dphi_rc = phi_and_dphi(rc_)
        self.self_coef = 0.5 * self.phi_rc + 1.0 / (math.sqrt(math.pi) * g)

    def _sigma_atom(self, z):
        return (self.rcov[z] * (0.45 + 0.65 * torch.sigmoid(self.sigma_logit[z]))).clamp(0.30, 1.40)

    def _pairs(self, pos, q, b6, z, batch_idx, n_graphs, cell=None):
        from hyff.models.next_mol_lr import COULOMB_EV_A as K
        n = len(pos)
        idx = torch.arange(n, device=pos.device)
        out = pos.new_zeros(n_graphs, dtype=torch.float64)
        sig = self._sigma_atom(z)
        inv_cell = torch.linalg.inv(cell.to(pos.dtype)) if cell is not None else None
        step = 1024
        for start in range(0, n, step):
            rows = idx[start:start + step]
            d = pos[rows, None, :] - pos[None, :, :]
            if cell is not None:
                c = cell.to(pos.dtype)
                frac = d @ inv_cell
                d = (frac - torch.round(frac)) @ c
            r2 = d.square().sum(-1)
            mask = (batch_idx[rows, None] == batch_idx[None, :]) & (rows[:, None] != idx[None, :]) & (r2 < self.rc ** 2)
            r2s = torch.where(mask, r2.clamp_min(1e-8), torch.full_like(r2, self.rc ** 2))
            r = r2s.sqrt()
            b0 = self.coulomb_kernel(r2s, self.sigma_spme)
            phi = b0 - torch.erf(r / self.g) / r
            phi_sf = phi - self.phi_rc - (r - self.rc) * self.dphi_rc
            sig_ij = torch.sqrt(sig[rows, None].square() + sig[None, :].square())
            corr = self.coulomb_kernel(r2s, sig_ij) - b0
            sw = smooth_switch(r, self.rc, 1.0)
            e = K * q[rows, None] * q[None, :] * sw * (phi_sf + corr)
            if b6 is not None:
                swd = smooth_switch(r, self.rc, 1.5)
                e = e - self.disp_s6 * (b6[rows, None] * b6[None, :]) * swd / (r2s ** 3 + self.disp_r0_pow6)
            e_atom = 0.5 * (e * mask.to(e.dtype)).sum(1)
            out = out.index_add(0, batch_idx[rows], e_atom.double())
        return out

    def forward(self, *, pos, scalar, vector, chem, elec_alloc, z, src, dst, dist,
                outer_env, batch_idx, total_charge, n_graphs, cell=None, pbc=None):
        from hyff.models.next_mol_lr import COULOMB_EV_A as K
        with torch.amp.autocast(device_type=pos.device.type, enabled=False):
            q, self_energy, b6, _ = self.predict_atomic_multipoles(
                scalar, vector, chem, elec_alloc, z, batch_idx, total_charge, n_graphs)
            energy = pos.new_zeros(n_graphs, dtype=torch.float64).index_add(0, batch_idx, self_energy.double())
            if self.mode == 'self':
                return energy
            energy = energy.index_add(0, batch_idx, (-K * self.self_coef * q.square()).double())
            periodic = cell is not None and (pbc is None or bool(pbc.any()))
            if periodic:
                if pbc is not None and not bool(pbc.all()):
                    raise ValueError('DSF minimum-image path requires full 3D periodicity')
                if n_graphs != 1:
                    raise ValueError('DSF periodic path supports one periodic system per batch')
                c = cell[0].double()
                vol = torch.linalg.det(c).abs()
                widths = vol / torch.linalg.norm(torch.cross(c[[1, 2, 0]], c[[2, 0, 1]], dim=-1), dim=-1)
                if float(widths.min()) < 2 * self.rc:
                    raise ValueError('DSF cutoff exceeds half the perpendicular cell width')
            return energy + self._pairs(pos, q, b6, z, batch_idx, n_graphs, cell[0] if periodic else None)


class TruncDispLongRange(ConservativeLongRange):
    """Exact Gaussian Coulomb (+ optional dipoles) as in ConservativeLongRange, but BJ dispersion smoothly
    truncated at disp_rc (smooth_switch width 1.5 A) in BOTH the isolated (training) and periodic (SPME inference)
    paths, so the trained Hamiltonian equals the deployed one (r-162 'BJ7' scenario)."""

    def __init__(self, *args, disp_rc=7.0, **kwargs):
        super().__init__(*args, **kwargs)
        self.disp_rc = float(disp_rc)
        self.periodic_disp_cutoff = self.disp_rc

    def _isolated_all_pairs(self, pos, q, b6, mu, batch_idx, n_graphs):
        out = super()._isolated_all_pairs(pos, q, None, mu, batch_idx, n_graphs)
        if b6 is None:
            return out
        n = len(pos)
        idx = torch.arange(n, device=pos.device)
        s6 = self.disp_s6
        for start in range(0, n, 1024):
            rows = idx[start:start + 1024]
            d = pos[rows, None, :] - pos[None, :, :]
            r2 = d.square().sum(-1)
            mask = (batch_idx[rows, None] == batch_idx[None, :]) & (rows[:, None] != idx[None, :]) & (r2 < self.disp_rc ** 2)
            r2s = torch.where(mask, r2.clamp_min(1e-8), torch.full_like(r2, self.disp_rc ** 2))
            sw = smooth_switch(r2s.sqrt(), self.disp_rc, 1.5)
            e = -s6 * (b6[rows, None] * b6[None, :]) * sw / (r2s ** 3 + self.disp_r0_pow6)
            out = out.index_add(0, batch_idx[rows], (0.5 * (e * mask.to(e.dtype)).sum(1)).double())
        return out


class FastPotential(CustomPotential):
    architecture = 'gen2_r161'
    pair_potential_mode = 'symmetric_indefinite'

    def __init__(self, *, hidden=96, tensor_hidden=48, edge_hidden=8, mlp_hidden=192,
                 chem_dim=48, n_rbf=24, layer_cutoffs=(3.0, 3.2, 3.5), block_switch=None,
                 block_kinds=None, block_edge_hidden=None, switch_width=1.0,
                 typical_degree=20.0, num_experts=1, element_experts=False,
                 efm_blocks=(), efm_channels=16, angular_blocks=(), angular_channels=16,
                 thin_channels=8, readout_blocks=None, pair_cutoff=None, pair_switch=None,
                 use_long_range=False, use_dipoles=False, charge_bound=4.5, dipole_bound=1.5,
                 sigma_spme=1.15, max_z=118, cutoff=None, lr_mode='full', lr_rc=8.0, lr_alpha=0.2,
                 sender_layers=2, identity_edge_io=False, expert_rank=None, gram_blocks=(),
                 state_energy=False, radial_hidden=None, radial_depth=1, radial_species=0,
                 radial_species_symmetric=False, switch="c2"):
        layer_cutoffs = tuple(float(r) for r in layer_cutoffs)
        nb = len(layer_cutoffs)
        cutoff = float(cutoff) if cutoff is not None else max(layer_cutoffs)
        super().__init__(cutoff=cutoff, max_z=max_z, include_element_offset=True)
        kinds = tuple(block_kinds or ['rich'] * nb)
        switches = tuple(float(x) for x in (block_switch or [switch_width] * nb))
        widths = tuple(int(x) for x in (block_edge_hidden or [thin_channels if k == 'thin0' else edge_hidden for k in (block_kinds or ['rich'] * nb)]))
        if not (len(kinds) == len(switches) == len(widths) == nb):
            raise ValueError('per-block lists must match layer_cutoffs')
        if kinds[0] not in ('rich', 'lite') or any(k not in ('rich', 'thin0', 'lite', 'scalar_terminal') for k in kinds):
            raise ValueError("block kinds: first 'rich'|'lite', then 'rich'|'scalar_terminal'|'thin0'")
        if 'lite' in kinds[1:]:
            raise ValueError("'lite' is only allowed as the first block")
        if 'scalar_terminal' in kinds:
            st = kinds.index('scalar_terminal')
            if any(k in ('rich', 'scalar_terminal', 'lite') for k in kinds[st + 1:]):
                raise ValueError("'scalar_terminal' must be the last equivariant block")
            # dipoles allowed: ScalarTerminalBlock passes the previous block's vector state through unchanged, so
            # the LR dipole head reads block (n-1)'s vectors (additive option, 2026-11-20 22:00).
            if readout_blocks is not None and any(int(r) < st for r in readout_blocks):
                raise ValueError("'scalar_terminal' requires readouts only at/after it")
        if any(not 0.95 < r <= cutoff for r in layer_cutoffs):
            raise ValueError('layer cutoffs must lie in (0.95, cutoff]')
        self.hidden, self.tensor_hidden, self.chem_dim, self.n_rbf = hidden, tensor_hidden, chem_dim, n_rbf
        self.interactions, self.max_z = nb, max_z
        self.switch = switch
        self.cutoff_envelope = shell_switch(switch)
        self.layer_cutoffs, self.block_kinds, self.block_switch = layer_cutoffs, kinds, switches
        self.switch_width = min(switches)
        self.register_buffer('padding_displacement', torch.tensor([1., 0., 0.]), persistent=False)
        self.chem_embedding = PeriodicTableEmbedding(max_z, chem_dim)
        self.init_scalar = _linear(chem_dim, hidden)
        self.state_proj = nn.Linear(2, hidden, bias=False)
        nn.init.zeros_(self.state_proj.weight)
        self.rbf = ClampedRadialBasis(n_rbf, cutoff)
        scale = 1 / math.sqrt(nb)
        self.element_experts = bool(element_experts)
        with torch.no_grad():
            prior = self.chem_embedding(torch.arange(max_z + 1)) if element_experts else None
        blocks = []
        first_rich = True
        def mlp_factory(in_dim, out_dim):
            if element_experts:
                return RankedElementSwiGLU(in_dim, mlp_hidden, out_dim, chem_dim + 2, prior, scale,
                                           expert_rank if expert_rank is not None else max(1, mlp_hidden // 8))
            from hyff.models.next_mol import ChemSwiGLUMLP
            return ChemSwiGLUMLP(in_dim, mlp_hidden, out_dim, chem_dim + 2, gate_init=scale)
        for i, (r, kind, sw, c) in enumerate(zip(layer_cutoffs, kinds, switches, widths)):
            if kind in ('lite', 'scalar_terminal'):
                common = dict(cutoff=r, switch_width=sw, input_is_scalar=first_rich, terminal=kind == 'scalar_terminal',
                              num_experts=num_experts, typical_degree=typical_degree, use_efm=False,
                              efm_channels=efm_channels, use_angular=False, angular_channels=angular_channels,
                              residual_scale=scale, element_chemistry=prior)
                if kind == 'lite':
                    blk = LiteFirstBlock(hidden, tensor_hidden, c, mlp_hidden, chem_dim, n_rbf, **common)
                else:
                    blk = ScalarTerminalBlock(hidden, tensor_hidden, c, mlp_hidden, chem_dim, n_rbf,
                                              mlp_factory=mlp_factory, **common)
                blk.switch_width = min(sw, r)
                if identity_edge_io:
                    if tensor_hidden != c:
                        raise ValueError('identity_edge_io requires tensor_hidden == edge_hidden')
                    for name in ('edge_vector_in', 'edge_tensor_in', 'edge_vector_out', 'edge_tensor_out'):
                        if hasattr(blk, name):
                            setattr(blk, name, nn.Identity())
                if sender_layers == 1 and kind == 'lite':
                    blk.sender_proj = _linear(hidden, blk.sender_proj[-1].weight.shape[0])
                first_rich = False
            elif kind == 'rich':
                terminal = all(k != 'rich' for k in kinds[i + 1:])
                blk = SmoothNextBlock(
                    hidden, tensor_hidden, c, mlp_hidden, chem_dim, n_rbf, cutoff=r,
                    switch_width=sw, input_is_scalar=first_rich, terminal=terminal,
                    num_experts=num_experts, typical_degree=typical_degree,
                    use_efm=i in efm_blocks, efm_channels=efm_channels,
                    use_angular=i in angular_blocks, angular_channels=angular_channels,
                    residual_scale=scale, element_chemistry=prior)
                blk.switch_width = min(sw, r)
                leanify(blk, sender_layers, identity_edge_io)
                extra = tensor_hidden * (tensor_hidden - 1) if i in tuple(gram_blocks) else 0
                if extra:
                    blk.gram = True
                if expert_rank is not None or extra:
                    in_dim = hidden + 5 * tensor_hidden + 2 + extra
                    out_dim = hidden + 4 * tensor_hidden
                    if element_experts:
                        blk.update_mlp = RankedElementSwiGLU(in_dim, mlp_hidden, out_dim, chem_dim + 2, prior, scale,
                                                             expert_rank if expert_rank is not None else max(1, mlp_hidden // 8))
                    elif num_experts == 1:
                        from hyff.models.next_mol import ChemSwiGLUMLP
                        blk.update_mlp = ChemSwiGLUMLP(in_dim, mlp_hidden, out_dim, chem_dim + 2, gate_init=scale)
                    else:
                        raise ValueError('gram/expert_rank not supported with dense MoE')
                first_rich = False
            else:
                blk = ThinScalarShell(hidden, n_rbf, thin_channels if c is None else c, cutoff=r,
                                      switch_width=sw, typical_degree=typical_degree,
                                      residual_scale=scale)
            blocks.append(blk)
        self.blocks = nn.ModuleList(blocks)
        # Free-at-inference radial capacity (engine tabulates the whole radial chain per block / species pair):
        # wider/deeper radial MLP and optional (Z_src, Z_dst)-conditioned radial filters.
        self.radial_species = int(radial_species)
        self.radial_species_symmetric = bool(radial_species_symmetric)
        if self.radial_species:
            # symmetric: f(Z_i,Z_j)=f(Z_j,Z_i) -> one table per UNORDERED pair, i<-j and j<-i reuse it (engine-friendly)
            self.radial_src = _linear(chem_dim, self.radial_species, bias=False)
            if not self.radial_species_symmetric:
                self.radial_dst = _linear(chem_dim, self.radial_species, bias=False)
        if radial_hidden is not None or radial_depth != 1 or self.radial_species:
            r_in = n_rbf + self.radial_species
            for blk in self.blocks:
                out_dim = blk.radial_fc2.out_features
                width = int(radial_hidden) if radial_hidden is not None else blk.radial_fc1.out_features
                if radial_depth == 1:
                    blk.radial_fc1 = _linear(r_in, width)
                elif radial_depth == 2:
                    blk.radial_fc1 = nn.Sequential(_linear(r_in, width), nn.SiLU(), _linear(width, width))
                else:
                    raise ValueError('radial_depth must be 1 or 2')
                blk.radial_fc2 = _linear(width, out_dim)
        self.readout_blocks = tuple(range(nb)) if readout_blocks is None else tuple(readout_blocks)
        self.readout_norms = nn.ModuleDict({str(i): nn.LayerNorm(hidden) for i in self.readout_blocks})
        self.readouts = nn.ModuleDict({
            str(i): nn.Sequential(_linear(hidden + chem_dim + 2, hidden), nn.SiLU(), _linear(hidden, 1))
            for i in self.readout_blocks})
        for readout in self.readouts.values():
            nn.init.normal_(readout[-1].weight, std=.001)
        self.state_energy = bool(state_energy)
        if self.state_energy:
            # E_state = a[clamp(Q,-8,8)] + b[clamp(M,1,9)], a[Q=0] = b[M=1] = 0 enforced by masking.
            self.state_charge_table = nn.Parameter(torch.zeros(17))
            self.state_mult_table = nn.Parameter(torch.zeros(9))
        self.pair_cutoff = float(pair_cutoff) if pair_cutoff is not None else cutoff
        self.pair_switch = float(pair_switch) if pair_switch is not None else min(switch_width, self.pair_cutoff)
        self.pair_proj = _linear(chem_dim, 2 * n_rbf, bias=False)
        with torch.no_grad():
            self.pair_proj.weight.mul_(.05)
        self.zbl = AnalyticalZBL(max_z=max_z, outer_cov_scale=.65, max_cutoff=cutoff)
        lr_kwargs = dict(local_cutoff=cutoff, switch_width=self.switch_width, use_dipoles=use_dipoles,
                         dipole_bound=dipole_bound, charge_bound=charge_bound, sigma_spme=sigma_spme, max_z=max_z)
        if not use_long_range:
            self.physical_lr = None
        elif lr_mode == 'full':
            self.physical_lr = ConservativeLongRange(hidden, chem_dim, tensor_hidden, **lr_kwargs)
        elif lr_mode == 'full_bj7':
            self.physical_lr = TruncDispLongRange(hidden, chem_dim, tensor_hidden, disp_rc=7.0, **lr_kwargs)
        elif lr_mode in ('dsf', 'self'):
            self.physical_lr = DSFLongRange(hidden, chem_dim, tensor_hidden, rc=lr_rc, alpha=lr_alpha,
                                            mode=lr_mode, **lr_kwargs)
        else:
            raise ValueError("lr_mode must be 'full', 'full_bj7', 'dsf' or 'self'")
        install_fp64_layernorm(self)

    def initial_state(self, charge, spin, counts):
        return self.state_proj(torch.stack((charge / counts, spin / counts), -1))

    @staticmethod
    def _subset(mask, *tensors):
        idx = torch.nonzero(mask, as_tuple=False).squeeze(-1)
        return idx, [t.index_select(0, idx) for t in tensors]

    def forward(self, batch):
        pos, z = batch['positions'], batch['atomic_numbers']
        src, dst = batch['edge_index']
        graph_ids, n_graphs = batch['batch'], batch['ptr'].numel() - 1
        shifts = batch.get('shifts')
        valid = batch.get('edge_valid', src != dst)
        if 'edge_valid' not in batch and shifts is not None:
            valid = valid | shifts.ne(0).any(-1)
        src = torch.where(valid, src, dst)
        disp = pos[src] - pos[dst]
        if shifts is not None:
            disp = disp + shifts
        disp = torch.where(valid[:, None], disp, self.padding_displacement.to(pos))
        distance = torch.linalg.vector_norm(disp, dim=-1).clamp_min(1e-9)
        direction = disp / distance[:, None]
        radial = self.rbf(distance)
        quadrupole = _quadrupole(direction)
        block_radial = radial
        outer_env = self.cutoff_envelope(distance, self.cutoff, self.switch_width) * valid
        counts = (batch['ptr'][1:] - batch['ptr'][:-1]).to(pos.dtype).clamp_min(1)
        charge = batch.get('total_charge', pos.new_zeros(n_graphs)).to(pos.dtype).reshape(n_graphs)
        spin = batch.get('multiplicity', pos.new_ones(n_graphs)).to(pos.dtype).reshape(n_graphs) - 1
        totals = torch.stack((charge, spin), -1)
        graph_state = torch.stack((charge, spin, torch.log1p(counts)), -1)[graph_ids]
        chem = self.chem_embedding(z)
        if self.radial_species:
            ps = self.radial_src(chem)
            pd = ps if self.radial_species_symmetric else self.radial_dst(chem)
            block_radial = torch.cat((radial, ps[src] + pd[dst]), -1)
        routing = (element_groups(z),) if self.element_experts else ()
        scalar = self.init_scalar(chem) + self.initial_state(charge, spin, counts)[graph_ids]
        vector = scalar.new_zeros(len(z), 3, self.tensor_hidden)
        tensor = scalar.new_zeros(len(z), 5, self.tensor_hidden)
        alloc = scalar.new_zeros(len(z), 2)
        atom_energy = scalar.new_zeros(len(z))
        inv_sqrt = 1 / math.sqrt(len(self.readout_blocks))
        for i, block in enumerate(self.blocks):
            mask = valid & (distance < block.cutoff)
            if block.cutoff >= self.cutoff:
                e_src, e_dst, e_rad, e_dir, e_q, e_d = src, dst, block_radial, direction, quadrupole, distance
                e_valid = valid
            else:
                _, (e_src, e_dst, e_rad, e_dir, e_q, e_d) = self._subset(
                    mask, src, dst, block_radial, direction, quadrupole, distance)
                e_valid = torch.ones_like(e_d, dtype=torch.bool)
            envelope = self.cutoff_envelope(e_d, block.cutoff, block.switch_width) * e_valid
            if isinstance(block, ThinScalarShell):
                scalar = block(scalar, e_rad, e_src, e_dst, envelope)
            else:
                scalar, vector, tensor, alloc = block(
                    scalar, vector, tensor, chem, e_rad, e_dir, e_q, e_src, e_dst, envelope,
                    graph_ids, totals, graph_state, n_graphs, *routing)
            key = str(i)
            if key in self.readouts:
                atom_energy = atom_energy + self.readouts[key](
                    torch.cat((self.readout_norms[key](scalar), chem, alloc), -1)).squeeze(-1) * inv_sqrt
        energy = pos.new_zeros(n_graphs, dtype=torch.float64).index_add(0, graph_ids, atom_energy.double())
        energy = self._add_chemical_pairs(energy, chem, radial, distance, src, dst, valid, graph_ids)
        if self.state_energy:
            qi = charge.round().long().clamp(-8, 8) + 8
            mi = (spin.round().long() + 1).clamp(1, 9) - 1
            ea = self.state_charge_table[qi] * (qi != 8)
            eb = self.state_mult_table[mi] * (mi != 0)
            energy = energy + (ea + eb).double()
        zbl = self.zbl(z[src], z[dst], distance, valid)
        energy = energy.index_add(0, graph_ids[dst], zbl.double())
        if self.physical_lr is not None:
            energy = energy + self.physical_lr(
                pos=pos, scalar=scalar, vector=vector, chem=chem, elec_alloc=alloc,
                z=z, src=src, dst=dst, dist=distance, outer_env=outer_env, batch_idx=graph_ids,
                total_charge=charge, n_graphs=n_graphs, cell=batch.get('cell'), pbc=batch.get('pbc'))
        return energy

    def _add_chemical_pairs(self, energy, chem, radial, distance, src, dst, valid, graph_ids):
        pair_u, pair_v = self.pair_proj(chem).chunk(2, -1)
        if self.pair_cutoff >= self.cutoff:
            p_src, p_dst, p_rad, p_d = src, dst, radial, distance
            p_env = self.cutoff_envelope(distance, self.cutoff, self.pair_switch) * valid
        else:
            _, (p_src, p_dst, p_rad, p_d) = self._subset(valid & (distance < self.pair_cutoff),
                                                         src, dst, radial, distance)
            p_env = self.cutoff_envelope(p_d, self.pair_cutoff, self.pair_switch)
        pair = .25 * ((pair_u[p_src] * pair_v[p_dst] + pair_v[p_src] * pair_u[p_dst]) * p_rad).sum(-1) * p_env
        energy = energy.index_add(0, graph_ids[p_dst], pair.double())
        return energy


def build_model(config: Mapping) -> FastPotential:
    values = dict(config)
    values.pop('atomic_numbers', None)
    for key in ('layer_cutoffs', 'block_switch', 'block_kinds', 'block_edge_hidden',
                'efm_blocks', 'angular_blocks', 'readout_blocks', 'gram_blocks'):
        if values.get(key) is not None:
            values[key] = list(values[key])
    return FastPotential(**values)
