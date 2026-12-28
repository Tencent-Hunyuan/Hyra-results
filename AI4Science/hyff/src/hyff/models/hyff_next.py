"""Unified conservative Hamiltonian: ZBL + chemical pairs + O(3) atoms + physical LR.

One local equation applies to molecules, polymers, surfaces and crystals. Optional
atom refinements and angular/EFM channels enrich that equation without changing
its energy/force contract. Native CSR inference consumes the same block attributes.
"""
from __future__ import annotations

import math
from typing import Mapping

import torch
from torch import nn
import torch.nn.functional as F

from hyff.models.base_model import install as install_fp64_layernorm
from hyff.models.custom import CustomPotential
from hyff.models.l2_potential import (
    L2AtomicRefinement, RadialBasis, _channel_tensor_square,
    _channel_tensor_vector, _channel_vector_tensor, _linear, _quadrupole,
    _tensor_dot_direction, _vector_tensor_product, smooth_switch,
)
from hyff.models.next_element import ElementSwiGLU, element_groups
from hyff.models.next_mol import (
    BatchedChemMoESwiGLU, ChemSwiGLUMLP, ElectronicStateAttention,
    StaticAngularBranch, StaticProjectorEFM, ZBLShortRangeRepulsion,
    _build_ptable_luts,
)
from hyff._device import is_nvidia_cuda
from hyff.models.next_mol_lr import (
    COULOMB_EV_A, SQRT_2PI, PhysicalLongRangeModule,
    _HAS_CUDA_TRITON, _PeriodicDispersionFn,
)


class ClampedRadialBasis(RadialBasis):
    """C3 septic bridge: constant below r_in, exactly the raw radius above r_out."""

    def __init__(self, count=32, cutoff=5.0, r_in=0.55, r_out=0.95):
        if count < 2 or not 0 < r_in < r_out < cutoff:
            raise ValueError('Require count >= 2 and 0 < r_in < r_out < cutoff')
        super().__init__(count, cutoff)
        self.r_in, self.r_out = float(r_in), float(r_out)

    def clamped_distance(self, r):
        width = self.r_out - self.r_in
        t = ((r - self.r_in) / width).clamp(0.0, 1.0)
        bridge = self.r_in + width * t.pow(4) * (20 + t * (-45 + t * (36 - 10 * t)))
        return torch.where(r >= self.r_out, r, bridge)

    def forward(self, distance):
        return super().forward(self.clamped_distance(distance))


class PeriodicTableEmbedding(nn.Module):
    """Factorized period, group, block and physical priors for every Z=1..118."""

    def __init__(self, max_z=118, chem_dim=64):
        super().__init__()
        period, group, block, priors = _build_ptable_luts(max_z)
        for name, value in zip(('period', 'group', 'block', 'priors'), (period, group, block, priors)):
            self.register_buffer(name + '_lut', value, persistent=False)
        self.element_residual = nn.Embedding(max_z + 1, chem_dim)
        self.period = nn.Embedding(8, chem_dim)
        self.group = nn.Embedding(21, chem_dim)
        self.block = nn.Embedding(5, chem_dim)
        self.prior_proj = _linear(4, chem_dim)
        for layer, scale in ((self.element_residual, .10), (self.period, .16),
                             (self.group, .16), (self.block, .12)):
            nn.init.normal_(layer.weight, std=scale)

    def forward(self, z):
        return (self.element_residual(z) + self.period(self.period_lut[z])
                + self.group(self.group_lut[z]) + self.block(self.block_lut[z])
                + self.prior_proj(self.priors_lut[z]))


class AnalyticalZBL(ZBLShortRangeRepulsion):
    """Parameter-free screened nuclear repulsion, without a flat inner core."""

    exact_geometry = True

    def forward(self, z_src, z_dst, distance, valid):
        cutoff = (self.outer_cov_scale * (self.rcov[z_src] + self.rcov[z_dst])).clamp_max(self.max_cutoff).to(distance)
        active = valid & (distance < cutoff)
        radius = torch.where(active, distance.clamp_min(1e-12), torch.ones_like(distance))
        zi, zj = self.z_float[z_src].to(distance), self.z_float[z_dst].to(distance)
        screening_length = .8854 * .529177210903 / (zi.clamp_min(1).pow(.23) + zj.clamp_min(1).pow(.23))
        x = radius[:, None] / screening_length[:, None]
        phi = (self.zbl_c.to(distance)[None] * torch.exp(-self.zbl_d.to(distance)[None] * x)).sum(-1)
        switch = smooth_switch(distance, cutoff, self.switch_fraction * cutoff) * active
        return .5 * COULOMB_EV_A * zi * zj * phi / radius * switch


class AtomicRefinement(L2AtomicRefinement):
    """Atom-only O(3) refinement with logarithmically growing norm invariants."""

    def forward(self, scalar, vector, tensor):
        v, t = self.vector_mix(vector), self.tensor_mix(tensor)
        vn = torch.sqrt(1 + v.double().square().sum(1)).to(v.dtype)
        tn = torch.sqrt(1 + t.double().square().sum(1)).to(t.dtype)
        vu, tu = v / vn[:, None], t / tn[:, None]
        tv, tt = _channel_tensor_vector(tu, vu), _channel_tensor_square(tu)
        invariants = (torch.asinh(vn - 1), torch.asinh(tn - 1),
                      (tt * tu).sum(1), (vu * tv).sum(1), tv.square().sum(1))
        delta = self.update(torch.cat((self.scalar_norm(scalar), *invariants), -1))
        ds, gv, gt = delta.split((self.scalar_hidden, self.tensor_hidden, self.tensor_hidden), -1)
        gains = torch.tanh(self.coupling)
        dv = v + gains[0][None, None] * vn[:, None] * tv
        dt = t + tn[:, None] * (gains[1][None, None] * tt
                                + gains[2][None, None] * _channel_vector_tensor(vu, vu))
        return scalar + ds, vector + gv[:, None] * dv, tensor + gt[:, None] * dt


class ConservativeLongRange(PhysicalLongRangeModule):
    """The shared QEq/SPME/BJ equations with dtype and cell derivatives preserved."""

    def predict_atomic_multipoles(self, scalar, vector, chem, elec_alloc, z,
                                  batch_idx, total_charge, n_graphs):
        dtype = self.lr_mlp[0].weight.dtype
        features = torch.cat((self.norm(scalar), chem, elec_alloc), -1).to(dtype)
        raw = self.lr_mlp(features)
        q0 = self.charge_bound * torch.tanh((raw[:, 0] - self.chi_prior_scale * self.chi_centered[z]) / self.charge_bound)
        softness = .05 + F.softplus(raw[:, 1])
        sums = scalar.new_zeros(n_graphs, 2, dtype=torch.float64).index_add(
            0, batch_idx, torch.stack((q0, softness), -1).double())
        shift = (total_charge.double().reshape(n_graphs) - sums[:, 0]) / sums[:, 1]
        dq = softness.double() * shift[batch_idx]
        q = (q0.double() + dq).to(dtype)
        e_self = .5 * self.qeq_eta0 * dq.to(dtype).square() / softness
        b6 = self.b6_prior[z] * (.4 + 1.6 * torch.sigmoid(raw[:, 2])) if self.use_dispersion else None
        mu = None
        if self.dipole_head is not None:
            value = self.dipole_head(vector.to(dtype)).squeeze(-1)
            norm = torch.sqrt(self.dipole_bound ** 2 + value.double().square().sum(-1, keepdim=True))
            mu = (self.dipole_bound * value.double() / norm).to(dtype)
        return q, e_self, b6, mu

    def _periodic_single_system(self, pos, cell, q, b6, mu):
        c = cell[0]
        solver = self._spme_for_cell(c)
        # Recompute geometric factors as tensors: a detached inverse cell or
        # Python float volume drops essential reciprocal/tail stress derivatives.
        inverse = torch.linalg.inv_ex(c.double())[0]
        volume = torch.linalg.det(c.double()).abs()
        m2 = (solver.grid @ inverse.T).square().sum(-1)
        green = torch.where(m2 > 0, solver.moduli * torch.exp(-2 * math.pi ** 2 * self.sigma_spme ** 2 * m2)
                            / (math.pi * volume * m2.clamp_min(1e-30)), 0).to(q.dtype)
        fractional = pos.double() @ inverse
        u = (fractional - torch.floor(fractional)) * solver.k_tensor
        base, t = torch.floor(u), (u - torch.floor(u)).to(q.dtype)
        indices = (base.long()[..., None] - solver.offsets) % solver.k_tensor[:, None]
        k1, k2, k3 = solver.mesh
        flat = ((indices[:, 0, :, None, None] * k2 + indices[:, 1, None, :, None]) * k3
                + indices[:, 2, None, None, :])
        w, dw = solver._bspline_and_deriv(t, solver.order)
        wx, wy, wz = w[:, 0], w[:, 1], w[:, 2]
        value = q[:, None, None, None] * wx[:, :, None, None] * wy[:, None, :, None] * wz[:, None, None, :]
        self_energy = -q.square().sum() / (self.sigma_spme * SQRT_2PI)
        if mu is not None:
            mesh_mu = mu @ (inverse * solver.k_tensor).to(mu.dtype)
            for axis in range(3):
                terms = [dw[:, j] if j == axis else w[:, j] for j in range(3)]
                value = value + mesh_mu[:, axis, None, None, None] * terms[0][:, :, None, None] * terms[1][:, None, :, None] * terms[2][:, None, None, :]
            self_energy = self_energy - mu.square().sum() / (3 * self.sigma_spme ** 3 * SQRT_2PI)
        mesh = q.new_zeros(k1 * k2 * k3).index_add(0, flat.reshape(-1), value.reshape(-1)).view(solver.mesh)
        spectrum = torch.fft.rfftn(mesh)
        energy = COULOMB_EV_A * (.5 * (green * (spectrum.real.square() + spectrum.imag.square())).double().sum() + self_energy.double())
        if b6 is None:
            return energy.reshape(1)
        rcut, s6 = self.periodic_disp_cutoff, self.disp_s6
        if _HAS_CUDA_TRITON and is_nvidia_cuda(pos.device) and pos.dtype == torch.float32 and not c.requires_grad and not self.disp_s6_raw.requires_grad:
            dispersion = _PeriodicDispersionFn.apply(pos, inverse.to(pos.dtype), c, b6, s6, self.disp_r0_pow6, rcut)
        else:
            dispersion = energy.new_zeros(())
            ids = torch.arange(len(pos), device=pos.device)
            for start in range(0, len(pos), self.dense_chunk_rows):
                rows = ids[start:start + self.dense_chunk_rows]
                df = fractional[rows, None] - fractional[None]
                d = (df - torch.round(df)) @ c.double()
                r2 = d.square().sum(-1).clamp_min(1e-8)
                mask = rows[:, None] != ids[None]
                weight = smooth_switch(r2.sqrt(), rcut, 1.5) * mask
                dispersion = dispersion - .5 * s6 * (b6[rows, None] * b6[None] * weight
                                                      / (r2.pow(3) + self.disp_r0_pow6)).sum()
        tail = -2 * math.pi * s6 * b6.double().sum().square() / (3 * volume * rcut ** 3)
        return (energy + dispersion + tail).reshape(1)

    def forward(self, *, pos, scalar, vector, chem, elec_alloc, z, src, dst, dist,
                outer_env, batch_idx, total_charge, n_graphs, cell=None, pbc=None):
        with torch.amp.autocast(device_type=pos.device.type, enabled=False):
            q, self_energy, b6, mu = self.predict_atomic_multipoles(
                scalar, vector, chem, elec_alloc, z, batch_idx, total_charge, n_graphs)
            short = self._short_range_element_coulomb_correction(q, z, src, dst, dist, outer_env)
            energy = pos.new_zeros(n_graphs, dtype=torch.float64).index_add(0, batch_idx, self_energy.double())
            energy = energy.index_add(0, batch_idx[dst], short.double())
            if cell is None or (pbc is not None and not bool(pbc.any())):
                return energy + self._isolated_all_pairs(pos, q, b6, mu, batch_idx, n_graphs)
            values = []
            for graph in range(n_graphs):
                select = batch_idx == graph
                args = (pos[select], q[select], b6[select] if b6 is not None else None,
                        mu[select] if mu is not None else None)
                if pbc is None or bool(pbc[graph].all()):
                    values.append(self._periodic_single_system(args[0], cell[graph:graph + 1], *args[1:])[0])
                elif bool(pbc[graph].any()):
                    raise ValueError('Physical SPME requires a 3D cell; represent a surface with vacuum or disable LR')
                else:
                    ids = torch.zeros(len(args[0]), device=pos.device, dtype=torch.long)
                    values.append(self._isolated_all_pairs(*args, ids, 1)[0])
            return energy + torch.stack(values)


class HyFFNextBlock(nn.Module):
    """Factorized seven-path l=0,1,2 transport and conditioned atom update."""

    def __init__(self, hidden, tensor_hidden, edge_hidden, mlp_hidden, chem_dim, n_rbf,
                 *, cutoff, switch_width, input_is_scalar, terminal, num_experts,
                 typical_degree, use_efm, efm_channels, use_angular, angular_channels,
                 residual_scale, element_chemistry=None):
        super().__init__()
        self.hidden, self.tensor_hidden, self.edge_hidden = hidden, tensor_hidden, edge_hidden
        self.cutoff, self.switch_width = cutoff, min(switch_width, cutoff)
        self.input_is_scalar, self.terminal = input_is_scalar, terminal
        self.typical_degree, self.use_coord_features = float(typical_degree), True
        self.paths, self.message_scale = (3 if input_is_scalar else 7), 0.25
        msg_dim, rad_dim = self.paths * edge_hidden, max(64, 2 * edge_hidden)
        self.scalar_norm, self.update_norm = nn.LayerNorm(hidden), nn.LayerNorm(hidden)
        self.sender_proj = nn.Sequential(_linear(hidden, hidden), nn.SiLU(), _linear(hidden, msg_dim))
        self.receiver_proj = nn.Linear(hidden, 3 * edge_hidden, bias=False)
        nn.init.zeros_(self.receiver_proj.weight)
        self.radial_fc1, self.radial_fc2 = _linear(n_rbf, rad_dim), _linear(rad_dim, msg_dim)
        self.edge_exit = None
        if not input_is_scalar:
            self.edge_vector_in = _linear(tensor_hidden, edge_hidden, bias=False)
            self.edge_tensor_in = _linear(tensor_hidden, edge_hidden, bias=False)
        self.edge_scalar_out = _linear(edge_hidden, hidden, bias=False)
        self.edge_vector_out = _linear(edge_hidden, tensor_hidden, bias=False)
        self.edge_tensor_out = _linear(edge_hidden, tensor_hidden, bias=False)
        self.deg_logit = nn.Parameter(torch.zeros(3 * edge_hidden))
        self.efm = (StaticProjectorEFM(hidden, tensor_hidden, n_rbf, efm_channels, input_is_scalar)
                    if use_efm else None)
        self.angular = StaticAngularBranch(hidden, n_rbf, angular_channels) if use_angular else None
        self.vector_uv = _linear(tensor_hidden, 2 * tensor_hidden, bias=False)
        self.tensor_uv = _linear(tensor_hidden, 2 * tensor_hidden, bias=False)
        self.vector_tensor_gain = nn.Parameter(torch.full((tensor_hidden,), math.atanh(.05)))
        self.vector_vector_gain = nn.Parameter(torch.zeros(tensor_hidden))
        dims = (hidden + 5 * tensor_hidden + 2, mlp_hidden, hidden + 4 * tensor_hidden, chem_dim + 2)
        if element_chemistry is not None:
            self.update_mlp = ElementSwiGLU(*dims, element_chemistry, residual_scale)
        elif num_experts > 1:
            self.update_mlp = BatchedChemMoESwiGLU(*dims, num_experts=num_experts, gate_init=residual_scale)
        else:
            self.update_mlp = ChemSwiGLUMLP(*dims, gate_init=residual_scale)
        self.invariant_out = _linear(2 * tensor_hidden, hidden, bias=False)
        self.elec_attn = ElectronicStateAttention(hidden, chem_dim)

    def _scale_aggregates(self, scalar, vector, tensor, degree):
        log_ratio = torch.log((1 + self.typical_degree) / (1 + degree))
        scale = torch.exp(log_ratio[:, None, None] * torch.sigmoid(self.deg_logit).view(1, 3, -1))
        return scalar * scale[:, 0], vector * scale[:, 1, None], tensor * scale[:, 2, None]

    def _node_step(self, scalar, vector, tensor, degree, chem, batch_idx,
                   totals_qm, graph_state, n_graphs, *routing):
        scalar, alloc = self.elec_attn(scalar, chem, batch_idx, totals_qm, graph_state, n_graphs)
        vu, vv = self.vector_uv(vector).chunk(2, -1)
        tu, tv = self.tensor_uv(tensor).chunk(2, -1)
        v_sq, t_sq = vv.double().square().sum(1), tv.double().square().sum(1)
        v_unit = (vv.double() * torch.rsqrt(1 + v_sq)[:, None]).to(vv.dtype)
        t_unit = (tv.double() * torch.rsqrt(1 + t_sq)[:, None]).to(tv.dtype)
        vt, tt = _channel_tensor_vector(t_unit, v_unit), _channel_tensor_square(t_unit)
        invariants = (torch.asinh(torch.sqrt(v_sq + 1e-8)).to(scalar.dtype), torch.asinh(torch.sqrt(t_sq + 1e-8)).to(scalar.dtype),
                      (tt * t_unit).sum(1), (v_unit * vt).sum(1), vt.square().sum(1))
        coord = torch.stack((torch.log1p(degree / self.typical_degree),
                             degree / (degree + self.typical_degree)), -1)
        update = self.update_mlp(torch.cat((self.update_norm(scalar), *invariants, coord), -1),
                                 torch.cat((chem, alloc), -1), *routing)
        us, uvd, uv, utd, ut = update.split((self.hidden,) + (self.tensor_hidden,) * 4, -1)
        # Logarithmic contractions and direction-normalized cross products avoid
        # the quadratic vector-amplitude growth of unconstrained polynomial updates.
        vd = torch.asinh((vu.double() * vv.double()).sum(1)).to(scalar.dtype)
        td = torch.asinh((tu.double() * tv.double()).sum(1)).to(scalar.dtype)
        scalar = scalar + us + self.invariant_out(torch.cat((uvd * vd, utd * td), -1))
        vc = _channel_tensor_vector(tu, v_unit)
        tc = _channel_vector_tensor(vu, v_unit)
        vector = vector + torch.tanh(uv)[:, None] * (vu + torch.tanh(self.vector_tensor_gain)[None, None] * vc)
        tensor = tensor + torch.tanh(ut)[:, None] * (tu + torch.tanh(self.vector_vector_gain)[None, None] * tc)
        return scalar, vector, tensor, alloc

    def forward(self, scalar, vector, tensor, chem, radial, direction, quadrupole,
                src, dst, envelope, batch_idx, totals_qm, graph_state, n_graphs, *routing):
        norm = self.scalar_norm(scalar)
        n, c = len(scalar), self.edge_hidden
        degree = scalar.new_zeros(n).index_add(0, dst, envelope)
        weight = self.message_scale * envelope
        messages = (self.sender_proj(norm)[src] * self.radial_fc2(F.silu(self.radial_fc1(radial)))
                    * weight[:, None])
        if self.input_is_scalar:
            ms, vr, tr = messages.chunk(3, -1)
            mv, mt = vr[:, None] * direction[:, :, None], tr[:, None] * quadrupole[:, :, None]
        else:
            v, t = self.edge_vector_in(vector)[src], self.edge_tensor_in(tensor)[src]
            ms, vr, vg, tg, tr, tt, vt = messages.chunk(7, -1)
            tv, ts = _tensor_dot_direction(t, direction)
            vten, vs = _vector_tensor_product(v, direction)
            ms = ms + vt * vs + tg * ts
            mv = vg[:, None] * v + vr[:, None] * direction[:, :, None] + tg[:, None] * tv
            mt = tt[:, None] * t + tr[:, None] * quadrupole[:, :, None] + vt[:, None] * vten
        a = scalar.new_zeros(n, c).index_add(0, dst, ms)
        b = vector.new_zeros(n, 3, c).index_add(0, dst, mv)
        c_out = tensor.new_zeros(n, 5, c).index_add(0, dst, mt)
        a, b, c_out = self._scale_aggregates(a, b, c_out, degree)
        gs, gv, gt = (1 + self.receiver_proj(norm)).chunk(3, -1)
        ds, dv, dt = self.edge_scalar_out(a * gs), self.edge_vector_out(b * gv[:, None]), self.edge_tensor_out(c_out * gt[:, None])
        if self.efm is not None:
            efm_weight = weight * torch.sqrt((1 + self.typical_degree) / (1 + degree))[dst]
            es, ev, et = self.efm(norm, vector, tensor, radial, direction, quadrupole, src, dst, efm_weight)
            ds, dv, dt = ds + es, dv + ev, dt + et
        if self.angular is not None:
            ds = ds + self.angular(norm, radial, direction, src, dst, weight)
        return self._node_step(scalar + ds, vector + dv, tensor + dt, degree,
                               chem, batch_idx, totals_qm, graph_state, n_graphs, *routing)


class HyFFNextPotential(CustomPotential):
    """E = E_ZBL + E_pair + E_equivariant(Q,M) + E_electrostatic/dispersion.

    With element_experts, each atom activates its atomic-number SwiGLU in every block.
    Otherwise num_experts selects the original shared or dense chemical MoE update.
    """

    architecture = 'hyff_next'
    pair_potential_mode = 'symmetric_indefinite'

    def __init__(self, *, hidden=160, tensor_hidden=80, edge_hidden=16, mlp_hidden=320,
                 chem_dim=64, n_rbf=32, interactions=4, cutoff=5.0, layer_cutoffs=None,
                 switch_width=1.0, typical_degree=20.0, num_experts=1,
                 atomic_refinements=1, efm_blocks=(), efm_channels=32,
                 angular_blocks=(), angular_channels=16, use_long_range=True,
                 use_dipoles=False, charge_bound=4.5, dipole_bound=1.5, sigma_spme=1.15,
                 max_z=118, element_experts: bool = False):
        if not 1 <= max_z <= 118 or interactions < 1 or num_experts < 1 or atomic_refinements < 0:
            raise ValueError('Invalid element range, interaction, expert or refinement count')
        if min(hidden, tensor_hidden, edge_hidden, mlp_hidden, chem_dim, typical_degree, switch_width) <= 0:
            raise ValueError('Widths, typical degree and switch width must be positive')
        super().__init__(cutoff=cutoff, max_z=max_z, include_element_offset=True)
        self.hidden, self.tensor_hidden, self.edge_hidden = hidden, tensor_hidden, edge_hidden
        self.mlp_hidden, self.chem_dim, self.n_rbf = mlp_hidden, chem_dim, n_rbf
        self.interactions, self.max_z = interactions, max_z
        self.switch_width = min(float(switch_width), cutoff)
        self.layer_cutoffs = tuple(float(x) for x in (layer_cutoffs or [cutoff] * interactions))
        if len(self.layer_cutoffs) != interactions or any(not .95 < x <= cutoff for x in self.layer_cutoffs):
            raise ValueError('Each layer cutoff must lie in (0.95, cutoff], one per interaction')
        if any(i < 0 or i >= interactions for i in (*efm_blocks, *angular_blocks)):
            raise ValueError('Optional block index outside interaction range')
        self.register_buffer('padding_displacement', torch.tensor([1., 0., 0.]), persistent=False)
        self.chem_embedding = PeriodicTableEmbedding(max_z, chem_dim)
        self.init_scalar = _linear(chem_dim, hidden)
        self.state_proj = nn.Linear(2, hidden, bias=False)
        nn.init.zeros_(self.state_proj.weight)
        self.rbf = ClampedRadialBasis(n_rbf, cutoff)
        scale = 1 / math.sqrt(interactions)
        self.element_experts = element_experts
        with torch.no_grad():
            prior = self.chem_embedding(torch.arange(max_z + 1)) if element_experts else None
        self.blocks = nn.ModuleList([
            HyFFNextBlock(hidden, tensor_hidden, edge_hidden, mlp_hidden, chem_dim, n_rbf,
                          cutoff=r, switch_width=self.switch_width, input_is_scalar=i == 0,
                          terminal=i == interactions - 1, num_experts=num_experts,
                          typical_degree=typical_degree, use_efm=i in efm_blocks,
                          efm_channels=efm_channels, use_angular=i in angular_blocks,
                          angular_channels=angular_channels, residual_scale=scale, element_chemistry=prior)
            for i, r in enumerate(self.layer_cutoffs)
        ])
        self.refinements = nn.ModuleList([
            nn.ModuleList([AtomicRefinement(hidden, tensor_hidden) for _ in range(atomic_refinements)])
            for _ in self.blocks
        ])
        self.readout_norms = nn.ModuleList([nn.LayerNorm(hidden) for _ in self.blocks])
        self.readouts = nn.ModuleList([
            nn.Sequential(_linear(hidden + chem_dim + 2, hidden), nn.SiLU(), _linear(hidden, 1))
            for _ in self.blocks
        ])
        for readout in self.readouts:
            nn.init.normal_(readout[-1].weight, std=.001)
        self.pair_proj = _linear(chem_dim, 2 * n_rbf, bias=False)
        with torch.no_grad():
            self.pair_proj.weight.mul_(.05)
        self.zbl = AnalyticalZBL(max_z=max_z, outer_cov_scale=.65, max_cutoff=cutoff)
        self.physical_lr = (ConservativeLongRange(
            hidden, chem_dim, tensor_hidden, local_cutoff=cutoff, switch_width=self.switch_width,
            use_dipoles=use_dipoles, dipole_bound=dipole_bound, charge_bound=charge_bound,
            sigma_spme=sigma_spme, max_z=max_z) if use_long_range else None)
        install_fp64_layernorm(self)

    def initial_state(self, charge, spin, counts):
        # Neutral singlet crystals receive exactly zero electronic-state input.
        return self.state_proj(torch.stack((charge / counts, spin / counts), -1))

    def forward(self, batch):
        pos, z = batch['positions'], batch['atomic_numbers']
        src, dst = batch['edge_index']
        graph_ids, n_graphs = batch['batch'], batch['ptr'].numel() - 1
        shifts = batch.get('shifts')
        valid = batch.get('edge_valid', src != dst)
        if 'edge_valid' not in batch and shifts is not None:
            valid = valid | shifts.ne(0).any(-1)
        # Padded indices may be -1 or point at an unrelated graph. Self-routing
        # gives their zero gradients a local scatter target, never atom zero.
        src = torch.where(valid, src, dst)
        disp = pos[src] - pos[dst]
        if shifts is not None:
            disp = disp + shifts
        disp = torch.where(valid[:, None], disp, self.padding_displacement.to(pos))
        distance = torch.linalg.vector_norm(disp, dim=-1).clamp_min(1e-9)
        direction, radial = disp / distance[:, None], self.rbf(distance)
        quadrupole = _quadrupole(direction)
        outer_env = smooth_switch(distance, self.cutoff, self.switch_width) * valid
        counts = (batch['ptr'][1:] - batch['ptr'][:-1]).to(pos.dtype).clamp_min(1)
        charge = batch.get('total_charge', pos.new_zeros(n_graphs)).to(pos.dtype).reshape(n_graphs)
        spin = batch.get('multiplicity', pos.new_ones(n_graphs)).to(pos.dtype).reshape(n_graphs) - 1
        totals = torch.stack((charge, spin), -1)
        graph_state = torch.stack((charge, spin, torch.log1p(counts)), -1)[graph_ids]
        chem = self.chem_embedding(z)
        routing = (element_groups(z),) if self.element_experts else ()
        scalar = self.init_scalar(chem) + self.initial_state(charge, spin, counts)[graph_ids]
        vector, tensor = scalar.new_zeros(len(z), 3, self.tensor_hidden), scalar.new_zeros(len(z), 5, self.tensor_hidden)
        atom_energy = scalar.new_zeros(len(z))
        for i, (block, norm, readout) in enumerate(zip(self.blocks, self.readout_norms, self.readouts)):
            envelope = smooth_switch(distance, block.cutoff, block.switch_width) * valid
            scalar, vector, tensor, alloc = block(scalar, vector, tensor, chem, radial, direction,
                                                  quadrupole, src, dst, envelope, graph_ids, totals,
                                                  graph_state, n_graphs, *routing)
            for refinement in self.refinements[i]:
                scalar, vector, tensor = refinement(scalar, vector, tensor)
            atom_energy = atom_energy + readout(torch.cat((norm(scalar), chem, alloc), -1)).squeeze(-1) / math.sqrt(self.interactions)
        pair_u, pair_v = self.pair_proj(chem).chunk(2, -1)
        pair = .25 * ((pair_u[src] * pair_v[dst] + pair_v[src] * pair_u[dst]) * radial).sum(-1) * outer_env
        pair = pair + self.zbl(z[src], z[dst], distance, valid)
        energy = pos.new_zeros(n_graphs, dtype=torch.float64).index_add(0, graph_ids, atom_energy.double())
        energy = energy.index_add(0, graph_ids[dst], pair.double())
        if self.physical_lr is not None:
            energy = energy + self.physical_lr(
                pos=pos, scalar=scalar, vector=vector, chem=chem, elec_alloc=alloc,
                z=z, src=src, dst=dst, dist=distance, outer_env=outer_env, batch_idx=graph_ids,
                total_charge=charge, n_graphs=n_graphs, cell=batch.get('cell'), pbc=batch.get('pbc'))
        return energy


def build_model(config: Mapping) -> HyFFNextPotential:
    """Canonical factory entry point ``hyff-next``; ordinary checkpoints reload it."""
    values = dict(config)
    values.pop('atomic_numbers', None)
    return HyFFNextPotential(**values)
