"""The fixed-system SO(3) equation traced by the H20 engine."""
import math

import torch
from torch import nn

from hyff.models import edge_kernels, so3
from hyff.models.periodic_ewald import build_reciprocal_topology
from . import kernels
from .ewald import fast_ewald_single_infer
from .first_block import FirstInteraction
from .mesh import PeriodicMultipoleMesh
from .mol_lr import _IsolatedAllPairs
from .wigner import TangentWigner, tangent_tables


class FixedInteraction(nn.Module):
    """One SO(2) propagation and node update with the frozen linear maps prepacked."""
    def __init__(self, block, table, first_inputs=None, *, fast: bool = False):
        super().__init__()
        if (block.layout.mmax != 2 or block.dst_proj is None or block.so2_layers != 1 or
                block.attention is not None or not block.edge_radial_cond or block.ffn is None or
                block.ffn.order != 2 or block.ffn.act != 'poly' or block.so2[0].chiral):
            raise ValueError('Checkpoint does not implement the released flagship interaction')
        self.block = block
        self.fast = bool(fast)
        self.dims = (table['nsh'], table['n_kept'], table['nnz'])
        self.edges = kernels.prepare_edge_infer_kernels(block.lmax, block.layout.mmax)
        self.first = None
        if first_inputs is not None:
            scalar, radial_basis, switch, z = first_inputs
            self.first = FirstInteraction(block, scalar, tuple(row[2] for row in table['per_l']), radial_basis, switch, z)
        deg = block.deg
        weights = {
            'source_receiver': torch.cat((block.src_proj.weight, block.dst_proj.weight), -1),
            'invariant_outputs': torch.cat((block.inv_u.weight, block.inv_v.weight, block.agg_out.weight), -1),
            'ffn_maps': block.ffn.maps.weight,
            'ffn_out': block.ffn.out.weight,
        }
        for name, weight in weights.items():
            setattr(self, name, kernels.FrozenProjection(weight.index_select(0, deg), fast=self.fast))
        self.node_mlp = kernels.FrozenSwiGLU(block.mlp, fast=self.fast)
        if self.first is None:
            so2 = block.so2[0]
            self.so2_maps = nn.ModuleList(kernels.FrozenProjection(w, fast=self.fast) for w in (so2.w0, *so2.wm))
            self.radial_maps = nn.ModuleList(kernels.FrozenProjection(layer.weight.T, layer.bias, fast=self.fast)
                                             for layer in (block.radial[0], block.radial[2], block.radial_out))
        tg = block.ffn.to_grid.float().contiguous()
        fg = block.ffn.from_grid.float().contiguous()
        ei, oi, eto, oto, efrom, ofrom = kernels.pack_grid(tg, fg)
        teh, tel = kernels.split_fp16_limbs(eto)
        toh, tol = kernels.split_fp16_limbs(oto)
        feh, fel = kernels.split_fp16_limbs(efrom)
        foh, fol = kernels.split_fp16_limbs(ofrom)
        for name, value in (
            ('even_index', ei), ('odd_index', oi),
            ('teh', teh), ('tel', tel), ('toh', toh), ('tol', tol),
            ('feh', feh), ('fel', fel), ('foh', foh), ('fol', fol),
        ):
            self.register_buffer(name, value, persistent=False)

    def forward(self, s, x, src, dst, basis, compact, env, degree, state, chemistry, z, counts, offsets, distance, active):
        b, ce, n = self.block, self.block.edge_channels, len(s)
        sn = b.s_norm(s)
        if self.first is not None:
            aggregate = self.first(basis, compact, src, dst, env, counts, offsets, distance, active)
        else:
            norm = kernels.eq_rmsnorm_infer(x, b.x_norm.gain, b.lmax, b.x_norm.eps, out_kn=True)
            sender, receiver = self.source_receiver(norm).split(ce, dim=-1)
            sender = kernels._AddRow0KNInfer.apply(sender.contiguous(), b.src_scalar(sn))
            xe = kernels._GatherRotate2Infer.apply(
                compact, sender.transpose(0, 1).contiguous(), src,
                receiver.transpose(0, 1).contiguous(), dst, b.lmax, b.layout.mmax, *self.dims, self.edges)
            radial = kernels.fused_add_gather2_silu_infer(
                self.radial_maps[0](basis), b.rad_dst(sn), b.rad_src(sn), dst, src)
            radial = self.radial_maps[2](b.radial[3](self.radial_maps[1](radial)))
            radial = radial.reshape(len(src), 1 + b.layout.n_radial_groups, ce)
            aggregate = kernels.fused_so2_radial_env_rotate_scatter_infer(
                compact, xe, radial, b.dst_scalar(sn), dst, env, b.inv_avg, b.so2[0], n, *self.dims, self.edges, self.so2_maps)

        coord = torch.stack((torch.log1p(degree / b.typical_degree), degree / (degree + b.typical_degree)), -1)
        if b.robust:
            aggregate = aggregate * ((1 + b.typical_degree) / (1 + degree))[:, None, None] / b.inv_avg / (1 + b.typical_degree)
        agg = aggregate.transpose(0, 1).contiguous()
        u, v, output = self.invariant_outputs(agg).split((ce, ce, b.channels), dim=-1)
        q = kernels.per_order_dot_kn_infer(u, v, b.lmax).flatten(1)
        a0 = agg[0]
        if b.robust:
            q, a0 = torch.asinh(q), torch.asinh(a0)
        features = (sn, a0, q, coord, state) + ((chemistry,) if b.chem_dim else ())
        delta, gate = self.node_mlp(torch.cat(features, -1), z).split((b.hidden, (b.lmax + 1) * b.channels), -1)
        s = s + delta
        x = kernels.fused_gated_residual_kn_infer(x, output, gate.view(n, b.lmax + 1, b.channels), b.lmax)
        ffn = b.ffn
        norm = kernels.eq_rmsnorm_infer(x, ffn.norm.gain, b.lmax, ffn.norm.eps, out_kn=True)
        maps = self.ffn_maps(norm)
        alpha = 0. if ffn.bound is None else 1. / ffn.bound**2
        grid = kernels.AntipodalGridOpt.apply(
            maps, ffn.scalar_in(b.s_norm(s)), self.even_index, self.odd_index,
            self.teh, self.tel, self.toh, self.tol,
            self.feh, self.fel, self.foh, self.fol, alpha, self.fast,
        )
        return s + ffn.to_scalar(grid[0]), x + self.ffn_out(grid).transpose(0, 1)


class FixedFlagship(nn.Module):
    def __init__(self, model, batch, energy_reference=None, *, fast: bool = False):
        super().__init__()
        self.model = model
        self.fast = bool(fast)
        z = batch['atomic_numbers']
        cell = batch.get('cell')
        q = batch['total_charge'].float()
        spin = batch['multiplicity'].to(q) - 1
        n = len(z)
        state = torch.stack((q / n, spin / n, 0.25 * q, 0.25 * spin), -1).expand(n, -1)
        chemistry = model.chem(z)
        scalar = model.init_scalar(chemistry) + model.state_proj(state)
        eref = energy_reference if energy_reference is not None else getattr(model, 'energy_reference', None)
        if eref is not None:
            e0 = torch.as_tensor(eref, device=z.device, dtype=torch.float64)[z]
        else:
            e0 = torch.zeros(n, device=z.device, dtype=torch.float64)
        for name, value in (('z', z), ('charge', q), ('ids', batch['batch']), ('state', state),
                            ('chemistry', chemistry), ('initial', scalar), ('cartesian', z.new_tensor([3, 1, 2])),
                            ('absolute_offset', (e0 + model.element_offset(z).squeeze(-1).double()).sum())):
            self.register_buffer(name, value.detach(), persistent=False)
        self.pair_u, self.pair_v = model.pair_proj(chemistry).detach().chunk(2, -1)
        self.harmonic_index, self.harmonic_coefficients, self.harmonic_normalization = tangent_tables(model.lmax, z.device)
        table = edge_kernels.tables(model.lmax, model.layout.mmax)
        first_inputs = (scalar, model.rbf, model.shell_switch, z)
        self.interactions = nn.ModuleList(
            FixedInteraction(b, table, first_inputs if i == 0 else None, fast=self.fast)
            for i, b in enumerate(model.blocks)
        )
        self.mesh = None
        self.modes = None
        self.tiles = None
        term = model.physical_lr
        if term is None:
            pass
        elif cell is None:
            start = torch.arange(0, n, 32, device=z.device, dtype=torch.int32)
            self.tiles = (torch.zeros_like(start), start, (start + 32).clamp_max(n),
                          torch.zeros_like(start), torch.full_like(start, n))
        elif model.long_range_mode == 'spme_qeq_dipole_bj':
            self.mesh = PeriodicMultipoleMesh(term, cell[0])
        elif model.long_range_mode == 'periodic_ewald' and not term.use_dispersion:
            k_cut = model.ewald_k_cut or 6.325 / term.sigma_spme
            vol = float(torch.linalg.det(cell[0].detach().double()).abs())
            est_modes = vol * (k_cut ** 3 / (12.0 * math.pi ** 2))
            if est_modes <= 200_000:
                topo = build_reciprocal_topology(cell, k_cut)
                self.basis = topo.basis.float().contiguous()
                self.modes = topo.modes.double().contiguous()
            else:
                self.mesh = PeriodicMultipoleMesh(term, cell[0])
        else:
            raise ValueError(f'Unsupported fixed long-range physics {model.long_range_mode!r}')

    def forward(self, positions, cell, src, dst, images, counts, offsets):
        model = self.model
        valid = (src != dst) | images.ne(0).any(-1)
        delta = positions[src] - positions[dst]
        if cell is not None:
            delta = delta + (images[:, :, None] * cell[None]).sum(1)
        delta = torch.where(valid[:, None], delta, model.padding_displacement)
        distance = torch.linalg.vector_norm(delta, dim=-1)
        active = valid & (distance < model.cutoff)
        rot = so3.edge_frame(delta / distance[:, None])
        compact = TangentWigner.apply(rot, self.harmonic_index, self.harmonic_coefficients,
                                      self.harmonic_normalization, model.lmax, False)
        radial = model.rbf(distance)
        envelope = {rc: model.shell_switch(distance, rc, model.switch_width) * active for rc in set(model.layer_cutoffs)}
        degree = {rc: positions.new_zeros(len(positions)).index_add_(0, dst, e) for rc, e in envelope.items()}

        s = self.initial
        x = s.new_zeros(len(s), (model.lmax + 1) ** 2, model.channels)
        atom = s.new_zeros(len(s))
        scale = 1.0 / math.sqrt(len(self.interactions))
        for rc, interaction, norm, readout in zip(model.layer_cutoffs, self.interactions, model.readout_norms, model.readouts):
            s, x = interaction(s, x, src, dst, radial, compact, envelope[rc], degree[rc], self.state, self.chemistry, self.z,
                               counts, offsets, distance, active & (distance < rc))
            features = torch.cat((norm(s), self.chemistry), -1) if model.chem_condition else norm(s)
            atom = atom + scale * readout(features).squeeze(-1)
        outer = envelope[max(model.layer_cutoffs)]
        pair = 0.25 * ((self.pair_u[src] * self.pair_v[dst] + self.pair_v[src] * self.pair_u[dst]) * radial).sum(-1) * outer
        zbl = model.zbl(self.z[src], self.z[dst], distance, active)
        energy = atom.double().sum() + pair.double().sum() + torch.where(active, zbl, 0.).double().sum()
        term = model.physical_lr
        if term is None:
            return energy + self.absolute_offset
        q, self_e, b6, mu = term.predict_atomic_multipoles(s, x.index_select(1, self.cartesian), self.chemistry,
            s.new_zeros(len(s), 2), self.z, self.ids, self.charge, 1)
        short = term._short_range_element_coulomb_correction(q, self.z, src, dst, distance, outer)
        s6 = term.disp_s6 if b6 is not None else 0.0
        if self.tiles is not None:
            long = _IsolatedAllPairs.apply(positions, q, b6, mu, s6 if b6 is not None else None, self.tiles,
                                           term.sigma_spme, term.disp_r0_pow6, term.isolated_radius_floor_sq)
        elif self.mesh is not None:
            long = self.mesh(positions, cell, q, b6, mu, s6)
        else:
            long = fast_ewald_single_infer(positions, cell[None], q, term.sigma_spme, self.basis, self.modes)
        return energy + self_e.double().sum() + short.double().sum() + long.reshape(()) + self.absolute_offset
