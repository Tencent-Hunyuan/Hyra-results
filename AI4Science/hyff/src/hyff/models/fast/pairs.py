"""Learned pair potential and screened short-range nuclear repulsion."""
import torch
import triton as tr
import triton.language as tl

from hyff.kernels.fused_messages import _geometry, _poly


@tr.jit
def _pair_table(Coeff, r, pair, valid, INTERVALS: tl.constexpr, O: tl.constexpr,
                LOWER: tl.constexpr, CUTOFF: tl.constexpr, PRECISE_PHASE: tl.constexpr):
    inv: tl.constexpr = INTERVALS/(CUTOFF-LOWER)
    # A float32 interval coordinate around 1000 loses local radius bits, which
    # the steep ZBL curvature amplifies in the force. Evaluate the fraction first.
    radius = r.to(tl.float64) if PRECISE_PHASE else r
    coordinate = tl.minimum(tl.maximum((radius-LOWER)*inv, 0.0), INTERVALS)
    interval = tl.minimum(coordinate.to(tl.int32), INTERVALS-1)
    phase = (coordinate-interval).to(tl.float32)
    value, derivative = _poly(Coeff, interval, phase, pair, O, O, inv, 0)
    active = valid & (r < CUTOFF)
    return tl.where(active, value, 0.0), tl.where(active & (r >= LOWER), derivative, 0.0)


@tr.jit
def _pair_values2d(Coeff, ZBL, r, pair, valid, INTERVALS: tl.constexpr, O: tl.constexpr,
                   LOWER: tl.constexpr, CUTOFF: tl.constexpr, INNER_ZBL: tl.constexpr):
    # ZBL coefficients represent the smooth UNSWITCHED half-directed core.
    # The learned-pair branch retains the original polynomial unchanged.
    value, slope = _pair_table(Coeff, r, pair, valid, INTERVALS, O, LOWER, CUTOFF, INNER_ZBL)
    if INNER_ZBL:
        inner = valid & (r < LOWER)
        if tl.sum(tl.sum(inner.to(tl.int32), 1), 0) > 0:
            radius = tl.where(inner, tl.maximum(r, 1e-12), 1.)
            phi, dphi = tl.full(r.shape, 0., tl.float32), tl.full(r.shape, 0., tl.float32)
            for term in tl.static_range(4):
                amplitude = tl.load(ZBL + pair * 10 + term, inner, 0.)
                decay = tl.load(ZBL + pair * 10 + 4 + term, inner, 0.)
                screened = amplitude * tl.exp(-decay * radius)
                phi += screened
                dphi -= decay * screened
            core = phi / radius
            dcore = (dphi - core) / radius * (r >= 1e-12)
            value = tl.where(inner, core, value)
            slope = tl.where(inner, dcore, slope)
        # Apply each species-specific C2 switch exactly, outside interpolation.
        cutoff = tl.load(ZBL + pair * 10 + 8, valid, 1.)
        width = tl.load(ZBL + pair * 10 + 9, valid, 1.)
        x = tl.minimum(tl.maximum((cutoff - r) / width, 0.), 1.)
        switch = x * x * x * (10. - 15. * x + 6. * x * x)
        dswitch = -30. * x * x * (1. - x) * (1. - x) / width
        core_value, core_slope = value, slope
        value = core_value * switch
        slope = core_slope * switch + core_value * dswitch
    return value, slope


@tr.jit
def _pair_joint_forward(P, Cell, Neighbors, Shifts, Counts, Species, ZC, PC, ZBL, Energy,
                        N: tl.constexpr, K: tl.constexpr, NS: tl.constexpr,
                        ZI: tl.constexpr, ZL: tl.constexpr, ZR: tl.constexpr,
                        PI: tl.constexpr, PL: tl.constexpr, PR: tl.constexpr,
                        INNER_ZBL: tl.constexpr, USE_PAIR: tl.constexpr, BM: tl.constexpr, B: tl.constexpr):
    raw = tl.program_id(0) * BM + tl.arange(0, BM)
    node = tl.minimum(raw, N - 1)
    slot = tl.arange(0, B)
    j, valid, d, _, _, _ = _geometry(P, Cell, Neighbors, Shifts, node[:, None], slot[None, :], K)
    valid &= slot[None, :] < tl.load(Counts + node)[:, None]
    pair = tl.load(Species + node)[:, None] * NS + tl.load(Species + j)
    z, _ = _pair_values2d(ZC, ZBL, d, pair, valid, ZI, NS * NS, ZL, ZR, INNER_ZBL)
    tl.store(Energy + raw * 2, tl.sum(z.to(tl.float64), 1), raw < N)
    if USE_PAIR:
        p, _ = _pair_values2d(PC, ZBL, d, pair, valid, PI, NS * NS, PL, PR, False)
        ep = tl.sum(p.to(tl.float64), 1)
    else:
        ep = tl.full((BM,), 0., tl.float64)
    tl.store(Energy + raw * 2 + 1, ep, raw < N)


@tr.jit
def _pair_joint_backward(P, Cell, Neighbors, Shifts, Counts, Species, ZC, PC, ZBL, G, GP, GC,
                         N: tl.constexpr, K: tl.constexpr, NS: tl.constexpr,
                         ZI: tl.constexpr, ZL: tl.constexpr, ZR: tl.constexpr,
                         PI: tl.constexpr, PL: tl.constexpr, PR: tl.constexpr,
                         INNER_ZBL: tl.constexpr, USE_PAIR: tl.constexpr, CELL_GRAD: tl.constexpr,
                         BM: tl.constexpr, B: tl.constexpr):
    raw = tl.program_id(0) * BM + tl.arange(0, BM)
    node = tl.minimum(raw, N - 1)
    slot = tl.arange(0, B)
    j, valid, d, u, v, w = _geometry(P, Cell, Neighbors, Shifts, node[:, None], slot[None, :], K)
    valid &= slot[None, :] < tl.load(Counts + node)[:, None]
    pair = tl.load(Species + node)[:, None] * NS + tl.load(Species + j)
    _, zd = _pair_values2d(ZC, ZBL, d, pair, valid, ZI, NS * NS, ZL, ZR, INNER_ZBL)
    gz = tl.load(G + node * 2).to(tl.float32)[:, None]
    slope = (gz + tl.load(G + j * 2).to(tl.float32)) * zd
    own = gz * zd
    if USE_PAIR:
        _, pd = _pair_values2d(PC, ZBL, d, pair, valid, PI, NS * NS, PL, PR, False)
        gp = tl.load(G + node * 2 + 1).to(tl.float32)[:, None]
        slope += (gp + tl.load(G + j * 2 + 1).to(tl.float32)) * pd
        own += gp * pd
    tl.store(GP + raw * 3, -tl.sum(slope * u, 1), raw < N)
    tl.store(GP + raw * 3 + 1, -tl.sum(slope * v, 1), raw < N)
    tl.store(GP + raw * 3 + 2, -tl.sum(slope * w, 1), raw < N)
    if CELL_GRAD:
        for axis in tl.static_range(3):
            shift = tl.load(Shifts + (node[:, None] * K + slot[None, :]) * 3 + axis, valid, 0).to(tl.float32)
            tl.store(GC + raw * 9 + axis * 3, tl.sum(own * shift * u, 1), raw < N)
            tl.store(GC + raw * 9 + axis * 3 + 1, tl.sum(own * shift * v, 1), raw < N)
            tl.store(GC + raw * 9 + axis * 3 + 2, tl.sum(own * shift * w, 1), raw < N)


class FactoredJointPairFn(torch.autograd.Function):
    @staticmethod
    def forward(ctx, p, cell, neighbors, shifts, counts, species, zc, pc, zbl,
                ns, zdomain, pdomain, use_pair, bm):
        n, k = neighbors.shape
        energy = p.new_empty(n, 2, dtype=torch.float64)
        inner = zbl is not None
        zbl = p if zbl is None else zbl
        options = n, k, ns, len(zc), *zdomain, len(pc), *pdomain, inner, use_pair, bm, tr.next_power_of_2(k)
        _pair_joint_forward[(tr.cdiv(n, bm),)](p, cell, neighbors, shifts, counts, species, zc, pc, zbl,
                                              energy, *options, num_warps=4, enable_fp_fusion=False)
        ctx.save_for_backward(p, cell, neighbors, shifts, counts, species, zc, pc, zbl)
        ctx.options = options
        return energy

    @staticmethod
    def backward(ctx, gradient):
        if torch.is_grad_enabled():
            raise RuntimeError("Joint pairs provide inference VJPs only")
        p, cell, neighbors, shifts, counts, species, zc, pc, zbl = ctx.saved_tensors
        n, k, ns, zi, zl, zr, pi, pl, pr, inner, use_pair, bm, b = ctx.options
        need_cell = ctx.needs_input_grad[1]
        gp, gc = torch.empty_like(p), p.new_empty(n, 9) if need_cell else p
        _pair_joint_backward[(tr.cdiv(n, bm),)](p, cell, neighbors, shifts, counts, species, zc, pc, zbl,
                                               gradient.contiguous(), gp, gc,
                                               n, k, ns, zi, zl, zr, pi, pl, pr, inner, use_pair, need_cell,
                                               bm, b, num_warps=4, enable_fp_fusion=False)
        return gp, gc.double().sum(0).reshape(3, 3).to(cell.dtype) if need_cell else None, *(None for _ in range(12))


def joint_pairs(p, cell, view, species, zbl_table, pair_table, n_species, *, use_pair=True, atom_tile=4):
    if getattr(zbl_table, 'factored_zbl', None) is not True or zbl_table.inner_zbl is None:
        raise ValueError('Explicit unswitched ZBL core table and analytical metadata required')
    if p.device.type != "cuda":
        raise TypeError("Factored pair transport requires a CUDA tensor")
    return FactoredJointPairFn.apply(p, cell, view.neighbors, view.shifts, view.counts, species,
                             zbl_table.coefficients, pair_table.coefficients, zbl_table.inner_zbl,
                             int(n_species), (zbl_table.lower, zbl_table.cutoff),
                             (pair_table.lower, pair_table.cutoff), bool(use_pair), atom_tile)


@tr.jit
def _pair_energy_and_derivatives(P, Cell, Neighbors, Shifts, Counts, Species, ZC, PC, ZBL,
                                 Energy, Gradient, Virial, N: tl.constexpr, K: tl.constexpr,
                                 NS: tl.constexpr, ZI: tl.constexpr, ZL: tl.constexpr, ZR: tl.constexpr,
                                 PI: tl.constexpr, PL: tl.constexpr, PR: tl.constexpr,
                                 CELL_GRAD: tl.constexpr, BM: tl.constexpr, B: tl.constexpr):
    row = tl.program_id(0) * BM + tl.arange(0, BM)
    center = tl.minimum(row, N - 1)
    slot = tl.arange(0, B)
    j, valid, r, ux, uy, uz = _geometry(P, Cell, Neighbors, Shifts, center[:, None], slot[None, :], K)
    valid &= slot[None, :] < tl.load(Counts + center)[:, None]
    pair = tl.load(Species + center)[:, None] * NS + tl.load(Species + j)
    nuclear, dn = _pair_values2d(ZC, ZBL, r, pair, valid, ZI, NS * NS, ZL, ZR, True)
    learned, dl = _pair_values2d(PC, ZBL, r, pair, valid, PI, NS * NS, PL, PR, False)
    slope = dn + dl
    gx, gy, gz = slope * ux, slope * uy, slope * uz
    tl.store(Energy + row, tl.sum(nuclear.to(tl.float64) + learned.to(tl.float64), 1), row < N)
    # The reverse edge supplies an equal derivative for the total scalar energy.
    tl.store(Gradient + 3 * row, -2. * tl.sum(gx, 1), row < N)
    tl.store(Gradient + 3 * row + 1, -2. * tl.sum(gy, 1), row < N)
    tl.store(Gradient + 3 * row + 2, -2. * tl.sum(gz, 1), row < N)
    if CELL_GRAD:
        for a in tl.static_range(3):
            shift = tl.load(Shifts + 3 * (center[:, None] * K + slot[None, :]) + a, valid, 0)
            tl.store(Virial + 9 * row + 3 * a, tl.sum(shift * gx, 1), row < N)
            tl.store(Virial + 9 * row + 3 * a + 1, tl.sum(shift * gy, 1), row < N)
            tl.store(Virial + 9 * row + 3 * a + 2, tl.sum(shift * gz, 1), row < N)


class _TotalPairEnergy(torch.autograd.Function):
    @staticmethod
    def forward(ctx, p, cell, neighbors, shifts, counts, species, zc, pc, inner, ns, zrange, prange):
        n, k = neighbors.shape
        position_gradient = torch.empty_like(p)
        energies = p.new_empty(n, dtype=torch.float64)
        need_cell = ctx.needs_input_grad[1]
        virial = p.new_empty(n, 9) if need_cell else p
        _pair_energy_and_derivatives[(tr.cdiv(n, 4),)](
            p, cell, neighbors, shifts, counts, species, zc, pc, inner, energies, position_gradient, virial,
            n, k, ns, len(zc), *zrange, len(pc), *prange, need_cell, 4, tr.next_power_of_2(k),
            num_warps=4, enable_fp_fusion=False)
        cell_gradient = virial.double().sum(0).reshape(3, 3).to(cell.dtype) if need_cell else None
        ctx.save_for_backward(position_gradient, cell_gradient)
        return energies.sum()

    @staticmethod
    def backward(ctx, upstream):
        if torch.is_grad_enabled():
            raise RuntimeError("Pair energy supplies first-order inference derivatives only")
        position, cell = ctx.saved_tensors
        scale = upstream.to(position.dtype)
        return position * scale, cell * scale if cell is not None else None, *(None for _ in range(10))


def total_pair_energy(p, cell, view, species, zbl, pair, n_species):
    """Sum the two symmetric pair potentials and evaluate their shared radial derivative once."""
    if zbl.inner_zbl is None or getattr(zbl, "factored_zbl", False) is not True:
        raise ValueError("The analytical ZBL inner core is required")
    return _TotalPairEnergy.apply(p, cell, view.neighbors, view.shifts, view.counts, species,
                                  zbl.coefficients, pair.coefficients, zbl.inner_zbl, n_species,
                                  (zbl.lower, zbl.cutoff), (pair.lower, pair.cutoff))
