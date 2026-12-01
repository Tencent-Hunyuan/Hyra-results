"""Thin scalar shell with reciprocal-edge position and full cell derivatives."""
import math

import torch
import triton as tr
import triton.language as tl

from hyff.kernels.fused_messages import _poly
from .transport import _envelope, _geom_bn1, _species_pair_id


@tr.jit
def _filter(Coeff, r, ch, valid, C: tl.constexpr, I: tl.constexpr,
            RC: tl.constexpr, W: tl.constexpr, C3: tl.constexpr, LOWER: tl.constexpr):
    inv: tl.constexpr = I / (RC - LOWER)
    u = tl.minimum(tl.maximum((r - LOWER) * inv, 0.), I)
    idx = tl.minimum(u.to(tl.int32), I - 1)
    value, deriv = _poly(Coeff, idx, u - idx, ch, C, C, inv, 0)
    env, de = _envelope(r, valid, RC, W, 0., 0., C3)
    return .25 * value * env, .25 * (deriv * env * ((r >= LOWER) & (r < RC)) + value * de)


@tr.jit
def _thin_cell_forward(P, Cell, Neighbors, Shifts, Counts, M, Coeff,
                       Species, PairLookup, Out,
                       K: tl.constexpr, C: tl.constexpr, B: tl.constexpr,
                       I: tl.constexpr, NSPEC: tl.constexpr,
                       RC: tl.constexpr, W: tl.constexpr, C3: tl.constexpr, LOWER: tl.constexpr):
    i = tl.program_id(0)
    slots, ch = tl.arange(0, B), tl.arange(0, C)
    count = tl.load(Counts + i)
    j, valid, r, ux, uy, uz, sx, sy, sz = _geom_bn1(
        P, Cell, Neighbors, Shifts, i, slots, count, K)
    pair_id = _species_pair_id(Species, PairLookup, i, j, valid, NSPEC)
    weight, _ = _filter(Coeff + pair_id[:, None] * I * 6 * C,
        r[:, None], ch[None, :], valid[:, None], C, I, RC, W, C3, LOWER)
    sender = tl.load(M + j[:, None] * C + ch[None, :], valid[:, None], 0.)
    tl.store(Out + i * C + ch, tl.sum(weight * sender, 0))


@tr.jit
def _thin_cell_backward(P, Cell, Neighbors, Shifts, Counts, M, Coeff,
                        Species, PairLookup, G, GP, GM, GC,
                        K: tl.constexpr, C: tl.constexpr, B: tl.constexpr,
                        I: tl.constexpr, NSPEC: tl.constexpr,
                        RC: tl.constexpr, W: tl.constexpr, C3: tl.constexpr, LOWER: tl.constexpr,
                        NEED_CELL: tl.constexpr):
    i = tl.program_id(0)
    slots, ch = tl.arange(0, B), tl.arange(0, C)
    count = tl.load(Counts + i)
    j, valid, r, ux, uy, uz, sx, sy, sz = _geom_bn1(
        P, Cell, Neighbors, Shifts, i, slots, count, K)
    pair_id = _species_pair_id(Species, PairLookup, i, j, valid, NSPEC)
    weight, deriv = _filter(Coeff + pair_id[:, None] * I * 6 * C,
        r[:, None], ch[None, :], valid[:, None], C, I, RC, W, C3, LOWER)
    mi = tl.load(M + i * C + ch)[None, :]
    mj = tl.load(M + j[:, None] * C + ch[None, :], valid[:, None], 0.)
    gi = tl.load(G + i * C + ch)[None, :]
    gj = tl.load(G + j[:, None] * C + ch[None, :], valid[:, None], 0.)

    # Reciprocal image topology and symmetric banks permit atomic-free p/M VJPs.
    radial_joint = tl.sum(deriv * (mi * gj + mj * gi), 1)
    tl.store(GP + i * 3, -tl.sum(radial_joint * ux, 0))
    tl.store(GP + i * 3 + 1, -tl.sum(radial_joint * uy, 0))
    tl.store(GP + i * 3 + 2, -tl.sum(radial_joint * uz, 0))
    tl.store(GM + i * C + ch, tl.sum(weight * gj, 0))

    if NEED_CELL:
        # Sum every directed edge once. radial_joint here would double-count.
        radial_own = tl.sum(deriv * mj * gi, 1)
        fx, fy, fz = radial_own * ux, radial_own * uy, radial_own * uz
        tl.store(GC + i * 9 + 0, tl.sum(sx * fx, 0))
        tl.store(GC + i * 9 + 1, tl.sum(sx * fy, 0))
        tl.store(GC + i * 9 + 2, tl.sum(sx * fz, 0))
        tl.store(GC + i * 9 + 3, tl.sum(sy * fx, 0))
        tl.store(GC + i * 9 + 4, tl.sum(sy * fy, 0))
        tl.store(GC + i * 9 + 5, tl.sum(sy * fz, 0))
        tl.store(GC + i * 9 + 6, tl.sum(sz * fx, 0))
        tl.store(GC + i * 9 + 7, tl.sum(sz * fy, 0))
        tl.store(GC + i * 9 + 8, tl.sum(sz * fz, 0))


class _ThinCell(torch.autograd.Function):
    @staticmethod
    def forward(ctx, p, cell, neighbors, shifts, counts, sender, coeff,
                species, pair_lookup, intervals, cutoff, width, c3, lower):
        n, c = sender.shape
        k = neighbors.shape[1]
        out = torch.empty_like(sender)
        _thin_cell_forward[(n,)](p, cell, neighbors, shifts, counts, sender,
            coeff, species, pair_lookup, out, k, c, tr.next_power_of_2(k),
            intervals, pair_lookup.shape[0], cutoff, width, c3, lower,
            num_warps=1, enable_fp_fusion=False)
        ctx.save_for_backward(p, cell, neighbors, shifts, counts, sender,
                              coeff, species, pair_lookup)
        ctx.options = (intervals, cutoff, width, c3, lower)
        return out

    @staticmethod
    def backward(ctx, g):
        if torch.is_grad_enabled():
            raise RuntimeError('Thin cell transport supports first-order inference VJPs only')
        p, cell, neighbors, shifts, counts, sender, coeff, species, pair_lookup = ctx.saved_tensors
        intervals, cutoff, width, c3, lower = ctx.options
        n, c = sender.shape
        k = neighbors.shape[1]
        need_cell = ctx.needs_input_grad[1]
        gp, gm = torch.empty_like(p), torch.empty_like(sender)
        gc = p.new_empty((n, 9)) if need_cell else p
        _thin_cell_backward[(n,)](p, cell, neighbors, shifts, counts, sender,
            coeff, species, pair_lookup, g.contiguous(), gp, gm, gc,
            k, c, tr.next_power_of_2(k), intervals, pair_lookup.shape[0],
            cutoff, width, c3, lower, need_cell, num_warps=1, enable_fp_fusion=False)
        cell_gradient = gc.double().sum(0).reshape(3, 3).to(cell.dtype) if need_cell else None
        return gp, cell_gradient, None, None, None, gm, None, None, None, None, None, None, None, None


def thin_messages_cell(p, cell, view, sender, table, cutoff, width, *, species, pair_lookup):
    """CUDA FP32 C4/C8 shell with explicit cell VJP; no implicit eager fallback.

    Setup/gate must verify integer counts, bounded indices, negative padding,
    exact reverse edges (j,i,-image), and finite p/cell/sender/coefficients.
    Species must lie in [0, NSPEC); pair_lookup must be symmetric with IDs in
    [0, pair_count). Those value/topology checks stay outside this capture-safe
    wrapper. Nonzero self images are supported. Coefficients and species maps
    are frozen; no coefficient VJP is given.
    """
    if p.ndim != 2 or p.shape[1] != 3 or len(p) == 0 or cell.shape != (3, 3):
        raise ValueError('A nonempty Nx3 position tensor and one 3x3 cell are required')
    if sender.ndim != 2 or sender.shape[0] != len(p) or sender.shape[1] not in (4, 8):
        raise ValueError('Thin cell transport requires Nx4 or Nx8 sender values')
    if p.device.type != 'cuda':
        raise TypeError('Thin cell transport is an explicit CUDA component')
    if p.dtype != torch.float32 or cell.dtype != torch.float32 or sender.dtype != torch.float32:
        raise TypeError('Position, cell and sender must be FP32')
    neighbors, shifts, counts = view.neighbors, view.shifts, view.counts
    if neighbors.ndim != 2 or neighbors.shape[0] != len(p) or neighbors.shape[1] < 1:
        raise ValueError('Neighbor storage must have a positive per-atom capacity')
    if shifts.shape != (*neighbors.shape, 3) or counts.shape != (len(p),):
        raise ValueError('Neighbor, integer-image and count layouts disagree')
    integer_dtypes = (torch.int32, torch.int64)
    if any(value.dtype not in integer_dtypes for value in (neighbors, shifts, counts, species)):
        raise TypeError('Neighbor indices, image shifts, counts and species must be integer tensors')
    tensors = (p, cell, sender, neighbors, shifts, counts, species, pair_lookup, table.coefficients)
    if any(value.device != p.device or not value.is_contiguous() for value in tensors):
        raise ValueError('All tensors must share the CUDA device and have contiguous storage')
    if table.coefficients.dtype != torch.float32 or table.coefficients.requires_grad:
        raise TypeError('Coefficient banks must be frozen FP32 tensors')
    if any(isinstance(value, bool) or not isinstance(value, int) or value <= 0
           for value in (table.intervals, table.pair_count)):
        raise ValueError('Table intervals and pair count must be positive integers')
    if pair_lookup.ndim != 2 or pair_lookup.shape[0] < 1:
        raise ValueError('A nonempty square species-pair lookup is required')
    cutoff_f, width_f = float(cutoff), float(width)
    if not (cutoff_f > 0.0 and cutoff_f < 1e30 and width_f > 0.0 and width_f < 1e30):
        raise ValueError('Finite positive cutoff and switching width are required')
    ns, channels = pair_lookup.shape[0], sender.shape[1]
    if (table.coefficients.shape != (ns * (ns + 1) // 2, table.intervals, 6, channels)
            or table.cutoff != cutoff_f or not 0 <= table.lower < cutoff_f
            or species.shape != (len(p),) or pair_lookup.shape != (ns, ns)):
        raise ValueError("Invalid thin-shell coefficient layout or radial domain")
    return _ThinCell.apply(p, cell, neighbors, shifts, counts, sender, table.coefficients,
                          species, pair_lookup, table.intervals, cutoff_f, width_f, table.switch == "c3", table.lower)
