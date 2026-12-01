"""Frozen element, readout, and equivariant node kernels for the fast family."""
from __future__ import annotations

import torch
from torch import nn
from torch.nn import functional as F
import triton as tr
import triton.language as tl
import triton.language.extra.cuda.libdevice as libdevice

from hyff.kernels.fused_linear import _accurate_dot
from hyff.kernels.local_features_fp64 import _load_tensor, _load_vector, _square_order2
from hyff.kernels.fused_messages import _matvec, _q, _stv
from hyff.models.l2_potential import _channel_tensor_vector, _channel_tensor_square, _channel_vector_tensor
from hyff.models.next_node import legacy_norm, smooth_norm
from hyff.models.next_element import ElementSwiGLU, element_groups

PRECISIONS = ("fp32", "tf32x3", "fp16x3_triton")


@tr.jit
def affine_dot(a, b, precision: tl.constexpr):
    if precision == "fp16x3":
        return _accurate_dot(a, b, 0., "fp16x3")
    else:
        return tl.dot(a, b, input_precision=precision)


@tr.jit
def asinh_fp32(x):
    a = tl.abs(x)
    # asinh(a) = log1p(a + a*a/(1 + sqrt(1+a*a))).  Correct the
    # rounding in 1+u so small arguments do not lose relative accuracy.
    u = a + a * a / (1. + tl.sqrt(1. + a * a))
    y = 1. + u
    value = tl.log(y) - ((y - 1.) - u) / y
    value = tl.where(a > 1.e18, tl.log(a) + 0.6931471805599453, value)
    return tl.where(x < 0., -value, value)


def dot_precision(precision):
    if precision not in PRECISIONS:
        raise ValueError(f"precision must be one of {PRECISIONS}")
    # Single-pass TF32 failed trained-weight parity. TF32x3 is the supported
    # fast policy; both policies keep all learned weights in FP32.
    return {"fp32": "ieee", "tf32x3": "tf32x3", "fp16x3_triton": "fp16x3"}[precision]


@tr.jit
def _element_forward(
    X, Cond, Order, TileSpecies, TileStart, TileEnd,
    WI, WG, WD, WO, Bias, Gate, CW, Shift, Y, Pre,
    I: tl.constexpr, R: tl.constexpr, H: tl.constexpr, O: tl.constexpr,
    D: tl.constexpr, BI: tl.constexpr, BR: tl.constexpr, BH: tl.constexpr,
    BO: tl.constexpr, BD: tl.constexpr, BM: tl.constexpr,
    FIXED: tl.constexpr, PREC: tl.constexpr,
):
    tile = tl.program_id(0)
    species = tl.load(TileSpecies + tile)
    index = tl.load(TileStart + tile) + tl.arange(0, BM)
    valid = index < tl.load(TileEnd + tile)
    row = tl.load(Order + index, valid, 0)
    i, r, h, o = tl.arange(0, BI), tl.arange(0, BR), tl.arange(0, BH), tl.arange(0, BO)
    x = tl.load(X + row[:, None] * I + i[None, :], valid[:, None] & (i[None, :] < I), 0.)
    wi = tl.load(WI + (species * R + r[None, :]) * I + i[:, None],
                 (i[:, None] < I) & (r[None, :] < R), 0.)
    latent = affine_dot(x, wi, PREC)
    if FIXED:
        latent += tl.load(Shift + row[:, None] * R + r[None, :], valid[:, None] & (r[None, :] < R), 0.)
    else:
        d = tl.arange(0, BD)
        cond = tl.load(Cond + row[:, None] * D + d[None, :], valid[:, None] & (d[None, :] < D), 0.)
        cw = tl.load(CW + r[None, :] * D + d[:, None], (d[:, None] < D) & (r[None, :] < R), 0.)
        latent += affine_dot(cond, cw, PREC)
    wg = tl.load(WG + (species * (2 * H) + h[None, :]) * R + r[:, None],
                 (r[:, None] < R) & (h[None, :] < H), 0.)
    wu = tl.load(WG + (species * (2 * H) + H + h[None, :]) * R + r[:, None],
                 (r[:, None] < R) & (h[None, :] < H), 0.)
    g = affine_dot(latent, wg, PREC) + tl.load(Bias + species * 2 * H + h, h < H, 0.)[None, :]
    u = affine_dot(latent, wu, PREC) + tl.load(Bias + species * 2 * H + H + h, h < H, 0.)[None, :]
    hidden = g / (1. + tl.exp(-g)) * u
    tl.store(Pre + row[:, None] * 2 * H + h[None, :], g, valid[:, None] & (h[None, :] < H))
    tl.store(Pre + row[:, None] * 2 * H + H + h[None, :], u, valid[:, None] & (h[None, :] < H))
    wd = tl.load(WD + (species * R + r[None, :]) * H + h[:, None],
                 (h[:, None] < H) & (r[None, :] < R), 0.)
    down = affine_dot(hidden, wd, PREC)
    wo = tl.load(WO + (species * O + o[None, :]) * R + r[:, None],
                 (r[:, None] < R) & (o[None, :] < O), 0.)
    output = affine_dot(down, wo, PREC) * tl.load(Gate + o, o < O, 0.)[None, :]
    tl.store(Y + row[:, None] * O + o[None, :], output, valid[:, None] & (o[None, :] < O))


@tr.jit
def _element_backward(
    GY, Pre, Order, TileSpecies, TileStart, TileEnd,
    WI, WG, WD, WO, Gate, CW, GX, GCond,
    I: tl.constexpr, R: tl.constexpr, H: tl.constexpr, O: tl.constexpr,
    D: tl.constexpr, BI: tl.constexpr, BR: tl.constexpr, BH: tl.constexpr,
    BO: tl.constexpr, BD: tl.constexpr, BM: tl.constexpr,
    FIXED: tl.constexpr, NEED_COND: tl.constexpr, PREC: tl.constexpr,
):
    tile = tl.program_id(0)
    species = tl.load(TileSpecies + tile)
    index = tl.load(TileStart + tile) + tl.arange(0, BM)
    valid = index < tl.load(TileEnd + tile)
    row = tl.load(Order + index, valid, 0)
    i, r, h, o = tl.arange(0, BI), tl.arange(0, BR), tl.arange(0, BH), tl.arange(0, BO)
    gy = tl.load(GY + row[:, None] * O + o[None, :], valid[:, None] & (o[None, :] < O), 0.)
    gy *= tl.load(Gate + o, o < O, 0.)[None, :]
    wo = tl.load(WO + (species * O + o[:, None]) * R + r[None, :],
                 (o[:, None] < O) & (r[None, :] < R), 0.)
    down = affine_dot(gy, wo, PREC)
    wd = tl.load(WD + (species * R + r[:, None]) * H + h[None, :],
                 (r[:, None] < R) & (h[None, :] < H), 0.)
    dh = affine_dot(down, wd, PREC)
    g = tl.load(Pre + row[:, None] * 2 * H + h[None, :], valid[:, None] & (h[None, :] < H), 0.)
    u = tl.load(Pre + row[:, None] * 2 * H + H + h[None, :], valid[:, None] & (h[None, :] < H), 0.)
    sigmoid = 1. / (1. + tl.exp(-g))
    dg = dh * u * (sigmoid + g * sigmoid * (1. - sigmoid))
    du = dh * g * sigmoid
    wg = tl.load(WG + (species * 2 * H + h[:, None]) * R + r[None, :],
                 (h[:, None] < H) & (r[None, :] < R), 0.)
    wu = tl.load(WG + (species * 2 * H + H + h[:, None]) * R + r[None, :],
                 (h[:, None] < H) & (r[None, :] < R), 0.)
    dl = affine_dot(dg, wg, PREC) + affine_dot(du, wu, PREC)
    wi = tl.load(WI + (species * R + r[:, None]) * I + i[None, :],
                 (r[:, None] < R) & (i[None, :] < I), 0.)
    dx = affine_dot(dl, wi, PREC)
    tl.store(GX + row[:, None] * I + i[None, :], dx, valid[:, None] & (i[None, :] < I))
    if NEED_COND and not FIXED:
        d = tl.arange(0, BD)
        cw = tl.load(CW + r[:, None] * D + d[None, :], (r[:, None] < R) & (d[None, :] < D), 0.)
        dc = affine_dot(dl, cw, PREC)
        tl.store(GCond + row[:, None] * D + d[None, :], dc, valid[:, None] & (d[None, :] < D))


class _GroupedElementFn(torch.autograd.Function):
    @staticmethod
    def forward(ctx, x, cond, order, species, start, end, wi, wg, wd, wo, bias, gate, cw, shift, fixed, bm, precision, warps=4):
        x, cond = x.contiguous(), cond.contiguous()
        n, i = x.shape
        r, h, o, d = wi.shape[1], wd.shape[2], wo.shape[1], cw.shape[1]
        sizes = (i, r, h, o, d, *(max(16, tr.next_power_of_2(s)) for s in (i, r, h, o, d)), bm)
        y, pre = x.new_empty(n, o), x.new_empty(n, 2 * h)
        _element_forward[(len(species),)](
            x, cond, order, species, start, end, wi, wg, wd, wo, bias, gate, cw, shift,
            y, pre, *sizes, fixed, precision, num_warps=warps, enable_fp_fusion=True,
        )
        ctx.save_for_backward(pre, order, species, start, end, wi, wg, wd, wo, gate, cw)
        ctx.options = sizes, fixed, precision, cond.shape, warps
        return y

    @staticmethod
    def backward(ctx, gradient):
        if torch.is_grad_enabled():
            raise RuntimeError("Frozen SwiGLU supplies inference VJPs, not force-training derivatives")
        pre, order, species, start, end, wi, wg, wd, wo, gate, cw = ctx.saved_tensors
        sizes, fixed, precision, cond_shape, warps = ctx.options
        gx = gradient.new_empty(len(pre), sizes[0])
        need_cond = ctx.needs_input_grad[1] and not fixed
        gc = gradient.new_empty(cond_shape) if need_cond else gradient
        _element_backward[(len(species),)](
            gradient.contiguous(), pre, order, species, start, end, wi, wg, wd, wo, gate, cw,
            gx, gc, *sizes, fixed, need_cond, precision, num_warps=warps, enable_fp_fusion=True,
        )
        return gx, gc if need_cond else None, *(None for _ in range(len(ctx.needs_input_grad) - 2))


class FrozenElementSwiGLU(nn.Module):
    """Fixed-composition ElementSwiGLU with CPU oracle and fused CUDA adjoint."""

    def __init__(self, original, numbers, fixed_cond=None, precision="tf32x3", rows=16, warps=4):
        super().__init__()
        if not isinstance(original, ElementSwiGLU):
            raise TypeError("Expected an ElementSwiGLU")
        if any(p.requires_grad for p in original.parameters()):
            raise ValueError("Freeze the model before packing its element factors")
        if rows not in (16, 32, 64):
            raise ValueError("Expert row tile must be 16, 32, or 64")
        self.precision, self.rows = precision, rows
        if warps not in (2, 4, 8):
            raise ValueError("Expert warps must be 2, 4, or 8")
        self.warps = warps
        self.dot_precision = dot_precision(precision)
        species, sizes, order, inverse = element_groups(numbers)
        self.sizes = tuple(sizes)
        self.register_buffer("order", order)
        self.register_buffer("inverse", inverse)
        for name in ("w_in", "w_gate_up", "w_down", "w_out", "bias"):
            self.register_buffer(name, getattr(original, name).detach()[species].clone().contiguous())
        self.register_buffer("out_gate", original.out_gate.detach().clone())
        self.register_buffer("condition_weight", original.condition.weight.detach().clone())
        self.fixed = fixed_cond is not None
        if self.fixed:
            with torch.no_grad():
                # Keep the actual per-atom value. Even repeated chemistry can
                # differ by an FP32 ulp between GEMM row tiles.
                shift = original.condition(fixed_cond)
        else:
            shift = original.w_in.new_zeros(len(species), original.w_in.shape[1])
        self.register_buffer("shift", shift.contiguous())
        ts, starts, ends = [], [], []
        offset = 0
        for species_index, size in enumerate(sizes):
            for begin in range(offset, offset + size, rows):
                ts.append(species_index)
                starts.append(begin)
                ends.append(offset + size)
            offset += size
        for name, values in (("tile_species", ts), ("tile_start", starts), ("tile_end", ends)):
            self.register_buffer(name, torch.tensor(values, device=numbers.device, dtype=torch.int64))
        self.requires_grad_(False)

    def reference(self, x, cond):
        inputs = x[self.order].split(self.sizes)
        conditions = None if self.fixed else cond[self.order].split(self.sizes)
        shifts = self.shift[self.order].split(self.sizes) if self.fixed else None
        out = []
        for k, values in enumerate(inputs):
            shift = shifts[k] if self.fixed else F.linear(conditions[k], self.condition_weight)
            latent = F.linear(values, self.w_in[k]) + shift
            g, u = F.linear(latent, self.w_gate_up[k], self.bias[k]).chunk(2, -1)
            out.append(F.linear(F.linear(F.silu(g) * u, self.w_down[k]), self.w_out[k]))
        return torch.cat(out)[self.inverse] * self.out_gate

    def forward(self, x, cond, groups=None):
        if x.device.type != "cuda":
            return self.reference(x, cond)
        if x.dtype != torch.float32:
            raise ValueError("The CUDA element kernel consumes FP32 features")
        return _GroupedElementFn.apply(
            x, cond, self.order, self.tile_species, self.tile_start, self.tile_end,
            self.w_in, self.w_gate_up, self.w_down, self.w_out, self.bias, self.out_gate,
            self.condition_weight, self.shift, self.fixed, self.rows, self.dot_precision,
            self.warps,
        )


@tr.jit
def _head_forward(X, Cond, NW, NB, W1, Bias, W2, B2, CW, AW, AB,
                  Out, Aux, Mean, Rstd, Pre,
                  N: tl.constexpr, H: tl.constexpr, O: tl.constexpr, A: tl.constexpr,
                  BH: tl.constexpr, BO: tl.constexpr, BA: tl.constexpr,
                  EPS: tl.constexpr, BM: tl.constexpr, FP64: tl.constexpr,
                  DYNAMIC: tl.constexpr, PREC: tl.constexpr):
    row = tl.program_id(0) * BM + tl.arange(0, BM)
    c = tl.arange(0, BH)
    valid = (row[:, None] < N) & (c[None, :] < H)
    x = tl.load(X + row[:, None] * H + c[None, :], valid, 0.)
    nw, nb = tl.load(NW + c, c < H, 0.), tl.load(NB + c, c < H, 0.)
    if FP64:
        x, nw, nb = x.to(tl.float64), nw.to(tl.float64), nb.to(tl.float64)
    mean = tl.sum(x, 1) / H
    deviation = tl.where(c[None, :] < H, x - mean[:, None], 0.)
    rstd = tl.rsqrt(tl.sum(deviation * deviation, 1) / H + EPS)
    xn = (deviation * rstd[:, None] * nw[None, :] + nb[None, :]).to(tl.float32)
    k = tl.arange(0, BH)
    w1 = tl.load(W1 + c[None, :] * H + k[:, None], (k[:, None] < H) & (c[None, :] < H), 0.)
    pre = affine_dot(xn, w1, PREC)
    pre += tl.load(Bias + row[:, None] * H + c[None, :], valid, 0.)
    if DYNAMIC:
        q = tl.load(Cond + row * 2, row < N, 0.)
        m = tl.load(Cond + row * 2 + 1, row < N, 0.)
        pre += q[:, None] * tl.load(CW + c * 2, c < H, 0.)[None, :]
        pre += m[:, None] * tl.load(CW + c * 2 + 1, c < H, 0.)[None, :]
    hidden = pre / (1. + tl.exp(-pre))
    o = tl.arange(0, BO)
    w2 = tl.load(W2 + o[None, :] * H + k[:, None], (k[:, None] < H) & (o[None, :] < O), 0.)
    result = affine_dot(hidden, w2, PREC) + tl.load(B2 + o, o < O, 0.)[None, :]
    tl.store(Out + row[:, None] * O + o[None, :], result, (row[:, None] < N) & (o[None, :] < O))
    if A > 0:
        a = tl.arange(0, BA)
        aw = tl.load(AW + a[None, :] * H + k[:, None], (k[:, None] < H) & (a[None, :] < A), 0.)
        auxiliary = affine_dot(xn, aw, PREC) + tl.load(AB + a, a < A, 0.)[None, :]
        tl.store(Aux + row[:, None] * A + a[None, :], auxiliary, (row[:, None] < N) & (a[None, :] < A))
    tl.store(Pre + row[:, None] * H + c[None, :], pre, valid)
    tl.store(Mean + row, mean, row < N)
    tl.store(Rstd + row, rstd, row < N)


@tr.jit
def _head_backward(X, NW, W1, W2, CW, AW, Mean, Rstd, Pre, GOut, GAux, GX, GCond,
                   N: tl.constexpr, H: tl.constexpr, O: tl.constexpr, A: tl.constexpr,
                   BH: tl.constexpr, BO: tl.constexpr, BA: tl.constexpr,
                   BM: tl.constexpr, FP64: tl.constexpr, DYNAMIC: tl.constexpr, PREC: tl.constexpr):
    row = tl.program_id(0) * BM + tl.arange(0, BM)
    c, k, o = tl.arange(0, BH), tl.arange(0, BH), tl.arange(0, BO)
    valid = (row[:, None] < N) & (c[None, :] < H)
    gy = tl.load(GOut + row[:, None] * O + o[None, :], (row[:, None] < N) & (o[None, :] < O), 0.)
    w2 = tl.load(W2 + o[:, None] * H + k[None, :], (o[:, None] < O) & (k[None, :] < H), 0.)
    dh = affine_dot(gy, w2, PREC)
    pre = tl.load(Pre + row[:, None] * H + c[None, :], valid, 0.)
    sigmoid = 1. / (1. + tl.exp(-pre))
    dp = dh * (sigmoid + pre * sigmoid * (1. - sigmoid))
    w1 = tl.load(W1 + c[:, None] * H + k[None, :], (c[:, None] < H) & (k[None, :] < H), 0.)
    dxn = affine_dot(dp, w1, PREC)
    if A > 0:
        a = tl.arange(0, BA)
        ga = tl.load(GAux + row[:, None] * A + a[None, :], (row[:, None] < N) & (a[None, :] < A), 0.)
        aw = tl.load(AW + a[:, None] * H + k[None, :], (a[:, None] < A) & (k[None, :] < H), 0.)
        dxn += affine_dot(ga, aw, PREC)
    if DYNAMIC:
        dq = tl.sum(dp * tl.load(CW + c * 2, c < H, 0.)[None, :], 1)
        dm = tl.sum(dp * tl.load(CW + c * 2 + 1, c < H, 0.)[None, :], 1)
        tl.store(GCond + row * 2, dq, row < N)
        tl.store(GCond + row * 2 + 1, dm, row < N)
    x = tl.load(X + row[:, None] * H + c[None, :], valid, 0.)
    nw = tl.load(NW + c, c < H, 0.)
    if FP64:
        x, nw, dxn = x.to(tl.float64), nw.to(tl.float64), dxn.to(tl.float64)
    mean, rstd = tl.load(Mean + row, row < N, 0.), tl.load(Rstd + row, row < N, 0.)
    normalized = tl.where(c[None, :] < H, (x - mean[:, None]) * rstd[:, None], 0.)
    scaled = dxn * nw[None, :]
    dx = (scaled - tl.sum(scaled, 1)[:, None] / H
          - normalized * (tl.sum(scaled * normalized, 1)[:, None] / H)) * rstd[:, None]
    tl.store(GX + row[:, None] * H + c[None, :], dx, valid)


class _HeadFn(torch.autograd.Function):
    @staticmethod
    def forward(ctx, x, cond, nw, nb, w1, bias, w2, b2, cw, aw, ab, eps, rows, fp64, dynamic, precision):
        x, cond = x.contiguous(), cond.contiguous()
        n, h = x.shape
        o, a = w2.shape[0], aw.shape[0]
        sizes = n, h, o, a, max(16, tr.next_power_of_2(h)), max(32, tr.next_power_of_2(o)), max(16, tr.next_power_of_2(max(a, 1)))
        out, aux, pre = x.new_empty(n, o), x.new_empty(n, a), torch.empty_like(x)
        dtype = torch.float64 if fp64 else torch.float32
        mean, rstd = x.new_empty(n, dtype=dtype), x.new_empty(n, dtype=dtype)
        _head_forward[(tr.cdiv(n, rows),)](
            x, cond, nw, nb, w1, bias, w2, b2, cw, aw, ab, out, aux, mean, rstd, pre,
            *sizes, eps, rows, fp64, dynamic, precision, num_warps=4, enable_fp_fusion=False,
        )
        ctx.save_for_backward(x, nw, w1, w2, cw, aw, mean, rstd, pre)
        ctx.options = sizes, rows, fp64, dynamic, precision
        ctx.set_materialize_grads(False)
        return out, aux

    @staticmethod
    def backward(ctx, gradient, aux_gradient):
        if torch.is_grad_enabled():
            raise RuntimeError("Frozen heads provide inference VJPs only")
        x, nw, w1, w2, cw, aw, mean, rstd, pre = ctx.saved_tensors
        sizes, rows, fp64, dynamic, precision = ctx.options
        n, h, o, a = sizes[:4]
        gy = x.new_zeros(n, o) if gradient is None else gradient.contiguous()
        ga = x.new_zeros(n, a) if aux_gradient is None else aux_gradient.contiguous()
        gx, gc = torch.empty_like(x), x.new_empty(n, 2)
        _head_backward[(tr.cdiv(n, rows),)](
            x, nw, w1, w2, cw, aw, mean, rstd, pre, gy, ga, gx, gc,
            *sizes, rows, fp64, dynamic, precision, num_warps=4, enable_fp_fusion=False,
        )
        return gx, gc if dynamic else None, *(None for _ in range(14))


class FrozenHead(nn.Module):
    def __init__(self, norm, linear1, linear2, atoms, *, chem=None, dynamic=False,
                 auxiliary=None, precision="tf32x3", statistics="fp32", rows=16):
        super().__init__()
        self.norm = norm
        h = norm.weight.numel()
        if linear1.weight.shape[0] != h or linear2.weight.shape[1] != h:
            raise ValueError("Presto heads require the square hidden layer")
        self.precision, self.statistics, self.rows = precision, statistics, rows
        self.dynamic = bool(dynamic)
        self.dot_precision = dot_precision(precision)
        if statistics not in ("fp32", "fp64"):
            raise ValueError("statistics must be fp32 or fp64")
        with torch.no_grad():
            bias = linear1.bias.detach()[None].expand(atoms, -1).clone()
            if chem is not None:
                wchem = linear1.weight.detach()[:, h:h + chem.shape[1]]
                bias = (chem.double() @ wchem.double().T + bias.double()).to(bias.dtype)
                cw = linear1.weight.detach()[:, -2:].clone()
            else:
                cw = linear1.weight.new_zeros(h, 2)
            if auxiliary is None:
                aw, ab = linear1.weight.new_empty(0, h), bias.new_empty(0)
            else:
                aw, ab = auxiliary
        for name, value in (("w1", linear1.weight.detach()[:, :h]), ("bias", bias),
                            ("w2", linear2.weight), ("b2", linear2.bias), ("condition_weight", cw),
                            ("aux_weight", aw), ("aux_bias", ab)):
            self.register_buffer(name, value.detach().clone().contiguous())
        self.requires_grad_(False)

    def reference(self, x, cond):
        value = x.double() if self.statistics == "fp64" else x
        deviation = value - value.mean(-1, keepdim=True)
        normalized = deviation * torch.rsqrt(deviation.square().mean(-1, keepdim=True) + self.norm.eps)
        normalized = (normalized * self.norm.weight.to(value.dtype) + self.norm.bias.to(value.dtype)).to(x.dtype)
        pre = F.linear(normalized, self.w1) + self.bias
        if self.dynamic:
            pre = pre + F.linear(cond, self.condition_weight)
        out = F.linear(F.silu(pre), self.w2, self.b2)
        aux = F.linear(normalized, self.aux_weight, self.aux_bias)
        return out, aux

    def forward(self, x, cond):
        if x.device.type != "cuda":
            return self.reference(x, cond)
        return _HeadFn.apply(x, cond, self.norm.weight, self.norm.bias, self.w1, self.bias,
                             self.w2, self.b2, self.condition_weight, self.aux_weight, self.aux_bias,
                             float(self.norm.eps), self.rows, self.statistics == "fp64",
                             self.dynamic, self.dot_precision)


@tr.jit
def _spatial_forward(V0, T0, V1, T1, WV, WT, VO, TO,
                      N: tl.constexpr, K0: tl.constexpr, K1: tl.constexpr, O: tl.constexpr,
                      BM: tl.constexpr, BO: tl.constexpr, BK: tl.constexpr, PREC: tl.constexpr):
    nv: tl.constexpr = (3 * N + BM - 1) // BM
    pid = tl.program_id(0)
    tensor = pid >= nv
    local = tl.where(tensor, pid - nv, pid)
    m = tl.where(tensor, 5 * N, 3 * N)
    row = local * BM + tl.arange(0, BM)
    col = tl.program_id(1) * BO + tl.arange(0, BO)
    a0, a1 = tl.where(tensor, T0, V0), tl.where(tensor, T1, V1)
    w, out = tl.where(tensor, WT, WV), tl.where(tensor, TO, VO)
    K: tl.constexpr = K0 + K1
    if K == 8:
        result = tl.full((BM, BO), 0., tl.float32)
        for k in tl.static_range(8):
            x = tl.load(a0 + row * 8 + k, row < m, 0.)
            weight = tl.load(w + col * 8 + k, col < O, 0.)
            result += x[:, None] * weight[None, :]
    else:
        k = tl.arange(0, BK)
        x = tl.load(a0 + row[:, None] * K0 + k[None, :], (row[:, None] < m) & (k[None, :] < K0), 0.)
        if K1 > 0:
            x += tl.load(a1 + row[:, None] * K1 + k[None, :] - K0,
                         (row[:, None] < m) & (k[None, :] >= K0) & (k[None, :] < K), 0.)
        weight = tl.load(w + col[None, :] * K + k[:, None], (k[:, None] < K) & (col[None, :] < O), 0.)
        result = affine_dot(x, weight, PREC)
    tl.store(out + row[:, None] * O + col[None, :], result, (row[:, None] < m) & (col[None, :] < O))


@tr.jit
def _spatial_backward(GV, GT, WV, WT, GV0, GT0, GV1, GT1,
                       N: tl.constexpr, K0: tl.constexpr, K1: tl.constexpr, O: tl.constexpr,
                       BM: tl.constexpr, BO: tl.constexpr, BK: tl.constexpr, PREC: tl.constexpr):
    nv: tl.constexpr = (3 * N + BM - 1) // BM
    pid = tl.program_id(0)
    tensor = pid >= nv
    local = tl.where(tensor, pid - nv, pid)
    m = tl.where(tensor, 5 * N, 3 * N)
    row = local * BM + tl.arange(0, BM)
    col = tl.program_id(1) * BO + tl.arange(0, BO)
    gradient, w = tl.where(tensor, GT, GV), tl.where(tensor, WT, WV)
    g0, g1 = tl.where(tensor, GT0, GV0), tl.where(tensor, GT1, GV1)
    K: tl.constexpr = K0 + K1
    o = tl.arange(0, BK)
    gy = tl.load(gradient + row[:, None] * O + o[None, :], (row[:, None] < m) & (o[None, :] < O), 0.)
    weight = tl.load(w + o[:, None] * K + col[None, :], (o[:, None] < O) & (col[None, :] < K), 0.)
    dx = affine_dot(gy, weight, PREC)
    tl.store(g0 + row[:, None] * K0 + col[None, :], dx, (row[:, None] < m) & (col[None, :] < K0))
    if K1 > 0:
        tl.store(g1 + row[:, None] * K1 + col[None, :] - K0, dx,
                 (row[:, None] < m) & (col[None, :] >= K0) & (col[None, :] < K))


class SpatialProjectionFn(torch.autograd.Function):
    @staticmethod
    def forward(ctx, v0, t0, v1, t1, wv, wt, precision):
        v0, t0 = v0.contiguous(), t0.contiguous()
        n, k0, o = len(v0), v0.shape[-1], wv.shape[0]
        split = v1 is not None
        if split != (t1 is not None):
            raise ValueError("Both vector and tensor aggregate inputs are required")
        k1 = v1.shape[-1] if split else 0
        v1, t1 = (v1.contiguous(), t1.contiguous()) if split else (v0, t0)
        if tuple(wv.shape) != (o, k0 + k1) or tuple(wt.shape) != tuple(wv.shape):
            raise ValueError("Spatial weights and source widths differ")
        vo, to = v0.new_empty(n, 3, o), v0.new_empty(n, 5, o)
        bm, bo = 64, 16 if o <= 16 else 32
        _spatial_forward[(tr.cdiv(3 * n, bm) + tr.cdiv(5 * n, bm), tr.cdiv(o, bo))](
            v0, t0, v1, t1, wv, wt, vo, to, n, k0, k1, o, bm, bo,
            max(16, tr.next_power_of_2(k0 + k1)), precision, num_warps=4, enable_fp_fusion=True)
        ctx.save_for_backward(wv, wt)
        ctx.options = n, k0, k1, o, precision
        ctx.set_materialize_grads(False)
        return vo, to

    @staticmethod
    def backward(ctx, gv, gt):
        if torch.is_grad_enabled():
            raise RuntimeError("Spatial projections supply inference VJPs only")
        wv, wt = ctx.saved_tensors
        n, k0, k1, o, precision = ctx.options
        gv = wv.new_zeros(n, 3, o) if gv is None else gv.contiguous()
        gt = wv.new_zeros(n, 5, o) if gt is None else gt.contiguous()
        gv0, gt0 = wv.new_empty(n, 3, k0), wv.new_empty(n, 5, k0)
        gv1, gt1 = (wv.new_empty(n, 3, k1), wv.new_empty(n, 5, k1)) if k1 else (gv0, gt0)
        bm, bo = 32, max(16, tr.next_power_of_2(k0 + k1))
        _spatial_backward[(tr.cdiv(3 * n, bm) + tr.cdiv(5 * n, bm), 1)](
            gv, gt, wv, wt, gv0, gt0, gv1, gt1, n, k0, k1, o, bm, bo,
            max(16, tr.next_power_of_2(o)), precision, num_warps=4, enable_fp_fusion=True)
        return gv0, gt0, gv1 if k1 else None, gt1 if k1 else None, None, None, None


def spatial_projection(v0, t0, v1, t1, wv, wt, *, precision="tf32x3"):
    if v0.device.type != "cuda":
        v = v0 if v1 is None else torch.cat((v0, v1), -1)
        t = t0 if t1 is None else torch.cat((t0, t1), -1)
        return F.linear(v, wv), F.linear(t, wt)
    return SpatialProjectionFn.apply(v0, t0, v1, t1, wv, wt, dot_precision(precision))


@tr.jit
def _feature_asinh(x, FAST: tl.constexpr):
    if FAST:
        return asinh_fp32(x)
    else:
        return libdevice.asinh(x)


def features_reference(scalar, vu, vv, tu, tv, degree, norm, *, smooth=False, wide=True, typical_degree=20.):
    """Differentiable CPU oracle; accepts double inputs for finite differences."""
    v, t = (vv.double(), tv.double()) if wide else (vv, tv)
    v2, t2 = v.square().sum(1), t.square().sum(1)
    vunit = (v * torch.rsqrt(1. + v2)[:, None]).to(vv.dtype)
    tunit = (t * torch.rsqrt(1. + t2)[:, None]).to(tv.dtype)
    vt, tt = _channel_tensor_vector(tunit, vunit), _channel_tensor_square(tunit)
    magnitude = smooth_norm if smooth else legacy_norm
    # Frozen eager models normalize internally in FP64.
    x = scalar.double() if wide else scalar
    mean = x.mean(-1, keepdim=True)
    deviation = x - mean
    normalized = deviation * torch.rsqrt(deviation.square().mean(-1, keepdim=True) + norm.eps)
    normalized = (normalized * norm.weight.to(x.dtype) + norm.bias.to(x.dtype)).to(scalar.dtype)
    coord = torch.stack((torch.log1p(degree / typical_degree), degree / (degree + typical_degree)), -1)
    out = torch.cat((normalized, magnitude(v2).to(scalar.dtype), magnitude(t2).to(scalar.dtype),
                     (tt * tunit).sum(1), (vunit * vt).sum(1), vt.square().sum(1), coord), -1)
    dots = torch.cat((torch.asinh((vu * v).sum(1)).to(scalar.dtype),
                      torch.asinh((tu * t).sum(1)).to(scalar.dtype)), -1)
    return out, dots


@tr.jit
def _next_features_forward(X, W, B, VU, VV, TU, TV, Degree, Out, Dots, Mean, Rstd,
                      N, S: tl.constexpr, T: tl.constexpr, EPS: tl.constexpr, HIGHER: tl.constexpr, FP64: tl.constexpr, SMOOTH: tl.constexpr, TYPICAL: tl.constexpr,
                      VUS0: tl.constexpr, VUS1: tl.constexpr, VUS2: tl.constexpr,
                      VVS0: tl.constexpr, VVS1: tl.constexpr, VVS2: tl.constexpr,
                      TUS0: tl.constexpr, TUS1: tl.constexpr, TUS2: tl.constexpr,
                      TVS0: tl.constexpr, TVS1: tl.constexpr, TVS2: tl.constexpr,
                      BM: tl.constexpr, BC: tl.constexpr, FAST: tl.constexpr = False):
    row = tl.program_id(0) * BM + tl.arange(0, BM)
    ch = tl.arange(0, BC)
    valid_s = (row[:, None] < N) & (ch[None, :] < S)
    valid_t = (row[:, None] < N) & (ch[None, :] < T)
    x = tl.load(X + row[:, None] * S + ch[None, :], valid_s, 0.)
    weight, bias = tl.load(W + ch, ch < S, 0.), tl.load(B + ch, ch < S, 0.)
    if FP64:
        x = x.to(tl.float64)
        weight = weight.to(tl.float64)
        bias = bias.to(tl.float64)
    mean = tl.sum(x, 1) / S
    deviation = tl.where(ch[None, :] < S, x - mean[:, None], 0.)
    rstd = tl.rsqrt(tl.sum(deviation * deviation, 1) / S + EPS)
    normalized = deviation * rstd[:, None] * weight[None, :] + bias[None, :]
    WIDTH: tl.constexpr = S + (5 if HIGHER else 2) * T + 2
    base = row[:, None] * WIDTH + ch[None, :]
    tl.store(Out + base, normalized, valid_s)
    tl.store(Mean + row, mean, row < N)
    tl.store(Rstd + row, rstd, row < N)
    ux, uy, uz = _load_vector(VU, row, ch, N, T, VUS0, VUS1, VUS2)
    vx, vy, vz = _load_vector(VV, row, ch, N, T, VVS0, VVS1, VVS2)
    u0, u1, u2, u3, u4 = _load_tensor(TU, row, ch, N, T, TUS0, TUS1, TUS2)
    t0, t1, t2, t3, t4 = _load_tensor(TV, row, ch, N, T, TVS0, TVS1, TVS2)
    v2 = vx * vx + vy * vy + vz * vz
    t2norm = t0 * t0 + t1 * t1 + t2 * t2 + t3 * t3 + t4 * t4
    if SMOOTH:
        vn = v2 / (1. + tl.sqrt(1. + v2))
        tn = t2norm / (1. + tl.sqrt(1. + t2norm))
    else:
        vn, tn = tl.sqrt(v2 + 1.e-8), tl.sqrt(t2norm + 1.e-8)
    tl.store(Out + base + S, _feature_asinh(vn, FAST), valid_t)
    tl.store(Out + base + S + T, _feature_asinh(tn, FAST), valid_t)
    degree = tl.load(Degree + row, row < N, 0.)
    tl.store(Out + row * WIDTH + WIDTH - 2, libdevice.log1p(degree / TYPICAL), row < N)
    tl.store(Out + row * WIDTH + WIDTH - 1, degree / (degree + TYPICAL), row < N)
    dot_base = row[:, None] * 2 * T + ch[None, :]
    tl.store(Dots + dot_base, _feature_asinh(ux * vx + uy * vy + uz * vz, FAST), valid_t)
    tl.store(Dots + dot_base + T, _feature_asinh(u0 * t0 + u1 * t1 + u2 * t2 + u3 * t3 + u4 * t4, FAST), valid_t)
    if HIGHER:
        vr, trstd = tl.rsqrt(1. + v2), tl.rsqrt(1. + t2norm)
        x, y, z = vx * vr, vy * vr, vz * vr
        a, b, c, d, e = t0 * trstd, t1 * trstd, t2 * trstd, t3 * trstd, t4 * trstd
        tx, ty, tz = _matvec(a, b, c, d, e, x, y, z)
        q0, q1, q2, q3, q4 = _square_order2(a, b, c, d, e)
        tl.store(Out + base + S + 2 * T, q0 * a + q1 * b + q2 * c + q3 * d + q4 * e, valid_t)
        tl.store(Out + base + S + 3 * T, x * tx + y * ty + z * tz, valid_t)
        tl.store(Out + base + S + 4 * T, tx * tx + ty * ty + tz * tz, valid_t)


@tr.jit
def _next_features_backward(X, W, VU, VV, TU, TV, Degree, Features, Mean, Rstd, GOut, GDots,
                       DX, DVU, DVV, DTU, DTV, DDegree, N, S: tl.constexpr, T: tl.constexpr, HIGHER: tl.constexpr, FP64: tl.constexpr, SMOOTH: tl.constexpr, TYPICAL: tl.constexpr,
                       VUS0: tl.constexpr, VUS1: tl.constexpr, VUS2: tl.constexpr,
                       VVS0: tl.constexpr, VVS1: tl.constexpr, VVS2: tl.constexpr,
                       TUS0: tl.constexpr, TUS1: tl.constexpr, TUS2: tl.constexpr,
                       TVS0: tl.constexpr, TVS1: tl.constexpr, TVS2: tl.constexpr,
                       BM: tl.constexpr, BC: tl.constexpr):
    row = tl.program_id(0) * BM + tl.arange(0, BM)
    ch = tl.arange(0, BC)
    valid_s = (row[:, None] < N) & (ch[None, :] < S)
    valid_t = (row[:, None] < N) & (ch[None, :] < T)
    x = tl.load(X + row[:, None] * S + ch[None, :], valid_s, 0.)
    WIDTH: tl.constexpr = S + (5 if HIGHER else 2) * T + 2
    base = row[:, None] * WIDTH + ch[None, :]
    weight = tl.load(W + ch, ch < S, 0.)
    gradient = tl.load(GOut + base, valid_s, 0.)
    if FP64:
        x = x.to(tl.float64)
        weight = weight.to(tl.float64)
        gradient = gradient.to(tl.float64)
    mean, rstd = tl.load(Mean + row, row < N, 0.), tl.load(Rstd + row, row < N, 0.)
    norm = tl.where(ch[None, :] < S, (x - mean[:, None]) * rstd[:, None], 0.)
    gradient = gradient * weight[None, :]
    avg, projected = tl.sum(gradient, 1) / S, tl.sum(gradient * norm, 1) / S
    dx = (gradient - avg[:, None] - norm * projected[:, None]) * rstd[:, None]
    tl.store(DX + row[:, None] * S + ch[None, :], dx, valid_s)
    ux, uy, uz = _load_vector(VU, row, ch, N, T, VUS0, VUS1, VUS2)
    vx, vy, vz = _load_vector(VV, row, ch, N, T, VVS0, VVS1, VVS2)
    u0, u1, u2, u3, u4 = _load_tensor(TU, row, ch, N, T, TUS0, TUS1, TUS2)
    t0, t1, t2, t3, t4 = _load_tensor(TV, row, ch, N, T, TVS0, TVS1, TVS2)
    v2 = vx * vx + vy * vy + vz * vz
    tnorm2 = t0 * t0 + t1 * t1 + t2 * t2 + t3 * t3 + t4 * t4
    if SMOOTH:
        vrad, trad = tl.sqrt(1. + v2), tl.sqrt(1. + tnorm2)
        vn, tn = v2 / (1. + vrad), tnorm2 / (1. + trad)
        vf, tf = tl.rsqrt(1. + vn * vn) / vrad, tl.rsqrt(1. + tn * tn) / trad
    else:
        vn, tn = tl.sqrt(v2 + 1.e-8), tl.sqrt(tnorm2 + 1.e-8)
        vf, tf = tl.rsqrt(1. + vn * vn) / vn, tl.rsqrt(1. + tn * tn) / tn
    gv = tl.load(GOut + base + S, valid_t, 0.) * vf
    gt = tl.load(GOut + base + S + T, valid_t, 0.) * tf
    degree = tl.load(Degree + row, row < N, 0.)
    gcoord0 = tl.load(GOut + row * WIDTH + WIDTH - 2, row < N, 0.)
    gcoord1 = tl.load(GOut + row * WIDTH + WIDTH - 1, row < N, 0.)
    dd = gcoord0 / (degree + TYPICAL) + gcoord1 * TYPICAL / ((degree + TYPICAL) * (degree + TYPICAL))
    tl.store(DDegree + row, dd, row < N)
    dot_base = row[:, None] * 2 * T + ch[None, :]
    gdv, gdt = tl.load(GDots + dot_base, valid_t, 0.), tl.load(GDots + dot_base + T, valid_t, 0.)
    vd = ux * vx + uy * vy + uz * vz
    td = u0 * t0 + u1 * t1 + u2 * t2 + u3 * t3 + u4 * t4
    gdv, gdt = gdv * tl.rsqrt(1. + vd * vd), gdt * tl.rsqrt(1. + td * td)
    dvx, dvy, dvz = gv * vx + gdv * ux, gv * vy + gdv * uy, gv * vz + gdv * uz
    dt0, dt1, dt2, dt3, dt4 = (gt * t0 + gdt * u0, gt * t1 + gdt * u1, gt * t2 + gdt * u2, gt * t3 + gdt * u3, gt * t4 + gdt * u4)
    if HIGHER:
        vr = tl.rsqrt(1. + vx * vx + vy * vy + vz * vz)
        trstd = tl.rsqrt(1. + t0 * t0 + t1 * t1 + t2 * t2 + t3 * t3 + t4 * t4)
        x, y, z = vx * vr, vy * vr, vz * vr
        a, b, c, d, e = t0 * trstd, t1 * trstd, t2 * trstd, t3 * trstd, t4 * trstd
        tx, ty, tz = _matvec(a, b, c, d, e, x, y, z)
        ttx, tty, ttz = _matvec(a, b, c, d, e, tx, ty, tz)
        q0, q1, q2, q3, q4 = _square_order2(a, b, c, d, e)
        vv0, vv1, vv2, vv3, vv4 = _q(x, y, z)
        tv0, tv1, tv2, tv3, tv4 = _stv(tx, ty, tz, x, y, z)
        g3 = tl.load(GOut + base + S + 2 * T, valid_t, 0.)
        gvt = tl.load(GOut + base + S + 3 * T, valid_t, 0.)
        gtt = tl.load(GOut + base + S + 4 * T, valid_t, 0.)
        gx, gy, gz = 2 * (gvt * tx + gtt * ttx), 2 * (gvt * ty + gtt * tty), 2 * (gvt * tz + gtt * ttz)
        ga, gb, gc, gd, ge = (3 * g3 * q0 + gvt * vv0 + 2 * gtt * tv0, 3 * g3 * q1 + gvt * vv1 + 2 * gtt * tv1,
                              3 * g3 * q2 + gvt * vv2 + 2 * gtt * tv2, 3 * g3 * q3 + gvt * vv3 + 2 * gtt * tv3,
                              3 * g3 * q4 + gvt * vv4 + 2 * gtt * tv4)
        vp, tp = gx * x + gy * y + gz * z, ga * a + gb * b + gc * c + gd * d + ge * e
        dvx, dvy, dvz = dvx + (gx - vp * x) * vr, dvy + (gy - vp * y) * vr, dvz + (gz - vp * z) * vr
        dt0, dt1, dt2, dt3, dt4 = (dt0 + (ga - tp * a) * trstd, dt1 + (gb - tp * b) * trstd, dt2 + (gc - tp * c) * trstd,
                                   dt3 + (gd - tp * d) * trstd, dt4 + (ge - tp * e) * trstd)
    vbase, tbase = row[:, None] * 3 * T + ch[None, :], row[:, None] * 5 * T + ch[None, :]
    tl.store(DVU + vbase, gdv * vx, valid_t)
    tl.store(DVU + vbase + T, gdv * vy, valid_t)
    tl.store(DVU + vbase + 2 * T, gdv * vz, valid_t)
    tl.store(DVV + vbase, dvx, valid_t)
    tl.store(DVV + vbase + T, dvy, valid_t)
    tl.store(DVV + vbase + 2 * T, dvz, valid_t)
    tl.store(DTU + tbase, gdt * t0, valid_t)
    tl.store(DTU + tbase + T, gdt * t1, valid_t)
    tl.store(DTU + tbase + 2 * T, gdt * t2, valid_t)
    tl.store(DTU + tbase + 3 * T, gdt * t3, valid_t)
    tl.store(DTU + tbase + 4 * T, gdt * t4, valid_t)
    tl.store(DTV + tbase, dt0, valid_t)
    tl.store(DTV + tbase + T, dt1, valid_t)
    tl.store(DTV + tbase + 2 * T, dt2, valid_t)
    tl.store(DTV + tbase + 3 * T, dt3, valid_t)
    tl.store(DTV + tbase + 4 * T, dt4, valid_t)


class _NextFeatures(torch.autograd.Function):
    @staticmethod
    def forward(ctx, scalar, vu, vv, tu, tv, degree, weight, bias, epsilon, atom_tile, fp64, smooth, typical, fast_math=False):
        scalar = scalar.contiguous()
        n, s = scalar.shape
        t = vu.shape[-1]
        features, dots = scalar.new_empty(n, s + 5 * t + 2), scalar.new_empty(n, 2 * t)
        stats_dtype = torch.float64 if fp64 else torch.float32
        mean, rstd = scalar.new_empty(n, dtype=stats_dtype), scalar.new_empty(n, dtype=stats_dtype)
        strides = tuple(stride for value in (vu, vv, tu, tv) for stride in value.stride())
        _next_features_forward[(tr.cdiv(n, atom_tile),)](
            scalar, weight, bias, vu, vv, tu, tv, degree, features, dots, mean, rstd,
            n, s, t, epsilon, True, fp64, smooth, typical, *strides,
            atom_tile, tr.next_power_of_2(max(s, t)), fast_math, num_warps=4, enable_fp_fusion=True,
        )
        ctx.save_for_backward(scalar, vu, vv, tu, tv, degree, weight, features, mean, rstd)
        ctx.options = atom_tile, fp64, smooth, typical, strides
        ctx.set_materialize_grads(False)
        return features, dots

    @staticmethod
    def backward(ctx, gradient, dot_gradient):
        if torch.is_grad_enabled():
            raise RuntimeError("Frozen local features supply inference VJPs only")
        scalar, vu, vv, tu, tv, degree, weight, features, mean, rstd = ctx.saved_tensors
        atom_tile, fp64, smooth, typical, strides = ctx.options
        n, s = scalar.shape
        t = vu.shape[-1]
        gradient = torch.zeros_like(features) if gradient is None else gradient.contiguous()
        dot_gradient = scalar.new_zeros(n, 2 * t) if dot_gradient is None else dot_gradient.contiguous()
        outputs = tuple(x.new_empty(x.shape) for x in (scalar, vu, vv, tu, tv, degree))
        _next_features_backward[(tr.cdiv(n, atom_tile),)](
            scalar, weight, vu, vv, tu, tv, degree, features, mean, rstd, gradient, dot_gradient,
            *outputs, n, s, t, True, fp64, smooth, typical, *strides,
            atom_tile, tr.next_power_of_2(max(s, t)), num_warps=4, enable_fp_fusion=True,
        )
        return (*outputs, *(None for _ in range(len(ctx.needs_input_grad) - 6)))


def local_features(scalar, vu, vv, tu, tv, degree, norm, *, smooth=False,
                   statistics="fp32", typical_degree=20., atom_tile=8, fast_math=False):
    if scalar.device.type != "cuda":
        return features_reference(scalar, vu, vv, tu, tv, degree, norm, smooth=smooth,
                                  wide=statistics == "fp64", typical_degree=typical_degree)
    if norm.weight.requires_grad or norm.bias.requires_grad:
        raise ValueError("Freeze affine normalization before inference")
    if statistics not in ("fp32", "fp64"):
        raise ValueError("statistics must be fp32 or fp64")
    return _NextFeatures.apply(scalar, vu, vv, tu, tv, degree, norm.weight, norm.bias,
                               float(norm.eps), atom_tile, statistics == "fp64", smooth,
                               float(typical_degree), fast_math)


@tr.jit
def _lean_head_forward(X,NW,NB,W,Bias,S,R,Mean,Rstd,
    N:tl.constexpr,H:tl.constexpr,O:tl.constexpr,A:tl.constexpr,BH:tl.constexpr,BO:tl.constexpr,
    EPS:tl.constexpr,BM:tl.constexpr,PREC:tl.constexpr):
    row=tl.program_id(0)*BM+tl.arange(0,BM)
    h=tl.arange(0,BH);o=tl.arange(0,BO)
    x=tl.load(X+row[:,None]*H+h[None,:],(row[:,None]<N)&(h[None,:]<H),0.)
    mean=tl.sum(x,1)/H
    dev=tl.where(h[None,:]<H,x-mean[:,None],0.)
    rstd=tl.rsqrt(tl.sum(dev*dev,1)/H+EPS)
    nw=tl.load(NW+h,h<H,0.);nb=tl.load(NB+h,h<H,0.)
    normalized=dev*rstd[:,None]*nw[None,:]+nb[None,:]
    w=tl.load(W+o[None,:]*H+h[:,None],(o[None,:]<O+A)&(h[:,None]<H),0.)
    y=affine_dot(normalized,w,PREC)+tl.load(Bias+o,o<O+A,0.)[None,:]
    tl.store(S+row[:,None]*O+o[None,:],y,(row[:,None]<N)&(o[None,:]<O))
    tl.store(R+row[:,None]*A+o[None,:]-O,y,(row[:,None]<N)&(o[None,:]>=O)&(o[None,:]<O+A))
    tl.store(Mean+row,mean,row<N);tl.store(Rstd+row,rstd,row<N)


@tr.jit
def _lean_head_backward(X,NW,W,Mean,Rstd,GS,GR,GX,
    N:tl.constexpr,H:tl.constexpr,O:tl.constexpr,A:tl.constexpr,BH:tl.constexpr,BO:tl.constexpr,
    BM:tl.constexpr,PREC:tl.constexpr):
    row=tl.program_id(0)*BM+tl.arange(0,BM)
    h=tl.arange(0,BH);o=tl.arange(0,BO)
    gs=tl.load(GS+row[:,None]*O+o[None,:],(row[:,None]<N)&(o[None,:]<O),0.)
    gr=tl.load(GR+row[:,None]*A+o[None,:]-O,(row[:,None]<N)&(o[None,:]>=O)&(o[None,:]<O+A),0.)
    gy=gs+gr
    w=tl.load(W+o[:,None]*H+h[None,:],(o[:,None]<O+A)&(h[None,:]<H),0.)
    gnorm=affine_dot(gy,w,PREC)
    x=tl.load(X+row[:,None]*H+h[None,:],(row[:,None]<N)&(h[None,:]<H),0.)
    mean=tl.load(Mean+row,row<N,0.);rstd=tl.load(Rstd+row,row<N,0.)
    normalized=tl.where(h[None,:]<H,(x-mean[:,None])*rstd[:,None],0.)
    scaled=gnorm*tl.load(NW+h,h<H,0.)[None,:]
    gx=(scaled-tl.sum(scaled,1)[:,None]/H-normalized*tl.sum(scaled*normalized,1)[:,None]/H)*rstd[:,None]
    tl.store(GX+row[:,None]*H+h[None,:],gx,(row[:,None]<N)&(h[None,:]<H))


class _LeanFn(torch.autograd.Function):
    @staticmethod
    def forward(ctx,x,nw,nb,weight,bias,outputs,eps,rows,precision):
        x=x.contiguous();n,h=x.shape;o=outputs;a=weight.shape[0]-o
        sizes=n,h,o,a,max(16,tr.next_power_of_2(h)),max(32,tr.next_power_of_2(o+a))
        s,r=x.new_empty(n,o),x.new_empty(n,a)
        mean,rstd=x.new_empty(n),x.new_empty(n)
        _lean_head_forward[(tr.cdiv(n,rows),)](x,nw,nb,weight,bias,s,r,mean,rstd,*sizes,eps,rows,precision,num_warps=4,enable_fp_fusion=False)
        ctx.save_for_backward(x,nw,weight,mean,rstd)
        ctx.options=sizes,rows,precision
        ctx.set_materialize_grads(False)
        return s,r

    @staticmethod
    def backward(ctx,gs,gr):
        if torch.is_grad_enabled():raise RuntimeError('Frozen inference VJP; use eager candidate for training')
        x,nw,w,mean,rstd=ctx.saved_tensors;sizes,rows,precision=ctx.options
        n,h,o,a=sizes[:4]
        gs=x.new_zeros(n,o) if gs is None else gs.contiguous()
        gr=x.new_zeros(n,a) if gr is None else gr.contiguous()
        gx=torch.empty_like(x)
        _lean_head_backward[(tr.cdiv(n,rows),)](x,nw,w,mean,rstd,gs,gr,gx,*sizes,rows,precision,num_warps=4,enable_fp_fusion=False)
        return gx,*(None for _ in range(8))


class LeanJoinedHead(nn.Module):
    def __init__(self,norm,sender,receiver,*,precision='fp16x3_triton',rows=16):
        super().__init__();self.norm=norm;self.precision=precision;self.rows=rows
        self.outputs=sender.weight.shape[0]
        self.register_buffer('weight',torch.cat((sender.weight.detach(),receiver.weight.detach()),0).contiguous())
        self.register_buffer('bias',torch.cat((sender.bias.detach(),receiver.weight.new_ones(receiver.weight.shape[0])),0).contiguous())
        self.requires_grad_(False)

    def reference(self,x,cond=None):
        mean=x.mean(-1,keepdim=True);deviation=x-mean
        xn=deviation*torch.rsqrt(deviation.square().mean(-1,keepdim=True)+self.norm.eps)
        xn=xn*self.norm.weight.to(x)+self.norm.bias.to(x)
        y=F.linear(xn,self.weight.to(x),self.bias.to(x))
        return y[:,:self.outputs],y[:,self.outputs:]

    def forward(self,x,cond=None):
        if x.device.type!='cuda' or x.dtype==torch.float64:return self.reference(x,cond)
        return _LeanFn.apply(x,self.norm.weight,self.norm.bias,self.weight,self.bias,self.outputs,
                             self.norm.eps,self.rows,dot_precision(self.precision))


@tr.jit
def _tail_scalar_forward(S, U, Dots, WI, Cond, NW, NB, W1, Bias, W2, B2, CW,
                          SO, Energy, Mean, Rstd, Pre,
                          N: tl.constexpr, H: tl.constexpr, T: tl.constexpr,
                          B: tl.constexpr, BM: tl.constexpr, EPS: tl.constexpr,
                          FP64: tl.constexpr, DYNAMIC: tl.constexpr, PREC: tl.constexpr, READOUT: tl.constexpr):
    row, ch = tl.program_id(0) * BM + tl.arange(0, BM), tl.arange(0, B)
    mask = (row[:, None] < N) & (ch[None, :] < H)
    dm = (row[:, None] < N) & (ch[None, :] < 2 * T)
    column = H + ch + tl.where(ch < T, 0, T)
    ud = tl.load(U + row[:, None] * (H + 4 * T) + column[None, :], dm, 0.)
    dot = tl.load(Dots + row[:, None] * 2 * T + ch[None, :], dm, 0.)
    wi = tl.load(WI + ch[None, :] * 2 * T + ch[:, None],
                 (ch[:, None] < 2 * T) & (ch[None, :] < H), 0.)
    residual = affine_dot(ud * dot, wi, PREC)
    scalar = (tl.load(S + row[:, None] * H + ch[None, :], mask, 0.)
              + tl.load(U + row[:, None] * (H + 4 * T) + ch[None, :], mask, 0.)) + residual
    tl.store(SO + row[:, None] * H + ch[None, :], scalar, mask)
    if READOUT:
        nw, nb = tl.load(NW + ch, ch < H, 0.), tl.load(NB + ch, ch < H, 0.)
        if FP64:
            scalar, nw, nb = scalar.to(tl.float64), nw.to(tl.float64), nb.to(tl.float64)
        mean = tl.sum(scalar, 1) / H
        deviation = tl.where(ch[None, :] < H, scalar - mean[:, None], 0.)
        rstd = tl.rsqrt(tl.sum(deviation * deviation, 1) / H + EPS)
        xn = (deviation * rstd[:, None] * nw[None, :] + nb[None, :]).to(tl.float32)
        w1 = tl.load(W1 + ch[None, :] * H + ch[:, None],
                     (ch[:, None] < H) & (ch[None, :] < H), 0.)
        pre = affine_dot(xn, w1, PREC) + tl.load(Bias + row[:, None] * H + ch[None, :], mask, 0.)
        if DYNAMIC:
            q, m = tl.load(Cond + row * 2, row < N, 0.), tl.load(Cond + row * 2 + 1, row < N, 0.)
            pre += q[:, None] * tl.load(CW + ch * 2, ch < H, 0.)[None, :]
            pre += m[:, None] * tl.load(CW + ch * 2 + 1, ch < H, 0.)[None, :]
        hidden = pre / (1. + tl.exp(-pre))
        energy = tl.sum(hidden * tl.load(W2 + ch, ch < H, 0.)[None, :], 1) + tl.load(B2)
        tl.store(Energy + row, energy, row < N)
        tl.store(Mean + row, mean, row < N)
        tl.store(Rstd + row, rstd, row < N)
        tl.store(Pre + row[:, None] * H + ch[None, :], pre, mask)
    else:
        tl.store(Energy + row, 0., row < N)


@tr.jit
def _tail_scalar_backward(SO, U, Dots, WI, NW, W1, W2, CW, Mean, Rstd, Pre,
                           GE, GSO, GS, GU, GD, GCond,
                           N: tl.constexpr, H: tl.constexpr, T: tl.constexpr,
                           B: tl.constexpr, BM: tl.constexpr, FP64: tl.constexpr,
                           DYNAMIC: tl.constexpr, DIRECT: tl.constexpr, TERMINAL: tl.constexpr,
                           PREC: tl.constexpr, READOUT: tl.constexpr):
    row, ch = tl.program_id(0) * BM + tl.arange(0, BM), tl.arange(0, B)
    mask = (row[:, None] < N) & (ch[None, :] < H)
    if READOUT:
        pre = tl.load(Pre + row[:, None] * H + ch[None, :], mask, 0.)
        dh = tl.load(GE + row, row < N, 0.)[:, None] * tl.load(W2 + ch, ch < H, 0.)[None, :]
        sigmoid = 1. / (1. + tl.exp(-pre))
        dp = dh * (sigmoid + pre * sigmoid * (1. - sigmoid))
        w1 = tl.load(W1 + ch[:, None] * H + ch[None, :],
                     (ch[:, None] < H) & (ch[None, :] < H), 0.)
        dxn = affine_dot(dp, w1, PREC)
        if DYNAMIC:
            tl.store(GCond + row * 2, tl.sum(dp * tl.load(CW + ch * 2, ch < H, 0.)[None, :], 1), row < N)
            tl.store(GCond + row * 2 + 1, tl.sum(dp * tl.load(CW + ch * 2 + 1, ch < H, 0.)[None, :], 1), row < N)
        x = tl.load(SO + row[:, None] * H + ch[None, :], mask, 0.)
        nw = tl.load(NW + ch, ch < H, 0.)
        if FP64:
            x, nw, dxn = x.to(tl.float64), nw.to(tl.float64), dxn.to(tl.float64)
        mean, rstd = tl.load(Mean + row, row < N, 0.), tl.load(Rstd + row, row < N, 0.)
        norm = tl.where(ch[None, :] < H, (x - mean[:, None]) * rstd[:, None], 0.)
        scaled = dxn * nw[None, :]
        ds = ((scaled - tl.sum(scaled, 1)[:, None] / H
               - norm * (tl.sum(scaled * norm, 1)[:, None] / H)) * rstd[:, None]).to(tl.float32)
    else:
        ds = tl.full((BM, B), 0., tl.float32)
    if DIRECT:
        ds += tl.load(GSO + row[:, None] * H + ch[None, :], mask, 0.)
    tl.store(GS + row[:, None] * H + ch[None, :], ds, mask)
    tl.store(GU + row[:, None] * (H + 4 * T) + ch[None, :], ds, mask)
    wi = tl.load(WI + ch[:, None] * 2 * T + ch[None, :],
                 (ch[:, None] < H) & (ch[None, :] < 2 * T), 0.)
    gd = affine_dot(ds, wi, PREC)
    dm = (row[:, None] < N) & (ch[None, :] < 2 * T)
    column = H + ch + tl.where(ch < T, 0, T)
    ud = tl.load(U + row[:, None] * (H + 4 * T) + column[None, :], dm, 0.)
    dot = tl.load(Dots + row[:, None] * 2 * T + ch[None, :], dm, 0.)
    tl.store(GU + row[:, None] * (H + 4 * T) + column[None, :], gd * dot, dm)
    tl.store(GD + row[:, None] * 2 * T + ch[None, :], gd * ud, dm)
    if TERMINAL:
        for offset in tl.static_range(1, 4, 2):
            tl.store(GU + row[:, None] * (H + 4 * T) + H + offset * T + ch[None, :],
                     0., (row[:, None] < N) & (ch[None, :] < T))


@tr.jit
def _tail_spatial_forward(V, T0, VU, VV, TU, U, AV, AT, VO, TO,
                           N: tl.constexpr, H: tl.constexpr, T: tl.constexpr,
                           VS0: tl.constexpr, VS1: tl.constexpr, VS2: tl.constexpr, TS0: tl.constexpr, TS1: tl.constexpr, TS2: tl.constexpr, US0: tl.constexpr, US1: tl.constexpr, US2: tl.constexpr,
                           WS0: tl.constexpr, WS1: tl.constexpr, WS2: tl.constexpr, XS0: tl.constexpr, XS1: tl.constexpr, XS2: tl.constexpr, BM: tl.constexpr, B: tl.constexpr):
    row, ch = tl.program_id(0) * BM + tl.arange(0, BM), tl.arange(0, B)
    mask = (row[:, None] < N) & (ch[None, :] < T)
    ux, uy, uz = _load_vector(VU, row, ch, N, T, US0, US1, US2)
    x, y, z = _load_vector(VV, row, ch, N, T, WS0, WS1, WS2)
    a, b, c, d, e = _load_tensor(TU, row, ch, N, T, XS0, XS1, XS2)
    rs = tl.rsqrt(1. + x * x + y * y + z * z)
    x, y, z = x * rs, y * rs, z * rs
    vx, vy, vz = _load_vector(V, row, ch, N, T, VS0, VS1, VS2)
    t0, t1, t2, t3, t4 = _load_tensor(T0, row, ch, N, T, TS0, TS1, TS2)
    av = libdevice.tanh(tl.load(AV + ch, ch < T, 0.))[None, :]
    at = libdevice.tanh(tl.load(AT + ch, ch < T, 0.))[None, :]
    gv = libdevice.tanh(tl.load(U + row[:, None] * (H + 4 * T) + H + T + ch[None, :], mask, 0.))
    gt = libdevice.tanh(tl.load(U + row[:, None] * (H + 4 * T) + H + 3 * T + ch[None, :], mask, 0.))
    cx, cy, cz = _matvec(a, b, c, d, e, x, y, z)
    q0, q1, q2, q3, q4 = _stv(ux, uy, uz, x, y, z)
    vb, tb = row[:, None] * 3 * T + ch[None, :], row[:, None] * 5 * T + ch[None, :]
    tl.store(VO + vb, vx + gv * (ux + av * cx), mask)
    tl.store(VO + vb + T, vy + gv * (uy + av * cy), mask)
    tl.store(VO + vb + 2 * T, vz + gv * (uz + av * cz), mask)
    tl.store(TO + tb, t0 + gt * (a + at * q0), mask)
    tl.store(TO + tb + T, t1 + gt * (b + at * q1), mask)
    tl.store(TO + tb + 2 * T, t2 + gt * (c + at * q2), mask)
    tl.store(TO + tb + 3 * T, t3 + gt * (d + at * q3), mask)
    tl.store(TO + tb + 4 * T, t4 + gt * (e + at * q4), mask)


@tr.jit
def _tail_spatial_backward(VU, VV, TU, U, AV, AT, GV, GT, GU, GVU, GVV, GTU,
                            N: tl.constexpr, H: tl.constexpr, T: tl.constexpr,
                            US0: tl.constexpr, US1: tl.constexpr, US2: tl.constexpr, WS0: tl.constexpr, WS1: tl.constexpr, WS2: tl.constexpr, XS0: tl.constexpr, XS1: tl.constexpr, XS2: tl.constexpr,
                            BM: tl.constexpr, B: tl.constexpr):
    row, ch = tl.program_id(0) * BM + tl.arange(0, BM), tl.arange(0, B)
    mask = (row[:, None] < N) & (ch[None, :] < T)
    ux, uy, uz = _load_vector(VU, row, ch, N, T, US0, US1, US2)
    x, y, z = _load_vector(VV, row, ch, N, T, WS0, WS1, WS2)
    a, b, c, d, e = _load_tensor(TU, row, ch, N, T, XS0, XS1, XS2)
    rs = tl.rsqrt(1. + x * x + y * y + z * z)
    x, y, z = x * rs, y * rs, z * rs
    gx, gy, gz = _load_vector(GV, row, ch, N, T, 3 * T, T, 1)
    g0, g1, g2, g3, g4 = _load_tensor(GT, row, ch, N, T, 5 * T, T, 1)
    av = libdevice.tanh(tl.load(AV + ch, ch < T, 0.))[None, :]
    at = libdevice.tanh(tl.load(AT + ch, ch < T, 0.))[None, :]
    gv = libdevice.tanh(tl.load(U + row[:, None] * (H + 4 * T) + H + T + ch[None, :], mask, 0.))
    gt = libdevice.tanh(tl.load(U + row[:, None] * (H + 4 * T) + H + 3 * T + ch[None, :], mask, 0.))
    cx, cy, cz = _matvec(a, b, c, d, e, x, y, z)
    q0, q1, q2, q3, q4 = _stv(ux, uy, uz, x, y, z)
    duv = (gx * (ux + av * cx) + gy * (uy + av * cy) + gz * (uz + av * cz)) * (1. - gv * gv)
    dut = (g0 * (a + at * q0) + g1 * (b + at * q1) + g2 * (c + at * q2)
           + g3 * (d + at * q3) + g4 * (e + at * q4)) * (1. - gt * gt)
    tl.store(GU + row[:, None] * (H + 4 * T) + H + T + ch[None, :], duv, mask)
    tl.store(GU + row[:, None] * (H + 4 * T) + H + 3 * T + ch[None, :], dut, mask)
    vx, vy, vz = _matvec(g0, g1, g2, g3, g4, x, y, z)
    t0, t1, t2, t3, t4 = _stv(gx, gy, gz, x, y, z)
    dx, dy, dz = _matvec(a, b, c, d, e, gx, gy, gz)
    ex, ey, ez = _matvec(g0, g1, g2, g3, g4, ux, uy, uz)
    dx, dy, dz = gv * av * dx + gt * at * ex, gv * av * dy + gt * at * ey, gv * av * dz + gt * at * ez
    projection = dx * x + dy * y + dz * z
    vb, tb = row[:, None] * 3 * T + ch[None, :], row[:, None] * 5 * T + ch[None, :]
    tl.store(GVU + vb, gv * gx + gt * at * vx, mask)
    tl.store(GVU + vb + T, gv * gy + gt * at * vy, mask)
    tl.store(GVU + vb + 2 * T, gv * gz + gt * at * vz, mask)
    tl.store(GVV + vb, (dx - projection * x) * rs, mask)
    tl.store(GVV + vb + T, (dy - projection * y) * rs, mask)
    tl.store(GVV + vb + 2 * T, (dz - projection * z) * rs, mask)
    tl.store(GTU + tb, gt * g0 + gv * av * t0, mask)
    tl.store(GTU + tb + T, gt * g1 + gv * av * t1, mask)
    tl.store(GTU + tb + 2 * T, gt * g2 + gv * av * t2, mask)
    tl.store(GTU + tb + 3 * T, gt * g3 + gv * av * t3, mask)
    tl.store(GTU + tb + 4 * T, gt * g4 + gv * av * t4, mask)


class LeanNodeTailFn(torch.autograd.Function):
    @staticmethod
    def forward(ctx, scalar, update, dots, vector, tensor, vu, vv, tu, wi, av, at, allocation,
                nw, nb, w1, bias, w2, b2, cw, eps, fp64, dynamic, precision, terminal, rows, readout_enabled):
        n, h = scalar.shape
        t = vu.shape[-1]
        so, vo, to = torch.empty_like(scalar), scalar.new_empty(n, 3, t), scalar.new_empty(n, 5, t)
        energy = scalar.new_empty(n)
        pre = torch.empty_like(scalar) if readout_enabled else scalar
        dtype = torch.float64 if fp64 else torch.float32
        mean, rstd = ((scalar.new_empty(n, dtype=dtype), scalar.new_empty(n, dtype=dtype)) if readout_enabled else (energy, energy))
        b = max(16, tr.next_power_of_2(max(h, 2 * t)))
        _tail_scalar_forward[(tr.cdiv(n, rows),)](
            scalar, update, dots, wi, allocation, nw, nb, w1, bias, w2, b2, cw,
            so, energy, mean, rstd, pre, n, h, t, b, rows, eps, fp64, dynamic, precision, readout_enabled,
            num_warps=4, enable_fp_fusion=False)
        strides = tuple(v for x in (vector, tensor, vu, vv, tu) for v in x.stride())
        if not terminal:
            _tail_spatial_forward[(tr.cdiv(n, 8),)](
                vector, tensor, vu, vv, tu, update, av, at, vo, to,
                n, h, t, *strides, 8, tr.next_power_of_2(t), num_warps=4, enable_fp_fusion=True)
        ctx.save_for_backward(so, update, dots, vu, vv, tu, wi, av, at, nw, w1, w2, cw, pre, mean, rstd)
        ctx.options = n, h, t, b, rows, fp64, dynamic, precision, terminal, strides, readout_enabled
        ctx.set_materialize_grads(False)
        return so, vo, to, energy

    @staticmethod
    def backward(ctx, gso, gvo, gto, ge):
        if torch.is_grad_enabled():
            raise RuntimeError("Fused node tails supply inference VJPs only")
        so, update, dots, vu, vv, tu, wi, av, at, nw, w1, w2, cw, pre, mean, rstd = ctx.saved_tensors
        n, h, t, b, rows, fp64, dynamic, precision, terminal, strides, readout_enabled = ctx.options
        spatial = not terminal and (gvo is not None or gto is not None)
        ge = (so.new_zeros(n) if readout_enabled else so) if ge is None else ge.contiguous()
        direct = gso is not None
        gso = so if gso is None else gso.contiguous()
        gs, gu, gd = torch.empty_like(so), torch.empty_like(update), torch.empty_like(dots)
        gc = so.new_empty(n, 2) if dynamic else so
        _tail_scalar_backward[(tr.cdiv(n, rows),)](
            so, update, dots, wi, nw, w1, w2, cw, mean, rstd, pre, ge, gso, gs, gu, gd, gc,
            n, h, t, b, rows, fp64, dynamic, direct, not spatial, precision, readout_enabled, num_warps=4, enable_fp_fusion=False)
        if spatial:
            gvo = so.new_zeros(n, 3, t) if gvo is None else gvo.contiguous()
            gto = so.new_zeros(n, 5, t) if gto is None else gto.contiguous()
            gvu, gvv, gtu = so.new_empty(n, 3, t), so.new_empty(n, 3, t), so.new_empty(n, 5, t)
            _tail_spatial_backward[(tr.cdiv(n, 8),)](
                vu, vv, tu, update, av, at, gvo, gto, gu, gvu, gvv, gtu,
                n, h, t, *strides[6:], 8, tr.next_power_of_2(t), num_warps=4, enable_fp_fusion=True)
        else:
            gvo, gto, gvu, gvv, gtu = None, None, None, None, None
        return (gs, gu, gd, gvo, gto, gvu, gvv, gtu, None, None, None,
                gc if dynamic and readout_enabled else None, *(None for _ in range(14)))


def node_tail(scalar, update, dots, vector, tensor, vu, vv, tu, block, readout, allocation, *, terminal=False, readout_enabled=True):
    if scalar.device.type != "cuda":
        us, uvd, uv, utd, ut = update.split((block.hidden,) + (block.tensor_hidden,) * 4, -1)
        vd, td = dots.chunk(2, -1)
        scalar = scalar + us + block.invariant_out(torch.cat((uvd * vd, utd * td), -1))
        energy = readout(scalar, allocation)[0].squeeze(-1) if readout_enabled else scalar.new_zeros(len(scalar))
        if not terminal:
            unit = vv * torch.rsqrt(1. + vv.square().sum(1))[:, None]
            vc, tc = _channel_tensor_vector(tu, unit), _channel_vector_tensor(vu, unit)
            vector = vector + torch.tanh(uv)[:, None] * (vu + torch.tanh(block.vector_tensor_gain)[None, None] * vc)
            tensor = tensor + torch.tanh(ut)[:, None] * (tu + torch.tanh(block.vector_vector_gain)[None, None] * tc)
        return scalar, vector, tensor, energy
    return LeanNodeTailFn.apply(scalar, update, dots, vector, tensor, vu, vv, tu,
                             block.invariant_out.weight, block.vector_tensor_gain, block.vector_vector_gain,
                             allocation, readout.norm.weight, readout.norm.bias, readout.w1, readout.bias,
                             readout.w2, readout.b2, readout.condition_weight, float(readout.norm.eps),
                             readout.statistics == "fp64", readout.dynamic, readout.dot_precision,
                             bool(terminal), readout.rows, bool(readout_enabled))
