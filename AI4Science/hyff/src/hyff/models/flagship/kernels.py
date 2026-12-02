"""First-order equivariant operators used by the fixed H20 flagship potential."""
from __future__ import annotations

import functools
import hashlib
import importlib.util
import math
import os
import tempfile
from typing import Sequence

import torch
from torch.autograd.function import once_differentiable
import triton
import triton.language as tl

from hyff.models import edge_kernels, so3
from .so2 import (_add_gather2_silu_bwd1_kernel, _add_gather2_silu_fwd_kernel,
                  _so2_pack_mod_bwd1_kernel, _so2_pack_mod_fwd_kernel, _so2_unpack_bias_env_fwd_kernel)
from .wigner import _kept_sh_m2_bwd1_kernel, _kept_sh_m2_fwd_kernel
from .mesh import bind_periodic_mesh

_EDGE_INFER_MODS = {}


def _infer_once_differentiable(fn):
    """Wrap `@once_differentiable` and fail loudly if called with `create_graph=True`."""
    wrapped = once_differentiable(fn)

    @functools.wraps(fn)
    def _checked(ctx, *grad_outputs):
        if torch.is_grad_enabled() or any(
            isinstance(g, torch.Tensor) and g.requires_grad for g in grad_outputs
        ):
            raise RuntimeError(
                "Flagship simulation kernels are 1st-order inference-only (E+F / E+F+Stress); "
                "create_graph=True (force training / PFT / Hessian) is unsupported. "
                "Use the unbound model for training."
            )
        return wrapped(ctx, *grad_outputs)

    return _checked


@triton.jit
def _eq_rmsnorm_infer_fwd_kernel(
    x_ptr, gain_ptr, y_ptr, r_ptr,
    N,
    C: tl.constexpr,
    NSH: tl.constexpr,
    LMAX: tl.constexpr,
    EPS: tl.constexpr,
    BLOCK_C: tl.constexpr,
    OUT_KN: tl.constexpr,
):
    n = tl.program_id(0).to(tl.int64)
    l = tl.program_id(1)
    c_offs = tl.arange(0, BLOCK_C)
    c_mask = c_offs < C
    m_start = l * l
    m_count = 2 * l + 1
    x_base = n * (NSH * C) + c_offs

    ss = tl.zeros((BLOCK_C,), dtype=tl.float32)
    for dm in range(0, m_count):
        xv = tl.load(x_ptr + x_base + (m_start + dm) * C, mask=c_mask, other=0.0)
        ss += xv * xv
    total_ss = tl.sum(ss, axis=0)
    inv_rms = tl.rsqrt(total_ss / (m_count * C) + EPS)
    tl.store(r_ptr + n * (LMAX + 1) + l, inv_rms)

    g = tl.load(gain_ptr + l * C + c_offs, mask=c_mask, other=0.0)
    scale = inv_rms * g
    for dm in range(0, m_count):
        k = m_start + dm
        xv = tl.load(x_ptr + x_base + k * C, mask=c_mask, other=0.0)
        if OUT_KN:
            tl.store(y_ptr + (k * N + n) * C + c_offs, xv * scale, mask=c_mask)
        else:
            tl.store(y_ptr + x_base + k * C, xv * scale, mask=c_mask)


@triton.jit
def _eq_rmsnorm_infer_bwd_kernel(
    gy_ptr, x_ptr, gain_ptr, r_ptr, gx_ptr,
    N,
    C: tl.constexpr,
    NSH: tl.constexpr,
    LMAX: tl.constexpr,
    BLOCK_C: tl.constexpr,
    OUT_KN: tl.constexpr,
):
    n = tl.program_id(0).to(tl.int64)
    l = tl.program_id(1)
    c_offs = tl.arange(0, BLOCK_C)
    c_mask = c_offs < C
    m_start = l * l
    m_count = 2 * l + 1
    x_base = n * (NSH * C) + c_offs

    inv_rms = tl.load(r_ptr + n * (LMAX + 1) + l)
    g = tl.load(gain_ptr + l * C + c_offs, mask=c_mask, other=0.0)

    dot_acc = tl.zeros((BLOCK_C,), dtype=tl.float32)
    for dm in range(0, m_count):
        k = m_start + dm
        xv = tl.load(x_ptr + x_base + k * C, mask=c_mask, other=0.0)
        if OUT_KN:
            gyv = tl.load(gy_ptr + (k * N + n) * C + c_offs, mask=c_mask, other=0.0)
        else:
            gyv = tl.load(gy_ptr + x_base + k * C, mask=c_mask, other=0.0)
        dot_acc += gyv * g * xv

    c_dot = tl.sum(dot_acc, axis=0) * (inv_rms * inv_rms * inv_rms / (m_count * C))
    for dm in range(0, m_count):
        k = m_start + dm
        xv = tl.load(x_ptr + x_base + k * C, mask=c_mask, other=0.0)
        if OUT_KN:
            gyv = tl.load(gy_ptr + (k * N + n) * C + c_offs, mask=c_mask, other=0.0)
        else:
            gyv = tl.load(gy_ptr + x_base + k * C, mask=c_mask, other=0.0)
        tl.store(gx_ptr + x_base + k * C, gyv * g * inv_rms - c_dot * xv, mask=c_mask)


class _EqRMSNormInfer(torch.autograd.Function):
    @staticmethod
    def forward(ctx, x, gain, lmax: int, eps: float, out_kn: bool):
        x_c = x.contiguous()
        gain_c = gain.contiguous()
        N, nsh, C = x_c.shape
        y = torch.empty((nsh, N, C) if out_kn else (N, nsh, C), dtype=x_c.dtype, device=x_c.device)
        r = torch.empty((N, lmax + 1), dtype=torch.float32, device=x_c.device)
        if N > 0:
            BLOCK_C = triton.next_power_of_2(C)
            _eq_rmsnorm_infer_fwd_kernel[(N, lmax + 1)](
                x_c, gain_c, y, r,
                N, C=C, NSH=nsh, LMAX=lmax, EPS=eps, BLOCK_C=BLOCK_C, OUT_KN=out_kn, num_warps=4,
            )
        ctx.save_for_backward(x_c, gain_c, r)
        ctx.meta = (lmax, out_kn)
        return y

    @staticmethod
    @_infer_once_differentiable
    def backward(ctx, gy):
        if ctx.needs_input_grad[1]:
            raise RuntimeError("v21 inference requires a frozen gain")
        x_c, gain_c, r = ctx.saved_tensors
        lmax, out_kn = ctx.meta
        N, nsh, C = x_c.shape
        gx = torch.empty((N, nsh, C), dtype=x_c.dtype, device=x_c.device)
        if N > 0:
            BLOCK_C = triton.next_power_of_2(C)
            _eq_rmsnorm_infer_bwd_kernel[(N, lmax + 1)](
                gy.contiguous(), x_c, gain_c, r, gx,
                N, C=C, NSH=nsh, LMAX=lmax, BLOCK_C=BLOCK_C, OUT_KN=out_kn, num_warps=4,
            )
        return gx, None, None, None, None


def eq_rmsnorm_infer(x: torch.Tensor, gain: torch.Tensor, lmax: int, eps: float, out_kn: bool = False) -> torch.Tensor:
    return _EqRMSNormInfer.apply(x, gain, int(lmax), float(eps), bool(out_kn))


class _FullGridProdSavedInfer(torch.autograd.Function):
    """Full-grid bilinear product saving (ga, gb) for inference (optimal for TF32 Tensor Cores)."""
    @staticmethod
    def forward(ctx, ab_k, s_add, tg, fg, fg_t, tg_t):
        K, N, twoF = ab_k.shape
        F = twoF // 2
        if N == 0:
            out = torch.empty((K, 0, F), dtype=ab_k.dtype, device=ab_k.device)
            ctx.save_for_backward(out, out, fg_t, tg_t)
            ctx.meta = (K, N, F)
            return out
        a = ab_k[:, :, :F].contiguous()
        b = ab_k[:, :, F:].contiguous()
        b[0].add_(s_add)
        NF = N * F
        ga = torch.mm(tg, a.view(K, NF))   # [P, NF]
        gb = torch.mm(tg, b.view(K, NF))   # [P, NF]
        out = torch.mm(fg, ga * gb).view(K, N, F)
        ctx.save_for_backward(ga, gb, fg_t, tg_t)
        ctx.meta = (K, N, F)
        return out

    @staticmethod
    @_infer_once_differentiable
    def backward(ctx, gout):
        ga, gb, fg_t, tg_t = ctx.saved_tensors
        K, N, F = ctx.meta
        if N == 0:
            return (
                torch.empty((K, 0, 2 * F), dtype=gout.dtype, device=gout.device),
                torch.empty((0, F), dtype=gout.dtype, device=gout.device),
                None, None, None, None,
            )
        NF = N * F
        g_f = torch.mm(fg_t, gout.contiguous().view(K, NF))
        da = torch.mm(tg_t, g_f * gb).view(K, N, F)
        db = torch.mm(tg_t, g_f * ga).view(K, N, F)
        dab = torch.cat((da, db), dim=-1)
        ds_add = db[0].contiguous()
        return dab, ds_add, None, None, None, None


@triton.jit
def _grid_bound_kn_infer_fwd_kernel(
    x_ptr, y_ptr, r_ptr,
    NF,
    K: tl.constexpr,
    ALPHA: tl.constexpr,
    BLOCK_NF: tl.constexpr,
):
    pid = tl.program_id(0)
    offs = pid * BLOCK_NF + tl.arange(0, BLOCK_NF)
    mask = offs < NF
    o64 = offs.to(tl.int64)

    ss = tl.zeros((BLOCK_NF,), dtype=tl.float32)
    for k in tl.static_range(0, K):
        xv = tl.load(x_ptr + o64 + k * NF, mask=mask, other=0.0)
        ss += xv * xv
    r = tl.rsqrt(1.0 + ALPHA * ss)
    tl.store(r_ptr + o64, r, mask=mask)
    for k in tl.static_range(0, K):
        xv = tl.load(x_ptr + o64 + k * NF, mask=mask, other=0.0)
        tl.store(y_ptr + o64 + k * NF, xv * r, mask=mask)


@triton.jit
def _grid_bound_kn_infer_bwd_kernel(
    gy_ptr, x_ptr, r_ptr, gx_ptr,
    NF,
    K: tl.constexpr,
    ALPHA: tl.constexpr,
    BLOCK_NF: tl.constexpr,
):
    pid = tl.program_id(0)
    offs = pid * BLOCK_NF + tl.arange(0, BLOCK_NF)
    mask = offs < NF
    o64 = offs.to(tl.int64)

    r = tl.load(r_ptr + o64, mask=mask, other=0.0)
    A = tl.zeros((BLOCK_NF,), dtype=tl.float32)
    for k in tl.static_range(0, K):
        xv = tl.load(x_ptr + o64 + k * NF, mask=mask, other=0.0)
        gyv = tl.load(gy_ptr + o64 + k * NF, mask=mask, other=0.0)
        A += gyv * xv
    coeff = (ALPHA * r * r * r) * A
    for k in tl.static_range(0, K):
        xv = tl.load(x_ptr + o64 + k * NF, mask=mask, other=0.0)
        gyv = tl.load(gy_ptr + o64 + k * NF, mask=mask, other=0.0)
        tl.store(gx_ptr + o64 + k * NF, r * gyv - coeff * xv, mask=mask)


class _GridBoundKNInfer(torch.autograd.Function):
    @staticmethod
    def forward(ctx, x, alpha: float):
        x_c = x.contiguous()
        K, N, F = x_c.shape
        NF = N * F
        assert K * NF < (1 << 31), "K * N * F exceeds int32 offset limit"
        y = torch.empty((K, N, F), dtype=x_c.dtype, device=x_c.device)
        r = torch.empty((N, F), dtype=torch.float32, device=x_c.device)
        if NF > 0:
            _grid_bound_kn_infer_fwd_kernel[(triton.cdiv(NF, 256),)](
                x_c, y, r, NF, K=K, ALPHA=alpha, BLOCK_NF=256, num_warps=4,
            )
        ctx.save_for_backward(x_c, r)
        ctx.alpha = alpha
        return y

    @staticmethod
    @_infer_once_differentiable
    def backward(ctx, gy):
        x_c, r = ctx.saved_tensors
        K, N, F = x_c.shape
        NF = N * F
        gx = torch.empty((K, N, F), dtype=x_c.dtype, device=x_c.device)
        if NF > 0:
            _grid_bound_kn_infer_bwd_kernel[(triton.cdiv(NF, 256),)](
                gy.contiguous(), x_c, r, gx, NF, K=K, ALPHA=ctx.alpha, BLOCK_NF=256, num_warps=4,
            )
        return gx, None


def fused_grid_ffn_infer_step(ffn_mod, x: torch.Tensor, s_norm: torch.Tensor):
    """Fused GridFFN returning (x + dx, ds2) directly from live weights (zero stale weight copies, I1)."""
    L = ffn_mod.lmax
    s_add = ffn_mod.scalar_in(s_norm)
    w_maps = ffn_mod.maps.weight
    w_out = ffn_mod.out.weight
    xn_kn = eq_rmsnorm_infer(x, ffn_mod.norm.gain, L, ffn_mod.norm.eps, out_kn=True)
    ab_k = torch.bmm(xn_kn, w_maps.index_select(0, ffn_mod._fixed_deg))
    out_kn = _FullGridProdSavedInfer.apply(
        ab_k, s_add,
        ffn_mod._fixed_tg, ffn_mod._fixed_fg, ffn_mod._fixed_fg_t, ffn_mod._fixed_tg_t,
    )
    if ffn_mod.bound is not None:
        out_kn = _GridBoundKNInfer.apply(out_kn, 1.0 / (ffn_mod.bound * ffn_mod.bound))
    dx = torch.bmm(out_kn, w_out.index_select(0, ffn_mod._fixed_deg)).transpose(0, 1)
    ds2 = ffn_mod.to_scalar(out_kn[0])
    return x + dx, ds2


@triton.jit
def _per_order_dot_kn_infer_fwd_kernel(
    a_ptr, b_ptr, q_ptr,
    N,
    C: tl.constexpr,
    LMAX: tl.constexpr,
    BLOCK_C: tl.constexpr,
):
    n = tl.program_id(0).to(tl.int64)
    l = tl.program_id(1)
    c_offs = tl.arange(0, BLOCK_C)
    c_mask = c_offs < C
    m_start = l * l
    m_count = 2 * l + 1
    acc = tl.zeros((BLOCK_C,), dtype=tl.float32)
    for dm in range(0, m_count):
        off = ((m_start + dm) * N + n) * C + c_offs
        av = tl.load(a_ptr + off, mask=c_mask, other=0.0)
        bv = tl.load(b_ptr + off, mask=c_mask, other=0.0)
        acc += av * bv
    tl.store(q_ptr + (n * (LMAX + 1) + l) * C + c_offs, acc, mask=c_mask)


@triton.jit
def _per_order_dot_kn_infer_bwd_kernel(
    gq_ptr, a_ptr, b_ptr, ga_ptr, gb_ptr,
    N,
    C: tl.constexpr,
    LMAX: tl.constexpr,
    BLOCK_C: tl.constexpr,
):
    n = tl.program_id(0).to(tl.int64)
    l = tl.program_id(1)
    c_offs = tl.arange(0, BLOCK_C)
    c_mask = c_offs < C
    m_start = l * l
    m_count = 2 * l + 1
    gqv = tl.load(gq_ptr + (n * (LMAX + 1) + l) * C + c_offs, mask=c_mask, other=0.0)
    for dm in range(0, m_count):
        off = ((m_start + dm) * N + n) * C + c_offs
        av = tl.load(a_ptr + off, mask=c_mask, other=0.0)
        bv = tl.load(b_ptr + off, mask=c_mask, other=0.0)
        tl.store(ga_ptr + off, gqv * bv, mask=c_mask)
        tl.store(gb_ptr + off, gqv * av, mask=c_mask)


class _PerOrderDotKNInfer(torch.autograd.Function):
    @staticmethod
    def forward(ctx, a_kn, b_kn, lmax: int):
        a_c = a_kn.contiguous()
        b_c = b_kn.contiguous()
        K, N, C = a_c.shape
        q = torch.empty((N, lmax + 1, C), dtype=a_c.dtype, device=a_c.device)
        if N > 0:
            BLOCK_C = triton.next_power_of_2(C)
            _per_order_dot_kn_infer_fwd_kernel[(N, lmax + 1)](
                a_c, b_c, q, N, C=C, LMAX=lmax, BLOCK_C=BLOCK_C, num_warps=2 if BLOCK_C <= 64 else 4,
            )
        ctx.save_for_backward(a_c, b_c)
        ctx.lmax = lmax
        return q

    @staticmethod
    @_infer_once_differentiable
    def backward(ctx, gq):
        a_c, b_c = ctx.saved_tensors
        K, N, C = a_c.shape
        ga = torch.empty((K, N, C), dtype=a_c.dtype, device=a_c.device)
        gb = torch.empty((K, N, C), dtype=b_c.dtype, device=b_c.device)
        if N > 0:
            BLOCK_C = triton.next_power_of_2(C)
            _per_order_dot_kn_infer_bwd_kernel[(N, ctx.lmax + 1)](
                gq.contiguous(), a_c, b_c, ga, gb, N, C=C, LMAX=ctx.lmax,
                BLOCK_C=BLOCK_C, num_warps=2 if BLOCK_C <= 64 else 4,
            )
        return ga, gb, None


def per_order_dot_kn_infer(a_kn: torch.Tensor, b_kn: torch.Tensor, lmax: int) -> torch.Tensor:
    return _PerOrderDotKNInfer.apply(a_kn, b_kn, int(lmax))


@triton.jit
def _gated_res_kn_infer_fwd_kernel(
    x_ptr, ao_ptr, gate_ptr, out_ptr,
    N,
    C: tl.constexpr,
    NSH: tl.constexpr,
    LMAX: tl.constexpr,
    BLOCK_C: tl.constexpr,
):
    n = tl.program_id(0).to(tl.int64)
    l = tl.program_id(1)
    c_offs = tl.arange(0, BLOCK_C)
    c_mask = c_offs < C
    m_start = l * l
    m_count = 2 * l + 1
    x_base = n * (NSH * C) + c_offs
    scale = 1.0 + tl.load(gate_ptr + (n * (LMAX + 1) + l) * C + c_offs, mask=c_mask, other=0.0)
    for dm in range(0, m_count):
        k = m_start + dm
        xv = tl.load(x_ptr + x_base + k * C, mask=c_mask, other=0.0)
        aov = tl.load(ao_ptr + (k * N + n) * C + c_offs, mask=c_mask, other=0.0)
        tl.store(out_ptr + x_base + k * C, xv + aov * scale, mask=c_mask)


@triton.jit
def _gated_res_kn_infer_bwd_kernel(
    gy_ptr, ao_ptr, gate_ptr, gao_ptr, ggate_ptr,
    N,
    C: tl.constexpr,
    NSH: tl.constexpr,
    LMAX: tl.constexpr,
    BLOCK_C: tl.constexpr,
):
    n = tl.program_id(0).to(tl.int64)
    l = tl.program_id(1)
    c_offs = tl.arange(0, BLOCK_C)
    c_mask = c_offs < C
    m_start = l * l
    m_count = 2 * l + 1
    x_base = n * (NSH * C) + c_offs
    scale = 1.0 + tl.load(gate_ptr + (n * (LMAX + 1) + l) * C + c_offs, mask=c_mask, other=0.0)
    gg = tl.zeros((BLOCK_C,), dtype=tl.float32)
    for dm in range(0, m_count):
        k = m_start + dm
        gyv = tl.load(gy_ptr + x_base + k * C, mask=c_mask, other=0.0)
        aov = tl.load(ao_ptr + (k * N + n) * C + c_offs, mask=c_mask, other=0.0)
        tl.store(gao_ptr + (k * N + n) * C + c_offs, gyv * scale, mask=c_mask)
        gg += gyv * aov
    tl.store(ggate_ptr + (n * (LMAX + 1) + l) * C + c_offs, gg, mask=c_mask)


class _GatedResKNInfer(torch.autograd.Function):
    @staticmethod
    def forward(ctx, x, ao_kn, gate, lmax: int):
        x_c = x.contiguous()
        ao_c = ao_kn.contiguous()
        gate_c = gate.contiguous()
        N, nsh, C = x_c.shape
        out = torch.empty((N, nsh, C), dtype=x_c.dtype, device=x_c.device)
        if N > 0:
            BLOCK_C = triton.next_power_of_2(C)
            _gated_res_kn_infer_fwd_kernel[(N, lmax + 1)](
                x_c, ao_c, gate_c, out, N, C=C, NSH=nsh, LMAX=lmax, BLOCK_C=BLOCK_C, num_warps=4,
            )
        ctx.save_for_backward(ao_c, gate_c)
        ctx.lmax = lmax
        return out

    @staticmethod
    @_infer_once_differentiable
    def backward(ctx, gy):
        ao_c, gate_c = ctx.saved_tensors
        gy_c = gy.contiguous()
        N, nsh, C = gy_c.shape
        gao = torch.empty((nsh, N, C), dtype=ao_c.dtype, device=ao_c.device)
        ggate = torch.empty((N, ctx.lmax + 1, C), dtype=gate_c.dtype, device=gate_c.device)
        if N > 0:
            BLOCK_C = triton.next_power_of_2(C)
            _gated_res_kn_infer_bwd_kernel[(N, ctx.lmax + 1)](
                gy_c, ao_c, gate_c, gao, ggate, N, C=C, NSH=nsh, LMAX=ctx.lmax, BLOCK_C=BLOCK_C, num_warps=4,
            )
        return gy_c, gao, ggate, None


def fused_gated_residual_kn_infer(x: torch.Tensor, ao_kn: torch.Tensor, gate: torch.Tensor, lmax: int) -> torch.Tensor:
    return _GatedResKNInfer.apply(x, ao_kn, gate, int(lmax))


class _AddRow0KNInfer(torch.autograd.Function):
    @staticmethod
    def forward(ctx, b_kn, s):
        out = b_kn.clone()
        out[0].add_(s)
        return out

    @staticmethod
    @_infer_once_differentiable
    def backward(ctx, g_out):
        return g_out, g_out[0]


def _gen_edge_infer_source(lmax: int, mmax: int) -> str:
    t = edge_kernels.tables(lmax, mmax)
    nsh, nk, nnz = t["nsh"], t["n_kept"], t["nnz"]
    L = ["import triton", "import triton.language as tl", ""]

    # k1: single-source gather+rotate
    L.append("@triton.jit")
    L.append("def k1(D, X, IDX, Y, E, C: tl.constexpr, BE: tl.constexpr):")
    L.append("    e = tl.program_id(0) * BE + tl.arange(0, BE)")
    L.append("    me = e < E")
    L.append("    c = tl.arange(0, C)")
    L.append("    m2 = me[:, None]")
    L.append("    src = tl.load(IDX + e, mask=me, other=0).to(tl.int64)")
    L.append(f"    xb = X + src[:, None] * ({nsh} * C) + c[None, :]")
    L.append(f"    yb = Y + e.to(tl.int64)[:, None] * ({nk} * C) + c[None, :]")
    L.append(f"    db = D + e.to(tl.int64) * {nnz}")
    for rows, cols, off in t["per_l"]:
        for j in cols:
            L.append(f"    x{j} = tl.load(xb + {j} * C, mask=m2, other=0.0)")
        n = len(cols)
        for a, i in enumerate(rows):
            terms = []
            for b, j in enumerate(cols):
                L.append(f"    d_{a}_{b} = tl.load(db + {off + a * n + b}, mask=me, other=0.0)[:, None]")
                terms.append(f"d_{a}_{b} * x{j}")
            L.append("    acc = " + " + ".join(terms))
            L.append(f"    tl.store(yb + {i} * C, acc, mask=m2)")

    # k1b: two-source gather+rotate
    L.append("")
    L.append("@triton.jit")
    L.append("def k1b(D, X, IDX, X2, IDX2, Y, E, C: tl.constexpr, BE: tl.constexpr):")
    L.append("    e = tl.program_id(0) * BE + tl.arange(0, BE)")
    L.append("    me = e < E")
    L.append("    c = tl.arange(0, C)")
    L.append("    m2 = me[:, None]")
    L.append("    src = tl.load(IDX + e, mask=me, other=0).to(tl.int64)")
    L.append("    src2 = tl.load(IDX2 + e, mask=me, other=0).to(tl.int64)")
    L.append(f"    xb = X + src[:, None] * ({nsh} * C) + c[None, :]")
    L.append(f"    xb2 = X2 + src2[:, None] * ({nsh} * C) + c[None, :]")
    L.append(f"    yb = Y + e.to(tl.int64)[:, None] * ({nk} * C) + c[None, :]")
    L.append(f"    db = D + e.to(tl.int64) * {nnz}")
    for rows, cols, off in t["per_l"]:
        for j in cols:
            L.append(f"    x{j} = tl.load(xb + {j} * C, mask=m2, other=0.0) + tl.load(xb2 + {j} * C, mask=m2, other=0.0)")
        n = len(cols)
        for a, i in enumerate(rows):
            terms = []
            for b, j in enumerate(cols):
                L.append(f"    d_{a}_{b} = tl.load(db + {off + a * n + b}, mask=me, other=0.0)[:, None]")
                terms.append(f"d_{a}_{b} * x{j}")
            L.append("    acc = " + " + ".join(terms))
            L.append(f"    tl.store(yb + {i} * C, acc, mask=m2)")

    # k2: single-target rotate+scatter
    L.append("")
    L.append("@triton.jit")
    L.append("def k2(D, Yin, IDX, OUT, E, C: tl.constexpr, BE: tl.constexpr):")
    L.append("    e = tl.program_id(0) * BE + tl.arange(0, BE)")
    L.append("    me = e < E")
    L.append("    c = tl.arange(0, C)")
    L.append("    m2 = me[:, None]")
    L.append("    dst = tl.load(IDX + e, mask=me, other=0).to(tl.int64)")
    L.append(f"    ob = OUT + dst[:, None] * ({nsh} * C) + c[None, :]")
    L.append(f"    yb = Yin + e.to(tl.int64)[:, None] * ({nk} * C) + c[None, :]")
    L.append(f"    db = D + e.to(tl.int64) * {nnz}")
    for rows, cols, off in t["per_l"]:
        n = len(cols)
        for a, i in enumerate(rows):
            L.append(f"    y_{a} = tl.load(yb + {i} * C, mask=m2, other=0.0)")
        for b, j in enumerate(cols):
            terms = []
            for a, i in enumerate(rows):
                L.append(f"    d_{a} = tl.load(db + {off + a * n + b}, mask=me, other=0.0)[:, None]")
                terms.append(f"d_{a} * y_{a}")
            L.append("    acc = " + " + ".join(terms))
            L.append(f'    tl.atomic_add(ob + {j} * C, acc, mask=m2, sem="relaxed")')

    # k2b_dual: dual-target rotate+scatter (computes D^T @ gy ONCE, scatters to both src and dst!)
    L.append("")
    L.append("@triton.jit")
    L.append("def k2b_dual(D, Yin, IDX1, IDX2, OUT1, OUT2, E, C: tl.constexpr, BE: tl.constexpr):")
    L.append("    e = tl.program_id(0) * BE + tl.arange(0, BE)")
    L.append("    me = e < E")
    L.append("    c = tl.arange(0, C)")
    L.append("    m2 = me[:, None]")
    L.append("    dst1 = tl.load(IDX1 + e, mask=me, other=0).to(tl.int64)")
    L.append("    dst2 = tl.load(IDX2 + e, mask=me, other=0).to(tl.int64)")
    L.append(f"    ob1 = OUT1 + dst1[:, None] * ({nsh} * C) + c[None, :]")
    L.append(f"    ob2 = OUT2 + dst2[:, None] * ({nsh} * C) + c[None, :]")
    L.append(f"    yb = Yin + e.to(tl.int64)[:, None] * ({nk} * C) + c[None, :]")
    L.append(f"    db = D + e.to(tl.int64) * {nnz}")
    for rows, cols, off in t["per_l"]:
        n = len(cols)
        for a, i in enumerate(rows):
            L.append(f"    y_{a} = tl.load(yb + {i} * C, mask=m2, other=0.0)")
        for b, j in enumerate(cols):
            terms = []
            for a, i in enumerate(rows):
                L.append(f"    d_{a} = tl.load(db + {off + a * n + b}, mask=me, other=0.0)[:, None]")
                terms.append(f"d_{a} * y_{a}")
            L.append("    acc = " + " + ".join(terms))
            L.append(f'    tl.atomic_add(ob1 + {j} * C, acc, mask=m2, sem="relaxed")')
            L.append(f'    tl.atomic_add(ob2 + {j} * C, acc, mask=m2, sem="relaxed")')

    # k3_stream: zero-spill single-launch rotation grad (streams x_j one column at a time!)
    L.append("")
    L.append("@triton.jit")
    L.append("def k3_stream(Yin, X, IDX, G, E, C: tl.constexpr, BE: tl.constexpr):")
    L.append("    e = tl.program_id(0) * BE + tl.arange(0, BE)")
    L.append("    me = e < E")
    L.append("    c = tl.arange(0, C)")
    L.append("    m2 = me[:, None]")
    L.append("    src = tl.load(IDX + e, mask=me, other=0).to(tl.int64)")
    L.append(f"    xb = X + src[:, None] * ({nsh} * C) + c[None, :]")
    L.append(f"    yb = Yin + e.to(tl.int64)[:, None] * ({nk} * C) + c[None, :]")
    L.append(f"    gb = G + e.to(tl.int64) * {nnz}")
    for rows, cols, off in t["per_l"]:
        n = len(cols)
        for a, i in enumerate(rows):
            L.append(f"    yl_{a} = tl.load(yb + {i} * C, mask=m2, other=0.0)")
        for b, j in enumerate(cols):
            L.append(f"    xj = tl.load(xb + {j} * C, mask=m2, other=0.0)")
            for a, i in enumerate(rows):
                L.append(f"    tl.store(gb + {off + a * n + b}, tl.sum(yl_{a} * xj, axis=1), mask=me)")

    # k3b_stream: zero-spill single-launch two-source rotation grad
    L.append("")
    L.append("@triton.jit")
    L.append("def k3b_stream(Yin, X, IDX, X2, IDX2, G, E, C: tl.constexpr, BE: tl.constexpr):")
    L.append("    e = tl.program_id(0) * BE + tl.arange(0, BE)")
    L.append("    me = e < E")
    L.append("    c = tl.arange(0, C)")
    L.append("    m2 = me[:, None]")
    L.append("    src = tl.load(IDX + e, mask=me, other=0).to(tl.int64)")
    L.append("    src2 = tl.load(IDX2 + e, mask=me, other=0).to(tl.int64)")
    L.append(f"    xb = X + src[:, None] * ({nsh} * C) + c[None, :]")
    L.append(f"    xb2 = X2 + src2[:, None] * ({nsh} * C) + c[None, :]")
    L.append(f"    yb = Yin + e.to(tl.int64)[:, None] * ({nk} * C) + c[None, :]")
    L.append(f"    gb = G + e.to(tl.int64) * {nnz}")
    for rows, cols, off in t["per_l"]:
        n = len(cols)
        for a, i in enumerate(rows):
            L.append(f"    yl_{a} = tl.load(yb + {i} * C, mask=m2, other=0.0)")
        for b, j in enumerate(cols):
            L.append(f"    xj = tl.load(xb + {j} * C, mask=m2, other=0.0) + tl.load(xb2 + {j} * C, mask=m2, other=0.0)")
            for a, i in enumerate(rows):
                L.append(f"    tl.store(gb + {off + a * n + b}, tl.sum(yl_{a} * xj, axis=1), mask=me)")

    if mmax == 2:
        n0, n1, n2 = lmax + 1, lmax, lmax - 1

        def _y_ptr_expr(i: int, p0: str, p1: str, p2: str) -> str:
            if i < n0:
                return f"{p0} + {i} * C"
            if i < n0 + n1:
                return f"{p1}_p + {i - n0} * C"
            if i < n0 + 2 * n1:
                return f"{p1}_m + {i - n0 - n1} * C"
            if i < n0 + 2 * n1 + n2:
                return f"{p2}_p + {i - n0 - 2 * n1} * C"
            return f"{p2}_m + {i - n0 - 2 * n1 - n2} * C"

        # k2_unpack_env: fused SO2 unpack + b0 + env*scale + D^T rotate + scatter (eliminates ye [E, nk, C]!)
        L.append("")
        L.append("@triton.jit")
        L.append("def k2_unpack_env(D, Y0, Y1, Y2, B0, ENV, IDX, OUT, E, scale, C: tl.constexpr, BE: tl.constexpr):")
        L.append("    e = tl.program_id(0) * BE + tl.arange(0, BE)")
        L.append("    me = e < E")
        L.append("    e64 = e.to(tl.int64)")
        L.append("    c = tl.arange(0, C)")
        L.append("    m2 = me[:, None]")
        L.append("    dst = tl.load(IDX + e64, mask=me, other=0).to(tl.int64)")
        L.append("    s_env = (tl.load(ENV + e64, mask=me, other=0.0) * scale)[:, None]")
        L.append("    b0_v = tl.load(B0 + c)[None, :]")
        L.append(f"    ob = OUT + dst[:, None] * ({nsh} * C) + c[None, :]")
        L.append(f"    db = D + e64 * {nnz}")
        L.append(f"    y0b = Y0 + e64[:, None] * ({n0} * C) + c[None, :]")
        L.append(f"    y1b_p = Y1 + e64[:, None] * ({n1} * C) + c[None, :]")
        L.append(f"    y1b_m = Y1 + (e64 + E)[:, None] * ({n1} * C) + c[None, :]")
        L.append(f"    y2b_p = Y2 + e64[:, None] * ({n2} * C) + c[None, :]")
        L.append(f"    y2b_m = Y2 + (e64 + E)[:, None] * ({n2} * C) + c[None, :]")
        for rows, cols, off in t["per_l"]:
            n = len(cols)
            for a, i in enumerate(rows):
                pe = _y_ptr_expr(i, "y0b", "y1b", "y2b")
                if i == 0:
                    L.append(f"    y_{a} = (tl.load({pe}, mask=m2, other=0.0) + b0_v) * s_env")
                else:
                    L.append(f"    y_{a} = tl.load({pe}, mask=m2, other=0.0) * s_env")
            for b, j in enumerate(cols):
                terms = []
                for a, i in enumerate(rows):
                    L.append(f"    d_{a} = tl.load(db + {off + a * n + b}, mask=me, other=0.0)[:, None]")
                    terms.append(f"d_{a} * y_{a}")
                L.append("    acc = " + " + ".join(terms))
                L.append(f'    tl.atomic_add(ob + {j} * C, acc, mask=m2, sem="relaxed")')

        # k1_unpack_bwd: fused D @ go[dst] + unpack/env backward -> gy0, gy1, gy2, genv (eliminates gye!)
        L.append("")
        L.append("@triton.jit")
        L.append(
            "def k1_unpack_bwd(D, GO, Y0, Y1, Y2, B0, ENV, IDX, GY0, GY1, GY2, GENV, E, scale, "
            "C: tl.constexpr, BE: tl.constexpr):"
        )
        L.append("    e = tl.program_id(0) * BE + tl.arange(0, BE)")
        L.append("    me = e < E")
        L.append("    e64 = e.to(tl.int64)")
        L.append("    c = tl.arange(0, C)")
        L.append("    m2 = me[:, None]")
        L.append("    dst = tl.load(IDX + e64, mask=me, other=0).to(tl.int64)")
        L.append("    s_env = (tl.load(ENV + e64, mask=me, other=0.0) * scale)[:, None]")
        L.append("    b0_v = tl.load(B0 + c)[None, :]")
        L.append(f"    gob = GO + dst[:, None] * ({nsh} * C) + c[None, :]")
        L.append(f"    db = D + e64 * {nnz}")
        L.append(f"    y0b = Y0 + e64[:, None] * ({n0} * C) + c[None, :]")
        L.append(f"    y1b_p = Y1 + e64[:, None] * ({n1} * C) + c[None, :]")
        L.append(f"    y1b_m = Y1 + (e64 + E)[:, None] * ({n1} * C) + c[None, :]")
        L.append(f"    y2b_p = Y2 + e64[:, None] * ({n2} * C) + c[None, :]")
        L.append(f"    y2b_m = Y2 + (e64 + E)[:, None] * ({n2} * C) + c[None, :]")
        L.append(f"    gy0b = GY0 + e64[:, None] * ({n0} * C) + c[None, :]")
        L.append(f"    gy1b_p = GY1 + e64[:, None] * ({n1} * C) + c[None, :]")
        L.append(f"    gy1b_m = GY1 + (e64 + E)[:, None] * ({n1} * C) + c[None, :]")
        L.append(f"    gy2b_p = GY2 + e64[:, None] * ({n2} * C) + c[None, :]")
        L.append(f"    gy2b_m = GY2 + (e64 + E)[:, None] * ({n2} * C) + c[None, :]")
        L.append("    genv_acc = tl.zeros((BE, C), dtype=tl.float32)")
        for rows, cols, off in t["per_l"]:
            for j in cols:
                L.append(f"    g{j} = tl.load(gob + {j} * C, mask=m2, other=0.0)")
            n = len(cols)
            for a, i in enumerate(rows):
                terms = []
                for b, j in enumerate(cols):
                    L.append(f"    d_{a}_{b} = tl.load(db + {off + a * n + b}, mask=me, other=0.0)[:, None]")
                    terms.append(f"d_{a}_{b} * g{j}")
                L.append("    gye_i = " + " + ".join(terms))
                ype = _y_ptr_expr(i, "y0b", "y1b", "y2b")
                gype = _y_ptr_expr(i, "gy0b", "gy1b", "gy2b")
                L.append(f"    tl.store({gype}, gye_i * s_env, mask=m2)")
                if i == 0:
                    L.append(f"    genv_acc += gye_i * (tl.load({ype}, mask=m2, other=0.0) + b0_v)")
                else:
                    L.append(f"    genv_acc += gye_i * tl.load({ype}, mask=m2, other=0.0)")
        L.append("    tl.store(GENV + e64, tl.sum(tl.where(m2, genv_acc, 0.0), axis=1) * scale, mask=me)")

        # k3_unpack_stream: zero-spill single-launch gdc directly from (Y0, Y1, Y2, B0, ENV) & GO!
        L.append("")
        L.append("@triton.jit")
        L.append(
            "def k3_unpack_stream(Y0, Y1, Y2, B0, ENV, GO, IDX, G, E, scale, C: tl.constexpr, BE: tl.constexpr):"
        )
        L.append("    e = tl.program_id(0) * BE + tl.arange(0, BE)")
        L.append("    me = e < E")
        L.append("    e64 = e.to(tl.int64)")
        L.append("    c = tl.arange(0, C)")
        L.append("    m2 = me[:, None]")
        L.append("    dst = tl.load(IDX + e64, mask=me, other=0).to(tl.int64)")
        L.append("    s_env = (tl.load(ENV + e64, mask=me, other=0.0) * scale)[:, None]")
        L.append("    b0_v = tl.load(B0 + c)[None, :]")
        L.append(f"    gob = GO + dst[:, None] * ({nsh} * C) + c[None, :]")
        L.append(f"    gb = G + e64 * {nnz}")
        L.append(f"    y0b = Y0 + e64[:, None] * ({n0} * C) + c[None, :]")
        L.append(f"    y1b_p = Y1 + e64[:, None] * ({n1} * C) + c[None, :]")
        L.append(f"    y1b_m = Y1 + (e64 + E)[:, None] * ({n1} * C) + c[None, :]")
        L.append(f"    y2b_p = Y2 + e64[:, None] * ({n2} * C) + c[None, :]")
        L.append(f"    y2b_m = Y2 + (e64 + E)[:, None] * ({n2} * C) + c[None, :]")
        for rows, cols, off in t["per_l"]:
            n = len(cols)
            for a, i in enumerate(rows):
                pe = _y_ptr_expr(i, "y0b", "y1b", "y2b")
                if i == 0:
                    L.append(f"    yl_{a} = (tl.load({pe}, mask=m2, other=0.0) + b0_v) * s_env")
                else:
                    L.append(f"    yl_{a} = tl.load({pe}, mask=m2, other=0.0) * s_env")
            for b, j in enumerate(cols):
                L.append(f"    gj = tl.load(gob + {j} * C, mask=m2, other=0.0)")
                for a, i in enumerate(rows):
                    L.append(f"    tl.store(gb + {off + a * n + b}, tl.sum(yl_{a} * gj, axis=1), mask=me)")

    return "\n".join(L) + "\n"


def _private_edge_cache_dir() -> str:
    """Return a private 0o700 directory owned by the current uid (I8 hygiene)."""
    uid = os.getuid()
    cand = os.path.join(tempfile.gettempdir(), f"hyff_v21_infer_v2_edge_u{uid}")
    try:
        os.makedirs(cand, mode=0o700, exist_ok=True)
        st = os.lstat(cand)
        if st.st_uid == uid and not os.path.islink(cand):
            if (st.st_mode & 0o077) != 0:
                os.chmod(cand, 0o700)
                st = os.lstat(cand)
            if (st.st_mode & 0o077) == 0:
                return cand
    except OSError:
        pass
    return tempfile.mkdtemp(prefix=f"hyff_v21_infer_v2_edge_u{uid}_")


def prepare_edge_infer_kernels(lmax: int, mmax: int):
    """Build/load generated zero-spill edge Triton kernels eagerly with SHA-256 verification (I8)."""
    key = (int(lmax), int(mmax))
    mod = _EDGE_INFER_MODS.get(key)
    if mod is not None:
        return mod
    src = _gen_edge_infer_source(key[0], key[1])
    src_bytes = src.encode("utf-8")
    full_sha = hashlib.sha256(src_bytes).hexdigest()
    d = _private_edge_cache_dir()
    path = os.path.join(d, f"edge_infer_v2_l{key[0]}_m{key[1]}_{full_sha[:16]}.py")
    need_write = True
    if os.path.exists(path) and not os.path.islink(path):
        try:
            with open(path, "rb") as f:
                existing = f.read()
            if hashlib.sha256(existing).hexdigest() == full_sha:
                need_write = False
        except OSError:
            need_write = True
    if need_write:
        tmp = f"{path}.{os.getpid()}.tmp"
        fd = os.open(tmp, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o600)
        try:
            with os.fdopen(fd, "wb") as f:
                f.write(src_bytes)
            os.replace(tmp, path)
        except Exception:
            try:
                os.unlink(tmp)
            except OSError:
                pass
            raise
    with open(path, "rb") as f:
        verified = f.read()
    if hashlib.sha256(verified).hexdigest() != full_sha:
        raise RuntimeError(f"Generated edge kernel file integrity check failed: {path}")
    spec = importlib.util.spec_from_file_location(f"hyff_v21_infer_v2_edge_l{key[0]}_m{key[1]}_{full_sha[:16]}", path)
    mod = importlib.util.module_from_spec(spec)
    exec(compile(verified, path, "exec"), mod.__dict__)
    _EDGE_INFER_MODS[key] = mod
    return mod


class _GatherRotate2Infer(torch.autograd.Function):
    @staticmethod
    def forward(ctx, dc, x, idx, x2, idx2, lmax: int, mmax: int, nsh: int, nk: int, nnz: int, kmod):
        dc_c = dc.contiguous()
        x_c = x.contiguous()
        idx_c = idx.contiguous()
        x2_c = x2.contiguous()
        idx2_c = idx2.contiguous()
        E, C = idx_c.shape[0], x_c.shape[2]
        y = torch.empty((E, nk, C), dtype=x_c.dtype, device=x_c.device)
        if E > 0:
            kmod.k1b[(triton.cdiv(E, 32),)](dc_c, x_c, idx_c, x2_c, idx2_c, y, E, C=C, BE=32, num_warps=4)
        ctx.save_for_backward(dc_c, x_c, idx_c, x2_c, idx2_c)
        ctx.meta = (nsh, nk, nnz, C, kmod)
        return y

    @staticmethod
    @_infer_once_differentiable
    def backward(ctx, gy):
        dc_c, x_c, idx_c, x2_c, idx2_c = ctx.saved_tensors
        nsh, nk, nnz, C, kmod = ctx.meta
        gy_c = gy.contiguous()
        E = idx_c.shape[0]
        gdc = gx = gx2 = None
        if ctx.needs_input_grad[0]:
            gdc = torch.empty((E, nnz), dtype=x_c.dtype, device=x_c.device)
            if E > 0:
                kmod.k3b_stream[(triton.cdiv(E, 32),)](gy_c, x_c, idx_c, x2_c, idx2_c, gdc, E, C=C, BE=32, num_warps=4)
        need1 = ctx.needs_input_grad[1]
        need3 = ctx.needs_input_grad[3]
        if need1 and need3:
            gx = torch.zeros((x_c.shape[0], nsh, C), dtype=x_c.dtype, device=x_c.device)
            gx2 = torch.zeros((x2_c.shape[0], nsh, C), dtype=x2_c.dtype, device=x2_c.device)
            if E > 0:
                kmod.k2b_dual[(triton.cdiv(E, 16),)](dc_c, gy_c, idx_c, idx2_c, gx, gx2, E, C=C, BE=16, num_warps=4)
        elif need1:
            gx = torch.zeros((x_c.shape[0], nsh, C), dtype=x_c.dtype, device=x_c.device)
            if E > 0:
                kmod.k2[(triton.cdiv(E, 32),)](dc_c, gy_c, idx_c, gx, E, C=C, BE=32, num_warps=4)
        elif need3:
            gx2 = torch.zeros((x2_c.shape[0], nsh, C), dtype=x2_c.dtype, device=x2_c.device)
            if E > 0:
                kmod.k2[(triton.cdiv(E, 32),)](dc_c, gy_c, idx2_c, gx2, E, C=C, BE=32, num_warps=4)
        return gdc, gx, None, gx2, None, None, None, None, None, None, None


class _SO2PackModInfer(torch.autograd.Function):
    @staticmethod
    def forward(ctx, xe, rad, dst_s, dst, n0: int, n1: int, n2: int):
        xe_c = xe.contiguous()
        rad_c = rad.contiguous()
        dst_s_c = dst_s.contiguous()
        dst_c = dst.contiguous()
        E, n_kept, C = xe_c.shape
        n_rad_grp = rad_c.shape[1]
        p0 = torch.empty((E, n0 * C), dtype=xe_c.dtype, device=xe_c.device)
        p1 = torch.empty((2 * E, n1 * C), dtype=xe_c.dtype, device=xe_c.device)
        p2 = torch.empty((2 * E, n2 * C), dtype=xe_c.dtype, device=xe_c.device)
        if E > 0:
            BLOCK_C = triton.next_power_of_2(C)
            BLOCK_E = 32 if BLOCK_C >= 32 else 64
            _so2_pack_mod_fwd_kernel[(triton.cdiv(E, BLOCK_E),)](
                xe_c, rad_c, dst_s_c, dst_c, p0, p1, p2,
                E, C=C, N0=n0, N1=n1, N2=n2, N_KEPT=n_kept, N_RAD=n_rad_grp,
                BLOCK_E=BLOCK_E, BLOCK_C=BLOCK_C, num_warps=4,
            )
        ctx.save_for_backward(xe_c, rad_c, dst_s_c, dst_c)
        ctx.meta = (n0, n1, n2, n_kept, n_rad_grp, C)
        return p0, p1, p2

    @staticmethod
    @_infer_once_differentiable
    def backward(ctx, gp0, gp1, gp2):
        xe_c, rad_c, dst_s_c, dst_c = ctx.saved_tensors
        n0, n1, n2, n_kept, n_rad_grp, C = ctx.meta
        E = xe_c.shape[0]
        gxe = torch.empty((E, n_kept, C), dtype=xe_c.dtype, device=xe_c.device)
        grad = torch.empty((E, n_rad_grp, C), dtype=rad_c.dtype, device=rad_c.device)
        gdst_s = torch.zeros(dst_s_c.shape, dtype=dst_s_c.dtype, device=dst_s_c.device)
        if E > 0:
            BLOCK_C = triton.next_power_of_2(C)
            BLOCK_E = 32 if BLOCK_C >= 32 else 64
            _so2_pack_mod_bwd1_kernel[(triton.cdiv(E, BLOCK_E),)](
                gp0.contiguous(), gp1.contiguous(), gp2.contiguous(),
                xe_c, rad_c, dst_s_c, dst_c,
                gxe, grad, gdst_s,
                E, C=C, N0=n0, N1=n1, N2=n2, N_KEPT=n_kept, N_RAD=n_rad_grp,
                BLOCK_E=BLOCK_E, BLOCK_C=BLOCK_C, num_warps=4,
            )
        return gxe, grad, gdst_s, None, None, None, None


class _SO2UnpackRotateScatterInfer(torch.autograd.Function):
    """Fused SO2 unpack + b0 + env*scale + D^T rotate + scatter (eliminates ye & gye [E, nk, C]!)."""

    @staticmethod
    def forward(ctx, dc, y0, y1, y2, b0, env, dst, n_out: int, scale: float, nsh: int, nk: int, nnz: int, kmod):
        dc_c = dc.contiguous()
        y0_c = y0.contiguous()
        y1_c = y1.contiguous()
        y2_c = y2.contiguous()
        b0_c = b0.contiguous()
        env_c = env.contiguous()
        dst_c = dst.contiguous()
        E = dst_c.shape[0]
        C = b0_c.shape[0]
        out = torch.zeros((n_out, nsh, C), dtype=y0_c.dtype, device=y0_c.device)
        if E > 0:
            kmod.k2_unpack_env[(triton.cdiv(E, 32),)](
                dc_c, y0_c, y1_c, y2_c, b0_c, env_c, dst_c, out,
                E, float(scale), C=C, BE=32, num_warps=4,
            )
        ctx.save_for_backward(dc_c, y0_c, y1_c, y2_c, b0_c, env_c, dst_c)
        ctx.meta = (float(scale), nsh, nk, nnz, C, kmod)
        return out

    @staticmethod
    @_infer_once_differentiable
    def backward(ctx, go):
        dc_c, y0_c, y1_c, y2_c, b0_c, env_c, dst_c = ctx.saved_tensors
        scale, nsh, nk, nnz, C, kmod = ctx.meta
        go_c = go.contiguous()
        E = dst_c.shape[0]
        gdc = None
        if ctx.needs_input_grad[0]:
            gdc = torch.empty((E, nnz), dtype=y0_c.dtype, device=y0_c.device)
            if E > 0:
                kmod.k3_unpack_stream[(triton.cdiv(E, 16),)](
                    y0_c, y1_c, y2_c, b0_c, env_c, go_c, dst_c, gdc,
                    E, scale, C=C, BE=16, num_warps=4,
                )
        gy0 = torch.empty(y0_c.shape, dtype=y0_c.dtype, device=y0_c.device)
        gy1 = torch.empty(y1_c.shape, dtype=y1_c.dtype, device=y1_c.device)
        gy2 = torch.empty(y2_c.shape, dtype=y2_c.dtype, device=y2_c.device)
        genv = torch.empty(env_c.shape, dtype=env_c.dtype, device=env_c.device)
        if E > 0:
            kmod.k1_unpack_bwd[(triton.cdiv(E, 16),)](
                dc_c, go_c, y0_c, y1_c, y2_c, b0_c, env_c, dst_c,
                gy0, gy1, gy2, genv,
                E, scale, C=C, BE=16, num_warps=4,
            )
        gb0 = gy0[:, :C].sum(0) if ctx.needs_input_grad[4] else None
        return gdc, gy0, gy1, gy2, gb0, genv, None, None, None, None, None, None, None


def fused_so2_radial_env_rotate_scatter_infer(
    dc, xe, rad, dst_s, dst, env, inv_avg: float, so2_mod,
    n_out: int, nsh: int, nk: int, nnz: int, kmod, maps=None,
):
    n0 = so2_mod.layout.blocks[0][2]
    n1 = so2_mod.layout.blocks[1][2]
    n2 = so2_mod.layout.blocks[2][2]
    p0, p1, p2 = _SO2PackModInfer.apply(xe, rad, dst_s, dst, n0, n1, n2)
    if maps is None:
        y0, y1, y2 = p0 @ so2_mod.w0, p1 @ so2_mod.wm[0], p2 @ so2_mod.wm[1]
    else:
        y0, y1, y2 = maps[0](p0), maps[1](p1), maps[2](p2)
    return _SO2UnpackRotateScatterInfer.apply(
        dc, y0, y1, y2, so2_mod.b0, env, dst, n_out, float(inv_avg), nsh, nk, nnz, kmod,
    )


class _AddGather2SiLUInfer(torch.autograd.Function):
    @staticmethod
    def forward(ctx, r0, rd, rs, dst, src):
        r0_c = r0.contiguous()
        rd_c = rd.contiguous()
        rs_c = rs.contiguous()
        dst_c = dst.contiguous()
        src_c = src.contiguous()
        E, C = r0_c.shape
        out = torch.empty((E, C), dtype=r0_c.dtype, device=r0_c.device)
        z = torch.empty((E, C), dtype=r0_c.dtype, device=r0_c.device)
        if E > 0:
            BLOCK_C = triton.next_power_of_2(C)
            BLOCK_E = 32 if BLOCK_C >= 64 else 64
            _add_gather2_silu_fwd_kernel[(triton.cdiv(E, BLOCK_E),)](
                r0_c, rd_c, rs_c, dst_c, src_c, out, z,
                E, C=C, BLOCK_E=BLOCK_E, BLOCK_C=BLOCK_C, num_warps=4,
            )
        ctx.save_for_backward(z, dst_c, src_c)
        ctx.meta = (rd_c.shape, rs_c.shape, E, C)
        return out

    @staticmethod
    @_infer_once_differentiable
    def backward(ctx, gout):
        z, dst_c, src_c = ctx.saved_tensors
        rd_shape, rs_shape, E, C = ctx.meta
        gr0 = torch.empty((E, C), dtype=gout.dtype, device=gout.device)
        grd = torch.zeros(rd_shape, dtype=gout.dtype, device=gout.device)
        grs = torch.zeros(rs_shape, dtype=gout.dtype, device=gout.device)
        if E > 0:
            BLOCK_C = triton.next_power_of_2(C)
            BLOCK_E = 32 if BLOCK_C >= 64 else 64
            _add_gather2_silu_bwd1_kernel[(triton.cdiv(E, BLOCK_E),)](
                gout.contiguous(), z, dst_c, src_c, gr0, grd, grs,
                E, C=C, BLOCK_E=BLOCK_E, BLOCK_C=BLOCK_C, num_warps=4,
            )
        return gr0, grd, grs, None, None


def fused_add_gather2_silu_infer(r0, rd, rs, dst, src):
    return _AddGather2SiLUInfer.apply(r0, rd, rs, dst, src)


def build_wigner_buffers(lmax: int):
    """Build CPU float32 Wigner compact tables to register as non-persistent buffers at patch time."""
    pts, pinvs = so3._wigner_pinv(lmax)
    pts_t = torch.as_tensor(pts.T.copy(), dtype=torch.float32)
    pinv_list = [torch.as_tensor(p.copy(), dtype=torch.float32) for p in pinvs]
    norms = torch.zeros((lmax + 1, 3), dtype=torch.float32)
    sh_n = so3._sh_norms(lmax)
    for l in range(lmax + 1):
        for m in range(min(l, 2) + 1):
            norms[l, m] = sh_n[l][m]
    return pts_t, pinv_list, norms.reshape(-1)


class _KeptSHM2Infer(torch.autograd.Function):
    @staticmethod
    def forward(ctx, rp_t, norms, lmax: int):
        rp_c = rp_t.contiguous()
        norms_c = norms.contiguous()
        E, _, K = rp_c.shape
        n_rows = 3 + 5 * max(lmax - 1, 0)
        y = torch.empty((E, n_rows, K), dtype=rp_c.dtype, device=rp_c.device)
        if E > 0:
            BLOCK_K = triton.next_power_of_2(K)
            BLOCK_E = 16 if BLOCK_K >= 32 else 32
            _kept_sh_m2_fwd_kernel[(triton.cdiv(E, BLOCK_E),)](
                rp_c, norms_c, y, E, K=K, LMAX=lmax, N_ROWS=n_rows,
                BLOCK_E=BLOCK_E, BLOCK_K=BLOCK_K, num_warps=4,
            )
        ctx.save_for_backward(rp_c, norms_c)
        ctx.meta = (lmax, n_rows, K)
        return y

    @staticmethod
    @_infer_once_differentiable
    def backward(ctx, gy):
        rp_c, norms_c = ctx.saved_tensors
        lmax, n_rows, K = ctx.meta
        E = rp_c.shape[0]
        grp = torch.empty((E, 3, K), dtype=rp_c.dtype, device=rp_c.device)
        if E > 0:
            BLOCK_K = triton.next_power_of_2(K)
            BLOCK_E = 16 if BLOCK_K >= 32 else 32
            _kept_sh_m2_bwd1_kernel[(triton.cdiv(E, BLOCK_E),)](
                gy.contiguous(), rp_c, norms_c, grp,
                E, K=K, LMAX=lmax, N_ROWS=n_rows,
                BLOCK_E=BLOCK_E, BLOCK_K=BLOCK_K, num_warps=4,
            )
        return grp, None, None


class _YToCompactInfer(torch.autograd.Function):
    @staticmethod
    def forward(ctx, y, lmax: int, *pinvs):
        E, _, K = y.shape
        nnz = 1 + 9 + sum(5 * (2 * l + 1) for l in range(2, lmax + 1))
        dc = torch.empty((E, nnz), dtype=y.dtype, device=y.device)
        dc[:, 0] = 1.0
        if E > 0:
            y1 = y[:, 0:3, :].contiguous().view(E * 3, K)
            dc[:, 1:10] = torch.mm(y1, pinvs[0]).view(E, 9)
            off = 10
            for idx, l in enumerate(range(2, lmax + 1), start=1):
                r0 = 3 + 5 * (l - 2)
                m_cols = 2 * l + 1
                yl = y[:, r0:r0 + 5, :].contiguous().view(E * 5, K)
                dc[:, off:off + 5 * m_cols] = torch.mm(yl, pinvs[idx]).view(E, 5 * m_cols)
                off += 5 * m_cols
        ctx.save_for_backward(*pinvs)
        ctx.meta = (lmax, K)
        return dc

    @staticmethod
    @_infer_once_differentiable
    def backward(ctx, gdc):
        pinvs = ctx.saved_tensors
        lmax, K = ctx.meta
        E = gdc.shape[0]
        n_rows = 3 + 5 * max(lmax - 1, 0)
        gy = torch.empty((E, n_rows, K), dtype=gdc.dtype, device=gdc.device)
        if E > 0:
            g1 = gdc[:, 1:10].contiguous().view(E * 3, 3)
            gy[:, 0:3, :] = torch.mm(g1, pinvs[0].T).view(E, 3, K)
            off = 10
            for idx, l in enumerate(range(2, lmax + 1), start=1):
                r0 = 3 + 5 * (l - 2)
                m_cols = 2 * l + 1
                gl = gdc[:, off:off + 5 * m_cols].contiguous().view(E * 5, m_cols)
                gy[:, r0:r0 + 5, :] = torch.mm(gl, pinvs[idx].T).view(E, 5, K)
                off += 5 * m_cols
        return (gy, None) + (None,) * len(pinvs)


def wigner_compact_from_rot_buffers(rot: torch.Tensor, lmax: int, pts_t: torch.Tensor,
                                    norms: torch.Tensor, pinvs: Sequence[torch.Tensor]) -> torch.Tensor:
    E = rot.shape[0]
    K = pts_t.shape[1]
    rp_t = torch.mm(rot.reshape(E * 3, 3), pts_t).view(E, 3, K)
    y = _KeptSHM2Infer.apply(rp_t, norms, int(lmax))
    return _YToCompactInfer.apply(y, int(lmax), *pinvs)


def pack_grid(tg,fg):
    k=tg.shape[1]
    order=torch.arange(k).double().sqrt().floor().long()
    ei,oi=(torch.where(order%2==p)[0] for p in range(2))
    src=tg.detach().double().cpu()
    # A real l=1 harmonic triple uniquely identifies a unit direction.
    opposite=(src[:,None,1:4]+src[None,:,1:4]).abs().amax(-1).argmin(1)
    row=torch.arange(len(src))
    if not torch.equal(opposite[opposite],row) or (row==opposite).any():
        raise ValueError('Lebedev grid is missing an antipodal partner')
    pos=row[row<opposite]
    neg=opposite[pos]
    sign=torch.where(order%2==0,1.,-1.)
    if not torch.allclose(src[pos]*sign,src[neg],rtol=1.e-6,atol=1.e-7) or not torch.allclose(
        fg.detach().double().cpu()[:,pos]*sign[:,None],fg.detach().double().cpu()[:,neg],rtol=1.e-6,atol=1.e-7):
        raise ValueError('Inconsistent antipodal quadrature coefficients')
    target=tg.device
    return tuple(x.to(target).contiguous() for x in
        (ei.int(),oi.int(),tg[pos][:,ei],tg[pos][:,oi],2*fg[ei][:,pos],2*fg[oi][:,pos]))


@triton.jit
def _grid_dot(a,b):
    # Keep the six products of total residual degree at most two. Each MMA
    # uses BF16 inputs with independent FP32 accumulation.
    ah, bh = a.to(tl.bfloat16), b.to(tl.bfloat16)
    ax, bx = a - ah.to(tl.float32), b - bh.to(tl.float32)
    al, bl = ax.to(tl.bfloat16), bx.to(tl.bfloat16)
    ar = (ax - al.to(tl.float32)).to(tl.bfloat16)
    br = (bx - bl.to(tl.float32)).to(tl.bfloat16)
    lower = tl.dot(ar, bh) + tl.dot(al, bl) + tl.dot(ah, br)
    return tl.dot(ah, bh) + (tl.dot(ah, bl) + (tl.dot(al, bh) + lower))



@triton.jit
def _parity_forward(AB, Scalar, EI, OI, TE, TO, FE, FO, Y, EA, EB, OA, OB, Inv,
                    N:tl.constexpr,F:tl.constexpr, K:tl.constexpr,E:tl.constexpr,O:tl.constexpr,P:tl.constexpr,
                    Alpha:tl.constexpr, BE:tl.constexpr,BO:tl.constexpr,BP:tl.constexpr,BN:tl.constexpr):
    col=tl.program_id(0)*BN+tl.arange(0,BN)
    e,o,p=tl.arange(0,BE),tl.arange(0,BO),tl.arange(0,BP)
    nf:tl.constexpr=N*F
    active=col<nf
    k_e,k_o=tl.load(EI+e,e<E,0),tl.load(OI+o,o<O,0)
    part=(col//F)*2*F+col%F
    ebase=k_e[:,None]*(2*nf)+part[None,:]
    obase=k_o[:,None]*(2*nf)+part[None,:]
    em=(e[:,None]<E)&active[None,:]
    om=(o[:,None]<O)&active[None,:]
    px=(p[:,None]<P)&active[None,:]
    te=tl.load(TE+p[:,None]*E+e[None,:],(p[:,None]<P)&(e[None,:]<E),0.)
    to=tl.load(TO+p[:,None]*O+o[None,:],(p[:,None]<P)&(o[None,:]<O),0.)
    fe=tl.load(FE+e[:,None]*P+p[None,:],(e[:,None]<E)&(p[None,:]<P),0.)
    fo=tl.load(FO+o[:,None]*P+p[None,:],(o[:,None]<O)&(p[None,:]<P),0.)
    ea=_grid_dot(te,tl.load(AB+ebase,em,0.))
    b=tl.load(AB+ebase+F,em,0.)+tl.where((e==0)[:,None],tl.load(Scalar+col,active,0.)[None,:],0.)
    eb=_grid_dot(te,b)
    oa=_grid_dot(to,tl.load(AB+obase,om,0.))
    ob=_grid_dot(to,tl.load(AB+obase+F,om,0.))
    projected_e=_grid_dot(fe,ea*eb+oa*ob)
    projected_o=_grid_dot(fo,ea*ob+oa*eb)
    if Alpha>0.:
        inv=tl.rsqrt(1.+Alpha*(tl.sum(projected_e*projected_e,0)+tl.sum(projected_o*projected_o,0)))
        projected_e*=inv[None,:]
        projected_o*=inv[None,:]
        tl.store(Inv+col,inv,active)
    tl.store(Y+k_e[:,None]*nf+col[None,:],projected_e,em)
    tl.store(Y+k_o[:,None]*nf+col[None,:],projected_o,om)
    adr=p[:,None]*nf+col[None,:]
    tl.store(EA+adr,ea,px)
    tl.store(EB+adr,eb,px)
    tl.store(OA+adr,oa,px)
    tl.store(OB+adr,ob,px)


@triton.jit
def _parity_reverse(G, Y, EA, EB, OA, OB, Inv, EI, OI, TE, TO, FE, FO, DAB, DS,
                    N:tl.constexpr,F:tl.constexpr,K:tl.constexpr,E:tl.constexpr,O:tl.constexpr,P:tl.constexpr,
                    Alpha:tl.constexpr,BE:tl.constexpr,BO:tl.constexpr,BP:tl.constexpr,BN:tl.constexpr):
    col=tl.program_id(0)*BN+tl.arange(0,BN)
    e,o,p=tl.arange(0,BE),tl.arange(0,BO),tl.arange(0,BP)
    nf:tl.constexpr=N*F
    active=col<nf
    ke,ko=tl.load(EI+e,e<E,0),tl.load(OI+o,o<O,0)
    em=(e[:,None]<E)&active[None,:]
    om=(o[:,None]<O)&active[None,:]
    adi=ke[:,None]*nf+col[None,:]
    ado=ko[:,None]*nf+col[None,:]
    ge,go=tl.load(G+adi,em,0.),tl.load(G+ado,om,0.)
    if Alpha>0.:
        ye,yo=tl.load(Y+adi,em,0.),tl.load(Y+ado,om,0.)
        strength=Alpha*(tl.sum(ye*ge,0)+tl.sum(yo*go,0))
        inv=tl.load(Inv+col,active,0.)
        ge=(ge-ye*strength[None,:])*inv[None,:]
        go=(go-yo*strength[None,:])*inv[None,:]
    fe=tl.load(FE+e[None,:]*P+p[:,None],(e[None,:]<E)&(p[:,None]<P),0.)
    fo=tl.load(FO+o[None,:]*P+p[:,None],(o[None,:]<O)&(p[:,None]<P),0.)
    te=tl.load(TE+p[None,:]*E+e[:,None],(p[None,:]<P)&(e[:,None]<E),0.)
    to=tl.load(TO+p[None,:]*O+o[:,None],(p[None,:]<P)&(o[:,None]<O),0.)
    pe,po=_grid_dot(fe,ge),_grid_dot(fo,go)
    adr=p[:,None]*nf+col[None,:]
    pm=(p[:,None]<P)&active[None,:]
    ea,eb=tl.load(EA+adr,pm,0.),tl.load(EB+adr,pm,0.)
    oa,ob=tl.load(OA+adr,pm,0.),tl.load(OB+adr,pm,0.)
    dae=_grid_dot(te,pe*eb+po*ob)
    dbe=_grid_dot(te,pe*ea+po*oa)
    dao=_grid_dot(to,pe*ob+po*eb)
    dbo=_grid_dot(to,pe*oa+po*ea)
    part=(col//F)*2*F+col%F
    ebase=ke[:,None]*2*nf+part[None,:]
    obase=ko[:,None]*2*nf+part[None,:]
    tl.store(DAB+ebase,dae,em)
    tl.store(DAB+ebase+F,dbe,em)
    tl.store(DAB+obase,dao,om)
    tl.store(DAB+obase+F,dbo,om)
    tl.store(DS+col,tl.sum(tl.where(e[:,None]==0,dbe,0.),0),active)


class AntipodalGrid(torch.autograd.Function):
    """Bilinear Lebedev grid product, output bound and analytic first derivatives."""
    @staticmethod
    def forward(ctx,ab,scalar,ei,oi,te,to,fe,fo,alpha):
        bn=64
        k,n,twice=ab.shape
        f,p=twice//2,len(te)
        y=ab.new_empty(k,n,f)
        ea,eb,oa,ob=(ab.new_empty(p,n*f) for _ in range(4))
        inv=ab.new_empty(n*f)
        opts=(n,f,k,len(ei),len(oi),p,alpha,
              max(16,triton.next_power_of_2(len(ei))),max(16,triton.next_power_of_2(len(oi))),
              max(16,triton.next_power_of_2(p)),bn)
        _parity_forward[(triton.cdiv(n*f,bn),)](ab.contiguous(),scalar.contiguous(),ei,oi,te,to,fe,fo,
                   y,ea,eb,oa,ob,inv,*opts,num_warps=4)
        ctx.save_for_backward(y,ea,eb,oa,ob,inv,ei,oi,te,to,fe,fo)
        ctx.opts=opts
        return y

    @staticmethod
    @_infer_once_differentiable
    def backward(ctx,grad):
        k,n,f=grad.shape
        dab,ds=grad.new_empty(k,n,2*f),grad.new_empty(n,f)
        _parity_reverse[(triton.cdiv(n*f,ctx.opts[-1]),)](grad.contiguous(),*ctx.saved_tensors,dab,ds,
                                                          *ctx.opts,num_warps=4)
        return dab,ds,*(None for _ in range(len(ctx.needs_input_grad)-2))


@triton.jit
def _split_rows(X, Packed, InvScale, M:tl.constexpr,K:tl.constexpr, SX:tl.constexpr,SY:tl.constexpr,SZ:tl.constexpr,
                B:tl.constexpr,BK:tl.constexpr):
    row=tl.program_id(0)*B+tl.arange(0,B)
    batch=tl.program_id(1)
    k=tl.arange(0,BK)
    valid=(row[:,None]<M)&(k[None,:]<K)
    x=tl.load(X+batch*SZ+row[:,None]*SX+k[None,:]*SY,valid,0.)
    peak=tl.maximum(tl.max(tl.abs(x),1),1.e-30)
    exponent=tl.minimum(100.,tl.maximum(-100.,8.-tl.floor(tl.log2(peak))))
    scale=tl.exp2(exponent)
    scaled=x*scale[:,None]
    high=scaled.to(tl.float16)
    low=((scaled-high.to(tl.float32))*2048.).to(tl.float16)
    target=Packed+(batch*M+row[:,None])*2*K+k[None,:]
    tl.store(target,high,valid)
    tl.store(target+K,low,valid)
    tl.store(InvScale+batch*M+row,tl.exp2(-exponent),row<M)

@torch.no_grad()
def _pack_weight_limbs(weight):
    w=weight.float()
    scale=torch.exp2((8.-torch.floor(torch.log2(w.abs().amax().clamp_min(1.e-30)))).clamp(-100.,100.))
    w=w*scale
    high=w.half()
    low=((w-high.float())*2048.).half()
    # A single concatenated K dimension gives the sum of the two cross terms.
    packed=torch.cat((low,high),dim=-2).contiguous()
    return packed, scale.reciprocal()

@triton.jit
def _gemm3(A,W,XS,WS,Y, M:tl.constexpr,K:tl.constexpr,N:tl.constexpr,
           BM:tl.constexpr,BK:tl.constexpr,BN:tl.constexpr):
    row=tl.program_id(0)*BM+tl.arange(0,BM)
    col=tl.program_id(1)*BN+tl.arange(0,BN)
    batch=tl.program_id(2)
    high=tl.full((BM,BN),0.,tl.float32)
    low=tl.full((BM,BN),0.,tl.float32)
    for block in range(tl.cdiv(K,BK)):
        k=block*BK+tl.arange(0,BK)
        ma=(row[:,None]<M)&(k[None,:]<K)
        mw=(k[:,None]<K)&(col[None,:]<N)
        ai=(batch*M+row[:,None])*2*K+k[None,:]
        wi=(batch*2*K+k[:,None])*N+col[None,:]
        ah=tl.load(A+ai,ma,0.)
        al=tl.load(A+ai+K,ma,0.)
        wl=tl.load(W+wi,mw,0.)
        wh=tl.load(W+wi+K*N,mw,0.)
        high=tl.dot(ah,wh,high)
        low=tl.dot(al,wh,low)
        low=tl.dot(ah,wl,low)
    value=(high+low*(1./2048.))*(tl.load(XS+batch*M+row,row<M,0.)*tl.load(WS))[:,None]
    tl.store(Y+(batch*M+row[:,None])*N+col[None,:],value,(row[:,None]<M)&(col[None,:]<N))

def _parse_triton_major_minor() -> tuple[int, int]:
    parts = triton.__version__.split("+")[0].split(".")
    try:
        return int(parts[0]), int(parts[1])
    except (IndexError, ValueError):
        return (0, 0)


_IS_TRITON_36_PLUS = _parse_triton_major_minor() >= (3, 6)
_HOPPER_SINGLE_STAGE_CACHE: dict[int | None, bool] = {}


def _triton_hopper_single_stage(device_index: int | None = None) -> bool:
    """Triton 3.6's Hopper (SM90+) software pipeliner miscompiles multi-stage
    (num_stages >= 2) loops in _gemm3_fused_swiz / _gemm1_fp16_swiz into NaNs.
    """
    if not _IS_TRITON_36_PLUS:
        return False
    cached = _HOPPER_SINGLE_STAGE_CACHE.get(device_index)
    if cached is not None:
        return cached
    flag = torch.cuda.is_available() and torch.cuda.get_device_capability(device_index)[0] >= 9
    _HOPPER_SINGLE_STAGE_CACHE[device_index] = flag
    return flag


def _three_term_gemm(x,w,inv_w,tile):
    groups,m,k=x.shape
    n=w.shape[-1]
    packed=x.new_empty((groups,m,2*k),dtype=torch.float16)
    inv_x=x.new_empty(groups,m)
    out=x.new_empty(groups,m,n)
    _split_rows[(triton.cdiv(m,8),groups)](x,packed,inv_x,m,k,x.stride(1),x.stride(2),x.stride(0),8,
                                          triton.next_power_of_2(k),num_warps=4)
    bm,bk,bn,warps=tile
    stages=1 if _triton_hopper_single_stage(x.device.index) else 3
    _gemm3[(triton.cdiv(m,bm),triton.cdiv(n,bn),groups)](packed,w,inv_x,inv_w,out,m,k,n,bm,bk,bn,
                                                        num_warps=warps,num_stages=stages)
    return out

class _FrozenProjection(torch.autograd.Function):
    @staticmethod
    def forward(ctx, x, w, transposed, planes, inverse, transpose_planes, transpose_inverse):
        ctx.save_for_backward(transposed, transpose_planes, transpose_inverse)
        return _apply_projection(x, w, planes, inverse)

    @staticmethod
    def backward(ctx, gradient):
        if torch.is_grad_enabled():
            raise RuntimeError("Frozen H20 projections support first-order inference derivatives")
        return _apply_projection(gradient.contiguous(), *ctx.saved_tensors), None, None, None, None, None, None


def _apply_projection(x, weight, planes, inverse):
    if planes is None:
        return x @ weight
    shape = x.shape
    if weight.ndim == 2:
        x = x.reshape(1, -1, shape[-1])
        planes = planes.unsqueeze(0)
    out = _three_term_gemm(x, planes, inverse, (64,32,128,4))
    return out.reshape(*shape[:-1], weight.shape[-1])


class FrozenProjection(torch.nn.Module):
    """Prepack both directions of a fixed linear map using L2-swizzled fused-split FP16x3 (strict) or FP16x1 (fast)."""
    def __init__(self, weight, bias=None, *, fast: bool = False):
        super().__init__()
        self.fast = bool(fast)
        direct = weight.detach().contiguous()
        transposed = direct.transpose(-1, -2).contiguous()
        planes, inverse = _pack_weight_limbs(direct)
        reverse_planes, reverse_inverse = _pack_weight_limbs(transposed)
        if self.fast:
            k_fwd = direct.shape[-2]
            k_bwd = direct.shape[-1]
            p_buf = planes[..., k_fwd:, :].contiguous()
            rp_buf = reverse_planes[..., k_bwd:, :].contiguous()
        else:
            p_buf = planes
            rp_buf = reverse_planes
        for name, value in (("direct", direct), ("transposed", transposed), ("planes", p_buf),
                            ("inverse", inverse), ("reverse_planes", rp_buf), ("reverse_inverse", reverse_inverse),
                            ("bias", None if bias is None else bias.detach())):
            self.register_buffer(name, value, persistent=False)

    def forward(self, x):
        if self.fast:
            y = _OptProjFastFn.apply(x, self.planes, self.inverse, self.reverse_planes, self.reverse_inverse)
        else:
            # Strict FP32 mode (precision="fp32"): use exact IEEE FP32 matmul rather than
            # FP16x3 limb splitting, avoiding approximation error and Triton 3.6 Hopper pipeliner NaNs.
            y = torch.matmul(x, self.direct)
        return y if self.bias is None else y + self.bias


@triton.jit
def _gemm3_fused_swiz(
    A, W, WS, Y,
    M: tl.constexpr, K: tl.constexpr, N: tl.constexpr,
    ASCALE: tl.constexpr, INV_ASCALE: tl.constexpr,
    BM: tl.constexpr, BK: tl.constexpr, BN: tl.constexpr,
    GROUP_M: tl.constexpr,
):
    pid = tl.program_id(0)
    batch = tl.program_id(1)
    num_pid_m = tl.cdiv(M, BM)
    num_pid_n = tl.cdiv(N, BN)
    num_pid_in_group = GROUP_M * num_pid_n
    group_id = pid // num_pid_in_group
    first_pid_m = group_id * GROUP_M
    group_size_m = tl.minimum(num_pid_m - first_pid_m, GROUP_M)
    pid_m = first_pid_m + ((pid % num_pid_in_group) % group_size_m)
    pid_n = (pid % num_pid_in_group) // group_size_m

    row = pid_m * BM + tl.arange(0, BM)
    col = pid_n * BN + tl.arange(0, BN)
    high = tl.zeros((BM, BN), dtype=tl.float32)
    low = tl.zeros((BM, BN), dtype=tl.float32)
    ws = tl.load(WS) * INV_ASCALE
    a_base = (batch * M + row[:, None]) * K
    w_base = (batch * 2 * K) * N + col[None, :]
    for block in range(tl.cdiv(K, BK)):
        k = block * BK + tl.arange(0, BK)
        ma = (row[:, None] < M) & (k[None, :] < K)
        mw = (k[:, None] < K) & (col[None, :] < N)
        a = tl.load(A + a_base + k[None, :], ma, 0.0) * ASCALE
        ah = a.to(tl.float16)
        al = ((a - ah.to(tl.float32)) * 2048.0).to(tl.float16)
        wi = w_base + k[:, None] * N
        wl = tl.load(W + wi, mw, 0.0)
        wh = tl.load(W + wi + K * N, mw, 0.0)
        high = tl.dot(ah, wh, high)
        low = tl.dot(al, wh, low)
        low = tl.dot(ah, wl, low)
    value = (high + low * (1.0 / 2048.0)) * ws
    tl.store(Y + (batch * M + row[:, None]) * N + col[None, :], value, (row[:, None] < M) & (col[None, :] < N))


@triton.jit
def _gemm1_fp16_swiz(
    A, WH, WS, Y,
    M: tl.constexpr, K: tl.constexpr, N: tl.constexpr,
    ASCALE: tl.constexpr, INV_ASCALE: tl.constexpr,
    BM: tl.constexpr, BK: tl.constexpr, BN: tl.constexpr,
    GROUP_M: tl.constexpr,
):
    pid = tl.program_id(0)
    batch = tl.program_id(1)
    num_pid_m = tl.cdiv(M, BM)
    num_pid_n = tl.cdiv(N, BN)
    num_pid_in_group = GROUP_M * num_pid_n
    group_id = pid // num_pid_in_group
    first_pid_m = group_id * GROUP_M
    group_size_m = tl.minimum(num_pid_m - first_pid_m, GROUP_M)
    pid_m = first_pid_m + ((pid % num_pid_in_group) % group_size_m)
    pid_n = (pid % num_pid_in_group) // group_size_m

    row = pid_m * BM + tl.arange(0, BM)
    col = pid_n * BN + tl.arange(0, BN)
    acc = tl.zeros((BM, BN), dtype=tl.float32)
    ws = tl.load(WS) * INV_ASCALE
    a_base = (batch * M + row[:, None]) * K
    w_base = (batch * K) * N + col[None, :]
    for block in range(tl.cdiv(K, BK)):
        k = block * BK + tl.arange(0, BK)
        ma = (row[:, None] < M) & (k[None, :] < K)
        mw = (k[:, None] < K) & (col[None, :] < N)
        a = (tl.load(A + a_base + k[None, :], ma, 0.0) * ASCALE).to(tl.float16)
        wh = tl.load(WH + w_base + k[:, None] * N, mw, 0.0)
        acc = tl.dot(a, wh, acc)
    tl.store(Y + (batch * M + row[:, None]) * N + col[None, :], acc * ws, (row[:, None] < M) & (col[None, :] < N))


def _choose_gemm_tile(m, k, n, fast=False, device_index=None):
    if fast:
        if n <= 32:
            tile = (128, 32, 32, 4, 3) if m >= 4096 else (64, 32, 32, 4, 3)
        elif n % 128 == 0 and m >= 8192:
            tile = (128, 64 if k >= 64 else 32, 128, 8, 4)
        elif n % 64 == 0:
            tile = (128, 64 if k >= 64 else 32, 64, 4, 3) if m >= 4096 else (64, 32, 64, 4, 3)
        else:
            tile = (64, 32, 32, 4, 3)
    elif n <= 32 or (n % 64 != 0 and n % 32 == 0):
        tile = (128, 32, 32, 4, 3) if (m >= 50000 and n <= 32) else (64, 32, 32, 4, 3)
    elif k <= 32 and n >= 128 and m >= 50000:
        tile = (64, 32, 128, 4, 3)
    else:
        tile = (64, 32, 64, 4, 3)
    if _triton_hopper_single_stage(device_index):
        return (*tile[:4], 1)
    return tile


def _apply_fused3(x, planes, inverse, ascale):
    shape = x.shape
    if planes.ndim == 2:
        x3 = x.contiguous().reshape(1, -1, shape[-1])
        p3 = planes.unsqueeze(0)
    else:
        x3 = x.contiguous()
        p3 = planes
    G, M, K = x3.shape
    N = p3.shape[-1]
    out = x3.new_empty(G, M, N)
    if M > 0 and G > 0 and N > 0:
        bm, bk, bn, nw, ns = _choose_gemm_tile(M, K, N, fast=False, device_index=x.device.index)
        grid = (triton.cdiv(M, bm) * triton.cdiv(N, bn), G)
        _gemm3_fused_swiz[grid](x3, p3, inverse, out, M, K, N, ascale, 1.0 / ascale, bm, bk, bn, 8, num_warps=nw, num_stages=ns)
    return out.reshape(*shape[:-1], N)


def _apply_fast1(x, wh, inverse, ascale):
    shape = x.shape
    if wh.ndim == 2:
        x3 = x.contiguous().reshape(1, -1, shape[-1])
        w3 = wh.unsqueeze(0)
    else:
        x3 = x.contiguous()
        w3 = wh
    G, M, K = x3.shape
    N = w3.shape[-1]
    out = x3.new_empty(G, M, N)
    if M > 0 and G > 0 and N > 0:
        bm, bk, bn, nw, ns = _choose_gemm_tile(M, K, N, fast=True, device_index=x.device.index)
        grid = (triton.cdiv(M, bm) * triton.cdiv(N, bn), G)
        _gemm1_fp16_swiz[grid](x3, w3, inverse, out, M, K, N, ascale, 1.0 / ascale, bm, bk, bn, 8, num_warps=nw, num_stages=ns)
    return out.reshape(*shape[:-1], N)


class _OptProjStrictFn(torch.autograd.Function):
    @staticmethod
    def forward(ctx, x, planes, inv, rplanes, rinv):
        ctx.save_for_backward(rplanes, rinv)
        return _apply_fused3(x, planes, inv, 1.0)

    @staticmethod
    @_infer_once_differentiable
    def backward(ctx, g):
        rplanes, rinv = ctx.saved_tensors
        return _apply_fused3(g, rplanes, rinv, 16.0), None, None, None, None


class _OptProjFastFn(torch.autograd.Function):
    @staticmethod
    def forward(ctx, x, wh, inv, rwh, rinv):
        ctx.save_for_backward(rwh, rinv)
        return _apply_fast1(x, wh, inv, 1.0)

    @staticmethod
    @_infer_once_differentiable
    def backward(ctx, g):
        rwh, rinv = ctx.saved_tensors
        return _apply_fast1(g, rwh, rinv, 16.0), None, None, None, None


class FrozenSwiGLU(torch.nn.Module):
    """Frozen SwiGLU using L2-swizzled FP16x3 (strict) or FP16x1 (fast) linear maps."""
    def __init__(self, mlp, *, fast: bool = False):
        super().__init__()
        self.inp = FrozenProjection(mlp.inp.weight.T, mlp.inp.bias, fast=fast)
        self.out = FrozenProjection(mlp.out.weight.T, mlp.out.bias, fast=fast)
        self.expert = mlp.expert

    def forward(self, x, z=None):
        h = self.inp(x)
        if self.expert is not None:
            h = h + self.expert(x, z)
        a, b = h.chunk(2, -1)
        return self.out(torch.nn.functional.silu(a) * b)


def split_fp16_limbs(t: torch.Tensor):
    """Split a float32 constant matrix into (high_fp16, low_fp16 * 2048) exact FP16 limbs."""
    h = t.half()
    l = ((t - h.float()) * 2048.0).half()
    return h.contiguous(), l.contiguous()


@triton.jit
def _dot_pre_fp16x3(ah, al, b, bscale: tl.constexpr, inv_bscale: tl.constexpr):
    bs = b * bscale
    bh = bs.to(tl.float16)
    bl = ((bs - bh.to(tl.float32)) * 2048.0).to(tl.float16)
    hi = tl.dot(ah, bh)
    lo = tl.dot(al, bh)
    lo = tl.dot(ah, bl, lo)
    return (hi + lo * (1.0 / 2048.0)) * inv_bscale


@triton.jit
def _dot_pre_fp16x1(ah, b, bscale: tl.constexpr, inv_bscale: tl.constexpr):
    bh = (b * bscale).to(tl.float16)
    return tl.dot(ah, bh) * inv_bscale


@triton.jit
def _parity_fwd_opt(AB, Scalar, EI, OI, TEh, TEl, TOh, TOl, FEh, FEl, FOh, FOl, Y, EA, EB, OA, OB, Inv,
                    N: tl.constexpr, F: tl.constexpr, K: tl.constexpr, E: tl.constexpr, O: tl.constexpr, P: tl.constexpr,
                    Alpha: tl.constexpr, BE: tl.constexpr, BO: tl.constexpr, BP: tl.constexpr, BN: tl.constexpr,
                    FAST: tl.constexpr):
    col = tl.program_id(0) * BN + tl.arange(0, BN)
    e, o, p = tl.arange(0, BE), tl.arange(0, BO), tl.arange(0, BP)
    nf: tl.constexpr = N * F
    active = col < nf
    k_e, k_o = tl.load(EI + e, e < E, 0), tl.load(OI + o, o < O, 0)
    part = (col // F) * 2 * F + col % F
    ebase = k_e[:, None] * (2 * nf) + part[None, :]
    obase = k_o[:, None] * (2 * nf) + part[None, :]
    em = (e[:, None] < E) & active[None, :]
    om = (o[:, None] < O) & active[None, :]
    px = (p[:, None] < P) & active[None, :]
    m_pe = (p[:, None] < P) & (e[None, :] < E)
    m_po = (p[:, None] < P) & (o[None, :] < O)
    m_ep = (e[:, None] < E) & (p[None, :] < P)
    m_op = (o[:, None] < O) & (p[None, :] < P)
    teh = tl.load(TEh + p[:, None] * E + e[None, :], m_pe, 0.0).to(tl.float16)
    toh = tl.load(TOh + p[:, None] * O + o[None, :], m_po, 0.0).to(tl.float16)
    feh = tl.load(FEh + e[:, None] * P + p[None, :], m_ep, 0.0).to(tl.float16)
    foh = tl.load(FOh + o[:, None] * P + p[None, :], m_op, 0.0).to(tl.float16)

    a_e = tl.load(AB + ebase, em, 0.0)
    b_e = tl.load(AB + ebase + F, em, 0.0) + tl.where((e == 0)[:, None], tl.load(Scalar + col, active, 0.0)[None, :], 0.0)
    a_o = tl.load(AB + obase, om, 0.0)
    b_o = tl.load(AB + obase + F, om, 0.0)

    if FAST:
        ea = _dot_pre_fp16x1(teh, a_e, 1.0, 1.0)
        eb = _dot_pre_fp16x1(teh, b_e, 1.0, 1.0)
        oa = _dot_pre_fp16x1(toh, a_o, 1.0, 1.0)
        ob = _dot_pre_fp16x1(toh, b_o, 1.0, 1.0)
        projected_e = _dot_pre_fp16x1(feh, ea * eb + oa * ob, 1.0, 1.0)
        projected_o = _dot_pre_fp16x1(foh, ea * ob + oa * eb, 1.0, 1.0)
    else:
        tel = tl.load(TEl + p[:, None] * E + e[None, :], m_pe, 0.0).to(tl.float16)
        tol = tl.load(TOl + p[:, None] * O + o[None, :], m_po, 0.0).to(tl.float16)
        fel = tl.load(FEl + e[:, None] * P + p[None, :], m_ep, 0.0).to(tl.float16)
        fol = tl.load(FOl + o[:, None] * P + p[None, :], m_op, 0.0).to(tl.float16)
        ea = _dot_pre_fp16x3(teh, tel, a_e, 1.0, 1.0)
        eb = _dot_pre_fp16x3(teh, tel, b_e, 1.0, 1.0)
        oa = _dot_pre_fp16x3(toh, tol, a_o, 1.0, 1.0)
        ob = _dot_pre_fp16x3(toh, tol, b_o, 1.0, 1.0)
        projected_e = _dot_pre_fp16x3(feh, fel, ea * eb + oa * ob, 1.0, 1.0)
        projected_o = _dot_pre_fp16x3(foh, fol, ea * ob + oa * eb, 1.0, 1.0)

    if Alpha > 0.:
        inv = tl.rsqrt(1. + Alpha * (tl.sum(projected_e * projected_e, 0) + tl.sum(projected_o * projected_o, 0)))
        projected_e *= inv[None, :]
        projected_o *= inv[None, :]
        tl.store(Inv + col, inv, active)
    tl.store(Y + k_e[:, None] * nf + col[None, :], projected_e, em)
    tl.store(Y + k_o[:, None] * nf + col[None, :], projected_o, om)
    adr = p[:, None] * nf + col[None, :]
    tl.store(EA + adr, ea, px)
    tl.store(EB + adr, eb, px)
    tl.store(OA + adr, oa, px)
    tl.store(OB + adr, ob, px)


@triton.jit
def _parity_rev_opt(G, Y, EA, EB, OA, OB, Inv, EI, OI, TEh, TEl, TOh, TOl, FEh, FEl, FOh, FOl, DAB, DS,
                    N: tl.constexpr, F: tl.constexpr, K: tl.constexpr, E: tl.constexpr, O: tl.constexpr, P: tl.constexpr,
                    Alpha: tl.constexpr, BE: tl.constexpr, BO: tl.constexpr, BP: tl.constexpr, BN: tl.constexpr,
                    FAST: tl.constexpr):
    col = tl.program_id(0) * BN + tl.arange(0, BN)
    e, o, p = tl.arange(0, BE), tl.arange(0, BO), tl.arange(0, BP)
    nf: tl.constexpr = N * F
    active = col < nf
    ke, ko = tl.load(EI + e, e < E, 0), tl.load(OI + o, o < O, 0)
    em = (e[:, None] < E) & active[None, :]
    om = (o[:, None] < O) & active[None, :]
    adi = ke[:, None] * nf + col[None, :]
    ado = ko[:, None] * nf + col[None, :]
    ge, go = tl.load(G + adi, em, 0.0), tl.load(G + ado, om, 0.0)
    if Alpha > 0.:
        ye, yo = tl.load(Y + adi, em, 0.0), tl.load(Y + ado, om, 0.0)
        strength = Alpha * (tl.sum(ye * ge, 0) + tl.sum(yo * go, 0))
        inv = tl.load(Inv + col, active, 0.0)
        ge = (ge - ye * strength[None, :]) * inv[None, :]
        go = (go - yo * strength[None, :]) * inv[None, :]
    m_pe = (p[:, None] < P) & (e[None, :] < E)
    m_po = (p[:, None] < P) & (o[None, :] < O)
    m_ep = (e[:, None] < E) & (p[None, :] < P)
    m_op = (o[:, None] < O) & (p[None, :] < P)
    feh_t = tl.load(FEh + e[None, :] * P + p[:, None], m_pe, 0.0).to(tl.float16)
    foh_t = tl.load(FOh + o[None, :] * P + p[:, None], m_po, 0.0).to(tl.float16)
    teh_t = tl.load(TEh + p[None, :] * E + e[:, None], m_ep, 0.0).to(tl.float16)
    toh_t = tl.load(TOh + p[None, :] * O + o[:, None], m_op, 0.0).to(tl.float16)
    adr = p[:, None] * nf + col[None, :]
    pm = (p[:, None] < P) & active[None, :]
    ea, eb = tl.load(EA + adr, pm, 0.0), tl.load(EB + adr, pm, 0.0)
    oa, ob = tl.load(OA + adr, pm, 0.0), tl.load(OB + adr, pm, 0.0)

    if FAST:
        pe = _dot_pre_fp16x1(feh_t, ge, 16.0, 1.0 / 16.0)
        po = _dot_pre_fp16x1(foh_t, go, 16.0, 1.0 / 16.0)
        dae = _dot_pre_fp16x1(teh_t, pe * eb + po * ob, 16.0, 1.0 / 16.0)
        dbe = _dot_pre_fp16x1(teh_t, pe * ea + po * oa, 16.0, 1.0 / 16.0)
        dao = _dot_pre_fp16x1(toh_t, pe * ob + po * eb, 16.0, 1.0 / 16.0)
        dbo = _dot_pre_fp16x1(toh_t, pe * oa + po * ea, 16.0, 1.0 / 16.0)
    else:
        fel_t = tl.load(FEl + e[None, :] * P + p[:, None], m_pe, 0.0).to(tl.float16)
        fol_t = tl.load(FOl + o[None, :] * P + p[:, None], m_po, 0.0).to(tl.float16)
        tel_t = tl.load(TEl + p[None, :] * E + e[:, None], m_ep, 0.0).to(tl.float16)
        tol_t = tl.load(TOl + p[None, :] * O + o[:, None], m_op, 0.0).to(tl.float16)
        pe = _dot_pre_fp16x3(feh_t, fel_t, ge, 16.0, 1.0 / 16.0)
        po = _dot_pre_fp16x3(foh_t, fol_t, go, 16.0, 1.0 / 16.0)
        dae = _dot_pre_fp16x3(teh_t, tel_t, pe * eb + po * ob, 16.0, 1.0 / 16.0)
        dbe = _dot_pre_fp16x3(teh_t, tel_t, pe * ea + po * oa, 16.0, 1.0 / 16.0)
        dao = _dot_pre_fp16x3(toh_t, tol_t, pe * ob + po * eb, 16.0, 1.0 / 16.0)
        dbo = _dot_pre_fp16x3(toh_t, tol_t, pe * oa + po * ea, 16.0, 1.0 / 16.0)

    part = (col // F) * 2 * F + col % F
    ebase = ke[:, None] * 2 * nf + part[None, :]
    obase = ko[:, None] * 2 * nf + part[None, :]
    tl.store(DAB + ebase, dae, em)
    tl.store(DAB + ebase + F, dbe, em)
    tl.store(DAB + obase, dao, om)
    tl.store(DAB + obase + F, dbo, om)
    tl.store(DS + col, tl.sum(tl.where(e[:, None] == 0, dbe, 0.0), 0), active)


class AntipodalGridOpt(torch.autograd.Function):
    """Prepacked FP16x3 (strict) or FP16x1 (fast) Lebedev quadrature with fused output bound."""
    @staticmethod
    def forward(ctx, ab, scalar, ei, oi, teh, tel, toh, tol, feh, fel, foh, fol, alpha, fast):
        bn = 64
        k, n, twice = ab.shape
        f, p = twice // 2, len(teh)
        y = ab.new_empty(k, n, f)
        ea, eb, oa, ob = (ab.new_empty(p, n * f) for _ in range(4))
        inv = ab.new_empty(n * f)
        opts = (n, f, k, len(ei), len(oi), p, alpha,
                max(16, triton.next_power_of_2(len(ei))), max(16, triton.next_power_of_2(len(oi))),
                max(16, triton.next_power_of_2(p)), bn, bool(fast))
        _parity_fwd_opt[(triton.cdiv(n * f, bn),)](
            ab.contiguous(), scalar.contiguous(), ei, oi, teh, tel, toh, tol, feh, fel, foh, fol,
            y, ea, eb, oa, ob, inv, *opts, num_warps=4)
        ctx.save_for_backward(y, ea, eb, oa, ob, inv, ei, oi, teh, tel, toh, tol, feh, fel, foh, fol)
        ctx.opts = opts
        return y

    @staticmethod
    @_infer_once_differentiable
    def backward(ctx, grad):
        k, n, f = grad.shape
        dab, ds = grad.new_empty(k, n, 2 * f), grad.new_empty(n, f)
        _parity_rev_opt[(triton.cdiv(n * f, ctx.opts[-2]),)](
            grad.contiguous(), *ctx.saved_tensors, dab, ds, *ctx.opts, num_warps=4)
        return dab, ds, *(None for _ in range(len(ctx.needs_input_grad) - 2))
