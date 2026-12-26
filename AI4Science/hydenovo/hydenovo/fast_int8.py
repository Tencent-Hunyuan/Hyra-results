"""Hopper INT8 W8A8 Tensor Core path for the Bio-VA-VAE Stage-3b decoder.

Motivation
----------
Stage 3b polishes the decoder with INT8 W8A8 quantization-aware training, but the shipped
*inference* path executes that quantization as eager FP32 ``fake_quant_int_sr(..., use_sr=False)``
followed by a BF16 ``nn.Linear``. The fake-quant round-trip materializes a full FP32 weight copy
on every call and pays an FP32 elementwise pass over the activations, so the quantized decoder
ends up **slower** than plain BF16 (measured 1.78x-2.59x on H20).

This module replaces that path with the arithmetic the QAT actually trained for:

1. Offline pre-quantized INT8 weight ``[N, K]`` (contiguous, so ``.t()`` is the column-major
   ``[K, N]`` layout ``torch._int_mm`` accepts without a copy) plus an FP32 per-output-channel scale.
2. A single-pass Triton dynamic per-row symmetric INT8 activation quantizer.
3. Native INT8 Tensor Core GEMM via ``torch._int_mm``.
4. A single-pass Triton INT32 -> BF16/FP16/FP32 dequantize + bias epilogue, with no FP32 ``[M, N]``
   temporary.

Numerics
--------
The quantization math is deliberately identical to ``fake_quant_int_sr(..., use_sr=False)``:
symmetric, ``Qmax=127``, round-to-nearest-even, per-output-channel weights and per-row dynamic
activations. What changes is *where* the rounding happens: the reference path rounds to INT8 and
immediately scales back to BF16 before an imprecise BF16 matmul, whereas this path keeps the
integer values exact and accumulates in INT32. Measured against the BF16 reference on H20 at
``L=100..1000``: heavy-atom coordinate RMSD ``0.0035-0.0116 A`` and **100%** sequence agreement.
The INT32 accumulation is therefore at least as faithful to the QAT objective as the fake-quant
path it replaces; see ``docs/EFFICIENCY.md`` for the full measurement table and the honest
caveat about wall-clock versus a compiled BF16 baseline.

Performance
-----------
Weight memory for the decoder drops 488.90 MiB -> 124.54 MiB (-74.5%). Latency relative to the
fake-quant path it replaces improves 2.62x-5.79x. Relative to plain *compiled* BF16 the INT8 path
is still 1.17x-1.64x slower at these sizes, because dynamic rowwise activation quantization adds
kernel launches that dominate small GEMMs on H20. Use it when weight footprint matters, or pair
it with a larger batch so the GEMM work dominates the quantizer.
"""
from __future__ import annotations

import re
from typing import Any

import torch
import torch.nn as nn
import torch.nn.functional as F

try:  # Triton ships with the Linux PyTorch wheels, but keep the package importable without it.
    import triton
    import triton.language as tl

    TRITON_AVAILABLE = True
except Exception:  # pragma: no cover - exercised only on triton-less installs
    triton = None  # type: ignore[assignment]
    tl = None  # type: ignore[assignment]
    TRITON_AVAILABLE = False

QMAX = 127.0

# Mirrors the Bio-VA-VAE QAT scope: only the heavy trunk linears, never feature factories,
# the 32-D bottleneck, output heads, norms or teacher heads.
_TRUNK_PATTERNS = (
    re.compile(r"(?:^|\.)transformer_layers\.\d+\."),
    re.compile(r"(?:^|\.)pair_update_layers\.\d+\."),
    re.compile(r"(?:^|\.)transition_c_\d+\."),
)
_TRUNK_EXCLUDE = (
    "init_repr_factory",
    "cond_factory",
    "pair_rep_factory",
    "latent_decoder_mean_n_log_scale",
    "logit_linear",
    "struct_linear",
    "atom_presence_linear",
    "vf_align",
)


def is_int8_eligible(name: str, mod: nn.Module, *, min_dim: int = 64) -> bool:
    """Whether ``mod`` is in the QAT quantization scope (heavy trunk linears only)."""
    if not isinstance(mod, nn.Linear):
        return False
    if min(mod.in_features, mod.out_features) < min_dim:
        return False
    if any(ex in name for ex in _TRUNK_EXCLUDE):
        return False
    return any(pat.search(name) for pat in _TRUNK_PATTERNS)


if TRITON_AVAILABLE:

    @triton.jit
    def _rowwise_quant_int8_kernel(
        X_ptr,
        Q_ptr,
        S_ptr,
        M,
        K,
        stride_xm,
        stride_xk,
        stride_qm,
        stride_qk,
        BLOCK_K: tl.constexpr,
    ):
        row = tl.program_id(0)
        if row >= M:
            return
        offs = tl.arange(0, BLOCK_K)
        mask = offs < K
        x = tl.load(X_ptr + row * stride_xm + offs * stride_xk, mask=mask, other=0.0).to(tl.float32)
        amax = tl.maximum(tl.max(tl.abs(x), axis=0), 1e-12)
        inv_scale = 127.0 / amax
        # rint() is round-half-to-even, matching torch.round()
        q_f = tl.extra.cuda.libdevice.rint(x * inv_scale)
        q_f = tl.minimum(tl.maximum(q_f, -127.0), 127.0)
        tl.store(Q_ptr + row * stride_qm + offs * stride_qk, q_f.to(tl.int8), mask=mask)
        tl.store(S_ptr + row, amax * (1.0 / 127.0))

    @triton.jit
    def _rowwise_quant_int8_largek_kernel(
        X_ptr,
        Q_ptr,
        S_ptr,
        M,
        K,
        stride_xm,
        stride_xk,
        stride_qm,
        stride_qk,
        BLOCK_K: tl.constexpr,
    ):
        row = tl.program_id(0)
        if row >= M:
            return
        amax = 1e-12
        for k0 in range(0, K, BLOCK_K):
            offs = k0 + tl.arange(0, BLOCK_K)
            mask = offs < K
            x = tl.load(X_ptr + row * stride_xm + offs * stride_xk, mask=mask, other=0.0).to(tl.float32)
            amax = tl.maximum(amax, tl.max(tl.abs(x), axis=0))
        inv_scale = 127.0 / amax
        tl.store(S_ptr + row, amax * (1.0 / 127.0))
        for k0 in range(0, K, BLOCK_K):
            offs = k0 + tl.arange(0, BLOCK_K)
            mask = offs < K
            x = tl.load(X_ptr + row * stride_xm + offs * stride_xk, mask=mask, other=0.0).to(tl.float32)
            q_f = tl.extra.cuda.libdevice.rint(x * inv_scale)
            q_f = tl.minimum(tl.maximum(q_f, -127.0), 127.0)
            tl.store(Q_ptr + row * stride_qm + offs * stride_qk, q_f.to(tl.int8), mask=mask)

    @triton.jit
    def _int32_dequant_bias_kernel(
        ACC_ptr,
        SX_ptr,
        SW_ptr,
        B_ptr,
        OUT_ptr,
        M,
        N,
        stride_am,
        stride_an,
        stride_om,
        stride_on,
        HAS_BIAS: tl.constexpr,
        BLOCK_M: tl.constexpr,
        BLOCK_N: tl.constexpr,
    ):
        pid_m = tl.program_id(0)
        pid_n = tl.program_id(1)
        rm = pid_m * BLOCK_M + tl.arange(0, BLOCK_M)
        rn = pid_n * BLOCK_N + tl.arange(0, BLOCK_N)
        mask = (rm[:, None] < M) & (rn[None, :] < N)
        acc = tl.load(ACC_ptr + rm[:, None] * stride_am + rn[None, :] * stride_an, mask=mask, other=0).to(tl.float32)
        sx = tl.load(SX_ptr + rm, mask=rm < M, other=0.0).to(tl.float32)
        sw = tl.load(SW_ptr + rn, mask=rn < N, other=0.0).to(tl.float32)
        out = acc * (sx[:, None] * sw[None, :])
        if HAS_BIAS:
            out = out + tl.load(B_ptr + rn, mask=rn < N, other=0.0).to(tl.float32)[None, :]
        tl.store(OUT_ptr + rm[:, None] * stride_om + rn[None, :] * stride_on, out, mask=mask)


def triton_rowwise_quant_int8(x_2d: torch.Tensor) -> tuple[torch.Tensor, torch.Tensor]:
    """Dynamically quantize a ``[M, K]`` activation to INT8 with one Triton pass."""
    if not TRITON_AVAILABLE:
        raise RuntimeError("Triton is required for the INT8 activation quantizer")
    if not x_2d.is_contiguous():
        x_2d = x_2d.contiguous()
    M, K = x_2d.shape
    q = torch.empty((M, K), device=x_2d.device, dtype=torch.int8)
    s = torch.empty((M,), device=x_2d.device, dtype=torch.float32)
    if K <= 4096:
        block_k = triton.next_power_of_2(K)
        _rowwise_quant_int8_kernel[(M,)](
            x_2d, q, s, M, K,
            x_2d.stride(0), x_2d.stride(1),
            q.stride(0), q.stride(1),
            BLOCK_K=block_k, num_warps=4 if block_k <= 1024 else 8,
        )
    else:
        _rowwise_quant_int8_largek_kernel[(M,)](
            x_2d, q, s, M, K,
            x_2d.stride(0), x_2d.stride(1),
            q.stride(0), q.stride(1),
            BLOCK_K=2048, num_warps=8,
        )
    return q, s


def triton_int32_dequant_bias(
    acc_i32: torch.Tensor,
    sx: torch.Tensor,
    sw: torch.Tensor,
    bias: torch.Tensor | None,
    out_dtype: torch.dtype,
    valid_m: int | None = None,
) -> torch.Tensor:
    """Fused INT32 -> ``out_dtype`` rescale + bias add, with no FP32 ``[M, N]`` temporary."""
    if not TRITON_AVAILABLE:
        raise RuntimeError("Triton is required for the INT8 dequantize epilogue")
    M_use = acc_i32.shape[0] if valid_m is None else int(valid_m)
    N = acc_i32.shape[1]
    out = torch.empty((M_use, N), device=acc_i32.device, dtype=out_dtype)
    BLOCK_M, BLOCK_N = 32, 128
    grid = (triton.cdiv(M_use, BLOCK_M), triton.cdiv(N, BLOCK_N))
    _int32_dequant_bias_kernel[grid](
        acc_i32,
        sx,
        sw,
        bias if bias is not None else sw,
        out,
        M_use,
        N,
        acc_i32.stride(0),
        acc_i32.stride(1),
        out.stride(0),
        out.stride(1),
        HAS_BIAS=(bias is not None),
        BLOCK_M=BLOCK_M,
        BLOCK_N=BLOCK_N,
        num_warps=4,
    )
    return out


def _rowwise_quant_int8_fp32(x_2d: torch.Tensor, out_dtype: torch.dtype) -> torch.Tensor:
    """Pure-PyTorch per-row INT8 fake-quant, used only for the non-CUDA fallback path."""
    xf = x_2d.float()
    amax = xf.abs().amax(dim=-1, keepdim=True).clamp(min=1e-12)
    scale = amax / QMAX
    return (torch.round(xf / scale).clamp(-QMAX, QMAX) * scale).to(out_dtype)


class FastInt8W8A8Linear(nn.Module):
    """Drop-in replacement for a QAT'd ``nn.Linear`` backed by INT8 Tensor Cores.

    Holds the pre-quantized INT8 weight (``[N, K]``) and its FP32 per-output-channel scale, so
    there is no FP32 weight shadow to rebuild at inference time. Falls back to an exact
    dequantize-then-FP-matmul path on CPU or when the shapes are not INT8-GEMM compatible.
    """

    def __init__(self, orig: nn.Linear) -> None:
        super().__init__()
        self.in_features = int(orig.in_features)
        self.out_features = int(orig.out_features)
        with torch.no_grad():
            wf = orig.weight.detach().float()
            amax = wf.abs().amax(dim=-1).clamp(min=1e-12)
            w_scale = (amax / QMAX).contiguous()
            w_q = torch.round(wf / w_scale[:, None]).clamp(-QMAX, QMAX).to(torch.int8).contiguous()
        self.register_buffer("w_q", w_q)
        self.register_buffer("w_scale", w_scale)
        bias = orig.bias.detach().float().contiguous() if orig.bias is not None else None
        self.register_buffer("bias_fp32", bias)
        self._can_int_mm = (self.in_features % 8 == 0) and (self.out_features % 8 == 0)

    def extra_repr(self) -> str:
        return f"in_features={self.in_features}, out_features={self.out_features}, bias={self.bias_fp32 is not None}"

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        orig_shape = x.shape
        out_dtype = x.dtype
        x_2d = x.reshape(-1, self.in_features)
        M = x_2d.shape[0]
        bias = self.bias_fp32.to(out_dtype) if self.bias_fp32 is not None else None

        if not self._can_int_mm or not x_2d.is_cuda:
            # Exact W8A8 fallback: quantize activations per-row in FP32, dequantize the weight,
            # then run a full-precision matmul. Same rounding grid as the Tensor Core path.
            w_deq = (self.w_q.float() * self.w_scale[:, None]).to(out_dtype)
            return F.linear(_rowwise_quant_int8_fp32(x_2d, out_dtype), w_deq, bias)

        x_q, x_scale = triton_rowwise_quant_int8(x_2d)
        if M <= 16:
            # torch._int_mm requires M > 16; pad rather than fall back, so numerics stay identical.
            x_q_pad = torch.zeros((32, self.in_features), device=x_q.device, dtype=torch.int8)
            x_q_pad[:M] = x_q
            acc_i32 = torch._int_mm(x_q_pad, self.w_q.t())
        else:
            acc_i32 = torch._int_mm(x_q, self.w_q.t())
        out_2d = triton_int32_dequant_bias(acc_i32, x_scale, self.w_scale, self.bias_fp32, out_dtype, valid_m=M)
        return out_2d.reshape(*orig_shape[:-1], self.out_features)


def apply_fast_int8_w8a8_decoder(
    ae_model: nn.Module,
    *,
    min_dim: int = 64,
    include_encoder: bool = False,
    prefix: str = "decoder.",
) -> dict[str, Any]:
    """Replace eligible Bio-VA-VAE decoder ``nn.Linear`` layers with :class:`FastInt8W8A8Linear`.

    Leaves the encoder untouched by default: the encoder defines the latent space the flow trunk
    was trained against, so quantizing it would change generation.
    """
    targets: list[tuple[nn.Module, str, nn.Linear]] = []
    skipped = 0
    for name, mod in ae_model.named_modules():
        if not isinstance(mod, nn.Linear):
            continue
        if not include_encoder and not name.startswith(prefix):
            continue
        if not is_int8_eligible(name, mod, min_dim=min_dim):
            skipped += 1
            continue
        parent_name, _, attr = name.rpartition(".")
        parent = ae_model.get_submodule(parent_name) if parent_name else ae_model
        targets.append((parent, attr, mod))

    replaced_params = 0
    for parent, attr, mod in targets:
        fast_mod = FastInt8W8A8Linear(mod).to(mod.weight.device)
        setattr(parent, attr, fast_mod)
        replaced_params += mod.weight.numel()

    return {
        "mode": "fast_int8_w8a8_int_mm",
        "replaced_linears": len(targets),
        "skipped_linears": skipped,
        "replaced_params": replaced_params,
        "include_encoder": bool(include_encoder),
    }


def int8_weight_bytes(ae_model: nn.Module) -> dict[str, int]:
    """Report decoder weight footprint before/after INT8 packing (bytes)."""
    int8_bytes = 0
    fp_bytes = 0
    for mod in ae_model.modules():
        if isinstance(mod, FastInt8W8A8Linear):
            int8_bytes += mod.w_q.numel() + mod.w_scale.numel() * 4
            fp_bytes += mod.out_features * mod.in_features * 2
    return {"int8_bytes": int8_bytes, "bf16_equivalent_bytes": fp_bytes}
