"""Unbiased stochastic-rounding (SR) quantization primitives for HyDeNovo-1.0.

Implements mathematically unbiased stochastic rounding (E[SR(x)] = x) across:
  - IEEE/OCP FP8 E4M3 (normals, subnormals, and power-of-two boundaries)
  - Symmetric per-channel / per-token INT8 and group-wise INT4
  - Bit-level FP32 -> BF16 rounding

Supports runtime switching from stochastic rounding to deterministic round-to-nearest-even
(RTNE) during final cooldown steps without recompiling or altering state_dict keys.
"""
from __future__ import annotations

import re
import types
from typing import Any

import torch
import torch.nn as nn
import torch.nn.functional as F
from torch import Tensor

FP8_E4M3_MAX = 448.0
FP8_E4M3_MIN_NORMAL = 2.0**-6  # 0.015625
FP8_E4M3_SUBNORMAL_STEP = 2.0**-9  # 0.001953125

SUPPORTED_QUANT_MODES = ("bf16", "fp8_e4m3", "int8_w8a8", "int4_w4a16", "int4_w4a8")

_DEFAULT_TRUNK_PATTERNS = (
    re.compile(r"(?:^|\.)transformer_layers\.\d+\."),
    re.compile(r"(?:^|\.)pair_update_layers\.\d+\."),
    re.compile(r"(?:^|\.)transition_c_\d+\."),
)
_DEFAULT_TRUNK_EXCLUDE = (
    "init_repr_factory",
    "cond_factory",
    "pair_rep_factory",
    "latent_decoder_mean_n_log_scale",
    "logit_linear",
    "struct_linear",
    "atom_presence_linear",
    "ca_linear",
    "local_latents_linear",
    "nm_zhead",
    "func_embed",
    "func_head",
    "site_head",
    "vf_align",
)


def _quant_fp8_e4m3_sr_scaled(x_scaled: Tensor) -> Tensor:
    """Exact unbiased stochastic rounding of pre-scaled FP32 tensor in [-448, 448] to float8_e4m3fn."""
    sign = torch.sign(x_scaled)
    ax = x_scaled.abs().clamp(max=FP8_E4M3_MAX)
    exp = torch.floor(torch.log2(ax.clamp(min=FP8_E4M3_MIN_NORMAL)))
    step = torch.where(
        ax >= FP8_E4M3_MIN_NORMAL,
        torch.exp2(exp - 3.0),
        torch.full_like(ax, FP8_E4M3_SUBNORMAL_STEP),
    )
    q_lo = torch.floor(ax / step) * step
    q_hi = (q_lo + step).clamp(max=FP8_E4M3_MAX)
    frac = ((ax - q_lo) / step).clamp(0.0, 1.0)
    ax_q = torch.where(torch.rand_like(frac) < frac, q_hi, q_lo)
    return (sign * ax_q).to(torch.float8_e4m3fn)


def fake_quant_fp8_e4m3_rowwise(x: Tensor, use_sr: bool | Tensor = True) -> Tensor:
    """Row-wise (last-dim) FP8 E4M3 fake quantization with stochastic rounding (or RTNE) + STE."""
    xf = x.float()
    amax = xf.abs().amax(dim=-1, keepdim=True).clamp(min=1e-12)
    scale = amax * (1.0 / FP8_E4M3_MAX)
    x_s = (xf * (FP8_E4M3_MAX / amax)).clamp(-FP8_E4M3_MAX, FP8_E4M3_MAX)
    if isinstance(use_sr, torch.Tensor):
        qf = torch.where(use_sr, _quant_fp8_e4m3_sr_scaled(x_s).float(), x_s.to(torch.float8_e4m3fn).float())
    else:
        qf = (_quant_fp8_e4m3_sr_scaled(x_s) if use_sr else x_s.to(torch.float8_e4m3fn)).float()
    dq = (qf * scale).to(x.dtype)
    return x + (dq - x).detach()


def fake_quant_fp8_e4m3_weight_per_channel(w: Tensor, use_sr: bool | Tensor = True) -> Tensor:
    """Per-output-channel FP8 E4M3 fake quantization with stochastic rounding (or RTNE) + STE."""
    wf = w.float()
    amax = wf.abs().amax(dim=1, keepdim=True).clamp(min=1e-12)
    scale = amax * (1.0 / FP8_E4M3_MAX)
    w_s = (wf * (FP8_E4M3_MAX / amax)).clamp(-FP8_E4M3_MAX, FP8_E4M3_MAX)
    if isinstance(use_sr, torch.Tensor):
        qf = torch.where(use_sr, _quant_fp8_e4m3_sr_scaled(w_s).float(), w_s.to(torch.float8_e4m3fn).float())
    else:
        qf = (_quant_fp8_e4m3_sr_scaled(w_s) if use_sr else w_s.to(torch.float8_e4m3fn)).float()
    dq = (qf * scale).to(w.dtype)
    return w + (dq - w).detach()


def fake_quant_int_sr(
    x: Tensor,
    bits: int = 8,
    dim: int = -1,
    use_sr: bool | Tensor = True,
) -> Tensor:
    """Symmetric per-channel/per-row INT8 (Qmax=127) or INT4 (Qmax=7) SR fake-quant + STE."""
    qmax = float((1 << (bits - 1)) - 1)
    xf = x.float()
    amax = xf.abs().amax(dim=dim, keepdim=True).clamp(min=1e-12)
    scale = amax / qmax
    x_s = (xf / scale).clamp(-qmax, qmax)
    if isinstance(use_sr, torch.Tensor):
        q_lo = torch.floor(x_s)
        p_up = (x_s - q_lo).clamp(0.0, 1.0)
        q_sr = (q_lo + (torch.rand_like(p_up) < p_up).to(x_s.dtype)).clamp(-qmax, qmax)
        q = torch.where(use_sr, q_sr, torch.round(x_s))
    elif use_sr:
        q_lo = torch.floor(x_s)
        p_up = (x_s - q_lo).clamp(0.0, 1.0)
        q = (q_lo + (torch.rand_like(p_up) < p_up).to(x_s.dtype)).clamp(-qmax, qmax)
    else:
        q = torch.round(x_s)
    dq = (q * scale).to(x.dtype)
    return x + (dq - x).detach()


def fake_quant_int_groupwise_sr(
    w: Tensor,
    bits: int = 4,
    group_size: int = 128,
    use_sr: bool | Tensor = True,
) -> Tensor:
    """Symmetric group-wise integer fake quantization with stochastic rounding + STE."""
    out_f, in_f = w.shape
    if group_size <= 0 or in_f % group_size != 0:
        return fake_quant_int_sr(w, bits=bits, dim=-1, use_sr=use_sr)
    w_g = w.view(out_f, in_f // group_size, group_size)
    q_g = fake_quant_int_sr(w_g, bits=bits, dim=-1, use_sr=use_sr)
    return q_g.view(out_f, in_f)


def stochastic_round_bf16(x: Tensor) -> Tensor:
    """Bit-level unbiased FP32 -> BF16 stochastic rounding."""
    xf = x.float().contiguous()
    bits = xf.view(torch.int32)
    rand16 = torch.randint(0, 65536, xf.shape, device=xf.device, dtype=torch.int32)
    is_finite = torch.isfinite(xf)
    rounded_bits = (bits + rand16) & (~0xFFFF)
    out = torch.where(is_finite, rounded_bits.view(torch.float32), xf)
    return out.to(torch.bfloat16)


def is_trunk_linear_eligible(name: str, mod: nn.Module, *, min_dim: int = 64) -> bool:
    """Return True if ``mod`` is an eligible trunk Linear layer for QAT/PTQ."""
    if not isinstance(mod, nn.Linear):
        return False
    if min(mod.in_features, mod.out_features) < min_dim:
        return False
    if any(ex in name for ex in _DEFAULT_TRUNK_EXCLUDE):
        return False
    return any(pat.search(name) for pat in _DEFAULT_TRUNK_PATTERNS)


_SR_QAT_SUBCLASS_CACHE: dict[type, type] = {}


def _make_fp8_sr_subclass(base_cls: type[nn.Linear]) -> type[nn.Linear]:
    if base_cls in _SR_QAT_SUBCLASS_CACHE:
        return _SR_QAT_SUBCLASS_CACHE[base_cls]

    class FP8SRQATLinear(base_cls):  # type: ignore[misc,valid-type]
        _fp8_qat_enabled: bool = True
        _fp8_sr_enabled: bool = True

        def forward(self, input: Tensor) -> Tensor:  # noqa: A002
            if not getattr(self, "_fp8_qat_enabled", True):
                return F.linear(input, self.weight, self.bias)
            if self.training:
                sr_flag = getattr(self, "_fp8_sr_flag", None)
                sr: bool | Tensor = (
                    sr_flag if isinstance(sr_flag, torch.Tensor) else bool(getattr(self, "_fp8_sr_enabled", True))
                )
            else:
                sr = False
            x_q = fake_quant_fp8_e4m3_rowwise(input, use_sr=sr)
            w_q = fake_quant_fp8_e4m3_weight_per_channel(self.weight, use_sr=sr)
            return F.linear(x_q, w_q, self.bias)

    FP8SRQATLinear.__name__ = f"FP8SRQAT_{base_cls.__name__}"
    FP8SRQATLinear.__qualname__ = FP8SRQATLinear.__name__
    _SR_QAT_SUBCLASS_CACHE[base_cls] = FP8SRQATLinear
    return FP8SRQATLinear


def apply_fp8_qat_sr(
    nn_mod: nn.Module,
    *,
    sr_enabled: bool = True,
    min_dim: int = 64,
) -> list[str]:
    """Attach FP8 E4M3 stochastic-rounding QAT to eligible trunk nn.Linear modules in-place."""
    converted: list[str] = []
    for name, mod in nn_mod.named_modules():
        if is_trunk_linear_eligible(name, mod, min_dim=min_dim):
            if not getattr(mod, "_is_fp8_qat_sr", False):
                orig_cls = type(mod)
                mod.__class__ = _make_fp8_sr_subclass(orig_cls)
                mod._fp8_qat_orig_cls = orig_cls
                mod._is_fp8_qat_sr = True
            mod._fp8_qat_enabled = True
            mod._fp8_sr_enabled = bool(sr_enabled)
            if "_fp8_sr_flag" not in mod._buffers:
                mod.register_buffer(
                    "_fp8_sr_flag",
                    torch.tensor(bool(sr_enabled), dtype=torch.bool, device=mod.weight.device),
                    persistent=False,
                )
            else:
                mod._fp8_sr_flag.fill_(bool(sr_enabled))
            converted.append(name)
    return sorted(converted)


def set_qat_sr_mode(nn_mod: nn.Module, *, qat_enabled: bool = True, sr_enabled: bool = True) -> int:
    """Toggle FP8 SR-QAT vs. deterministic RTNE cooldown without changing state_dict keys."""
    n = 0
    for mod in nn_mod.modules():
        if getattr(mod, "_is_fp8_qat_sr", False):
            mod._fp8_qat_enabled = bool(qat_enabled)
            mod._fp8_sr_enabled = bool(sr_enabled)
            flag = mod._buffers.get("_fp8_sr_flag") if hasattr(mod, "_buffers") else None
            if isinstance(flag, torch.Tensor):
                flag.fill_(bool(sr_enabled))
            n += 1
    return n


def apply_ptq_or_qat(
    model: nn.Module,
    mode: str = "bf16",
    *,
    group_size: int = 128,
    min_dim: int = 64,
    sr_enabled: bool = False,
) -> dict[str, Any]:
    """Patch eligible trunk Linear layers in-place for BF16/FP8/INT8/INT4 execution."""
    mode = str(mode).lower().strip()
    if mode not in SUPPORTED_QUANT_MODES:
        raise ValueError(f"Unknown quant mode {mode!r}; supported: {SUPPORTED_QUANT_MODES}")

    remove_fake_quant(model)
    total_params = sum(p.numel() for p in model.parameters())
    if mode == "bf16":
        return {
            "mode": "bf16",
            "quantized_linears": 0,
            "total_params": total_params,
            "quantized_param_frac": 0.0,
        }

    def _make_forward():
        if mode == "fp8_e4m3":
            def _fwd(self: nn.Linear, x: Tensor) -> Tensor:
                sr = sr_enabled and self.training
                return F.linear(
                    fake_quant_fp8_e4m3_rowwise(x, use_sr=sr),
                    fake_quant_fp8_e4m3_weight_per_channel(self.weight, use_sr=sr),
                    self.bias,
                )
            return _fwd
        if mode == "int8_w8a8":
            def _fwd(self: nn.Linear, x: Tensor) -> Tensor:
                sr = sr_enabled and self.training
                return F.linear(
                    fake_quant_int_sr(x, bits=8, dim=-1, use_sr=sr),
                    fake_quant_int_sr(self.weight, bits=8, dim=-1, use_sr=sr),
                    self.bias,
                )
            return _fwd
        if mode == "int4_w4a16":
            def _fwd(self: nn.Linear, x: Tensor) -> Tensor:
                sr = sr_enabled and self.training
                return F.linear(
                    x,
                    fake_quant_int_groupwise_sr(self.weight, bits=4, group_size=group_size, use_sr=sr),
                    self.bias,
                )
            return _fwd
        def _fwd(self: nn.Linear, x: Tensor) -> Tensor:
            sr = sr_enabled and self.training
            return F.linear(
                fake_quant_int_sr(x, bits=8, dim=-1, use_sr=sr),
                fake_quant_int_groupwise_sr(self.weight, bits=4, group_size=group_size, use_sr=sr),
                self.bias,
            )
        return _fwd

    fn = _make_forward()
    n_quant = 0
    quant_params = 0
    for name, mod in model.named_modules():
        if is_trunk_linear_eligible(name, mod, min_dim=min_dim):
            mod._qat_orig_forward = mod.forward  # type: ignore[attr-defined]
            mod.forward = types.MethodType(fn, mod)  # type: ignore[method-assign]
            mod._qat_mode = mode  # type: ignore[attr-defined]
            n_quant += 1
            quant_params += mod.weight.numel()

    return {
        "mode": mode,
        "group_size": group_size,
        "min_dim": min_dim,
        "quantized_linears": n_quant,
        "quantized_params": quant_params,
        "total_params": total_params,
        "quantized_param_frac": round(quant_params / max(total_params, 1), 4),
    }


def remove_fake_quant(model: nn.Module) -> int:
    """Restore original nn.Linear.forward on every patched module."""
    restored = 0
    for _, mod in model.named_modules():
        if hasattr(mod, "_qat_orig_forward"):
            mod.forward = mod._qat_orig_forward  # type: ignore[method-assign]
            delattr(mod, "_qat_orig_forward")
            if hasattr(mod, "_qat_mode"):
                delattr(mod, "_qat_mode")
            restored += 1
    return restored
