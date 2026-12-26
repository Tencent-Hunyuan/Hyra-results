"""Config-selectable LayerNorm / RMSNorm factory (pure PyTorch, zero apex dependency)."""
from __future__ import annotations

import logging

import torch
import torch.nn.functional as F

logger = logging.getLogger(__name__)

_NORM_TYPE = "layer_norm"


def _rms_norm_preserve_dtype(x: torch.Tensor, weight: torch.Tensor | None, eps: float) -> torch.Tensor:
    return F.rms_norm(x, (x.shape[-1],), weight, eps).to(x.dtype)


_compiled_rms_norm = None


def _get_compiled_rms_norm():
    global _compiled_rms_norm
    if _compiled_rms_norm is None:
        _compiled_rms_norm = torch.compile(_rms_norm_preserve_dtype, fullgraph=True, dynamic=True)
    return _compiled_rms_norm


class CompiledRMSNorm(torch.nn.RMSNorm):
    """RMSNorm preserving activation dtype; fuses cast under CUDA without breaking outer compile."""

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        eps = self.eps if self.eps is not None else torch.finfo(x.dtype).eps
        if x.device.type == "cuda" and not torch.compiler.is_compiling():
            return _get_compiled_rms_norm()(x, self.weight, eps)
        return _rms_norm_preserve_dtype(x, self.weight, eps)


def set_norm_type(norm_type: str | None) -> None:
    global _NORM_TYPE
    _NORM_TYPE = norm_type or "layer_norm"
    if _NORM_TYPE == "rmsnorm_torch_fused":
        torch._dynamo.config.cache_size_limit = max(torch._dynamo.config.cache_size_limit, 32)
    logger.debug("Score-network norm type: %r", _NORM_TYPE)


def make_norm(
    normalized_shape: int,
    *,
    eps: float = 1e-5,
    elementwise_affine: bool = True,
    bias: bool = True,
) -> torch.nn.Module:
    if _NORM_TYPE == "layer_norm":
        return torch.nn.LayerNorm(normalized_shape, eps=eps, elementwise_affine=elementwise_affine, bias=bias)
    if _NORM_TYPE == "rmsnorm_torch":
        return torch.nn.RMSNorm(normalized_shape, eps=eps, elementwise_affine=elementwise_affine)
    if _NORM_TYPE == "rmsnorm_torch_fused":
        return CompiledRMSNorm(normalized_shape, eps=eps, elementwise_affine=elementwise_affine)
    raise ValueError(
        f"Unknown norm_type {_NORM_TYPE!r}; expected 'layer_norm', 'rmsnorm_torch', or 'rmsnorm_torch_fused'."
    )
