"""Triangle multiplicative updates with pre-fused inference projections and unpadded fast path.

Derived from OpenFold (Apache-2.0) and RFD4-Proteina (BSD-3-Clause).
"""
from __future__ import annotations

import logging
import os
from functools import cache

import torch
import torch.nn as nn
import torch.nn.functional as F

from .primitives import LayerNorm, Linear, permute_final_dims

try:
    from torch.fx.experimental.symbolic_shapes import has_static_value
except Exception:  # pragma: no cover
    def has_static_value(x: object) -> bool:  # type: ignore[misc]
        return isinstance(x, int)

try:
    import cuequivariance_ops_torch
    from cuequivariance_ops_torch import (
        triangle_multiplicative_update,
        triangle_multiplicative_update_inference_shape_is_supported,
        triangle_multiplicative_update_training_shape_is_supported,
    )

    _CUEQ_UNAVAILABLE = getattr(cuequivariance_ops_torch, "IMPORT_EXCEPTION", None)
except Exception as error:
    _CUEQ_UNAVAILABLE = f"cuequivariance-ops-torch>=0.13 is required ({error})"

if os.environ.get("DISABLE_CUEQUIVARIANCE", "").strip().lower() in ("1", "true", "yes"):
    _CUEQ_UNAVAILABLE = "DISABLE_CUEQUIVARIANCE is set"

_CUEQ_SUPPORTED: dict[tuple, bool] = {}


@cache
def _warn_once(message: str) -> None:
    logging.getLogger(__name__).warning(message)


def _cat_optional(a: torch.Tensor | None, b: torch.Tensor | None) -> torch.Tensor | None:
    return None if a is None or b is None else torch.cat([a, b])


def _bias_or_zeros(module: nn.Module) -> torch.Tensor:
    return module.weight.new_zeros(module.weight.shape[0]) if module.bias is None else module.bias


@torch.compiler.assume_constant_result
def _cueq_supported(batch: int, n: int, c_z: int, c_hidden: int, device: int, training: bool, bf16: bool) -> bool:
    key = (batch, n, c_z, c_hidden, device, training, bf16)
    if key not in _CUEQ_SUPPORTED:
        mode = "training" if training else "compiled inference"
        query = (
            triangle_multiplicative_update_training_shape_is_supported
            if training
            else triangle_multiplicative_update_inference_shape_is_supported
        )
        _CUEQ_SUPPORTED[key] = bf16 and query(batch, n, c_z, c_hidden, device)
        if not _CUEQ_SUPPORTED[key]:
            _warn_once(
                f"cuEquivariance has no fused {mode} triangle multiplication for batch={batch}, n={n}, "
                f"c_z={c_z}, c_hidden={c_hidden}, bf16={bf16}; using the torch backend."
            )
    return _CUEQ_SUPPORTED[key]


class TriangleMultiplicativeUpdate(nn.Module):
    """Implements AlphaFold2 Algorithms 11 and 12 with cached fused inference weights."""

    _direction: str

    def __init__(self, c_z: int, c_hidden: int, bias: bool = True, backend: str = "torch") -> None:
        super().__init__()
        self.c_z = c_z
        self.c_hidden = c_hidden
        self.set_backend(backend)

        self.linear_a_p = Linear(self.c_z, self.c_hidden, bias=bias)
        self.linear_a_g = Linear(self.c_z, self.c_hidden, bias=bias, init="gating")
        self.linear_b_p = Linear(self.c_z, self.c_hidden, bias=bias)
        self.linear_b_g = Linear(self.c_z, self.c_hidden, bias=bias, init="gating")
        self.linear_g = Linear(self.c_z, self.c_z, bias=bias, init="gating")
        self.linear_z = Linear(self.c_hidden, self.c_z, bias=bias, init="final")

        self.layer_norm_in = LayerNorm(self.c_z, bias=bias)
        self.layer_norm_out = LayerNorm(self.c_hidden, bias=bias)
        self.sigmoid = nn.Sigmoid()

        # Non-persistent fused weight cache for zero-overhead eval inference.
        self._fuse_projections = False
        self._fused_ab_weight: torch.Tensor | None = None
        self._fused_ab_bias: torch.Tensor | None = None

    def set_backend(self, backend: str) -> None:
        if backend not in ("torch", "cuequivariance"):
            raise ValueError(f"tri_mult_backend must be 'torch' or 'cuequivariance', got {backend!r}")
        if backend == "cuequivariance" and _CUEQ_UNAVAILABLE is not None:
            _warn_once(f"cuEquivariance is unavailable; using torch. Reason: {_CUEQ_UNAVAILABLE}")
            backend = "torch"
        self.backend = backend

    def fuse_weights(self) -> None:
        """Pre-pack (a_p, b_p, a_g, b_g) into one contiguous weight tensor for eval mode."""
        self._fuse_projections = True
        if not self._plain_linears():
            self._fused_ab_weight = None
            self._fused_ab_bias = None
            return
        mods = (self.linear_a_p, self.linear_b_p, self.linear_a_g, self.linear_b_g)
        if any(m.weight.device.type == "meta" for m in mods):
            self._fused_ab_weight = None
            self._fused_ab_bias = None
            return
        with torch.no_grad():
            w_list = [m.weight.detach() for m in mods]
            out_shape = (sum(w.shape[0] for w in w_list), w_list[0].shape[1])
            if (
                self._fused_ab_weight is not None
                and tuple(self._fused_ab_weight.shape) == out_shape
                and self._fused_ab_weight.device == w_list[0].device
                and self._fused_ab_weight.dtype == w_list[0].dtype
            ):
                torch.cat(w_list, dim=0, out=self._fused_ab_weight)
            else:
                self._fused_ab_weight = torch.cat(w_list, dim=0).contiguous()
            if mods[0].bias is not None:
                b_list = [m.bias.detach() for m in mods]
                b_shape = (sum(b.shape[0] for b in b_list),)
                if (
                    self._fused_ab_bias is not None
                    and tuple(self._fused_ab_bias.shape) == b_shape
                    and self._fused_ab_bias.device == b_list[0].device
                    and self._fused_ab_bias.dtype == b_list[0].dtype
                ):
                    torch.cat(b_list, dim=0, out=self._fused_ab_bias)
                else:
                    self._fused_ab_bias = torch.cat(b_list, dim=0).contiguous()
            else:
                self._fused_ab_bias = None

    def invalidate_fused_weights(self, *, refresh: bool = False) -> None:
        """Drop or in-place refresh cached fused weights after parameter mutation."""
        if refresh and self._fuse_projections:
            self.fuse_weights()
        else:
            self._fused_ab_weight = None
            self._fused_ab_bias = None

    def _apply(self, fn):
        self.invalidate_fused_weights()
        return super()._apply(fn)

    def _combine_projections(self, a: torch.Tensor, b: torch.Tensor) -> torch.Tensor:
        raise NotImplementedError

    def _cueq_parameters(self) -> dict[str, torch.Tensor | None]:
        return {
            "norm_in_weight": self.layer_norm_in.weight,
            "norm_in_bias": _bias_or_zeros(self.layer_norm_in),
            "p_in_weight": torch.cat([self.linear_a_p.weight, self.linear_b_p.weight]),
            "p_in_bias": _cat_optional(self.linear_a_p.bias, self.linear_b_p.bias),
            "g_in_weight": torch.cat([self.linear_a_g.weight, self.linear_b_g.weight]),
            "g_in_bias": _cat_optional(self.linear_a_g.bias, self.linear_b_g.bias),
            "norm_out_weight": self.layer_norm_out.weight,
            "norm_out_bias": _bias_or_zeros(self.layer_norm_out),
            "p_out_weight": self.linear_z.weight,
            "p_out_bias": self.linear_z.bias,
            "g_out_weight": self.linear_g.weight,
            "g_out_bias": self.linear_g.bias,
        }

    def _plain_linears(self) -> bool:
        linears = (self.linear_a_p, self.linear_a_g, self.linear_b_p, self.linear_b_g, self.linear_z, self.linear_g)
        return all(type(linear) is Linear for linear in linears)

    def _gated_projections(self, z: torch.Tensor, mask: torch.Tensor | None) -> tuple[torch.Tensor, torch.Tensor]:
        if not self._plain_linears():
            a = self.linear_a_p(z) * self.sigmoid(self.linear_a_g(z))
            b = self.linear_b_p(z) * self.sigmoid(self.linear_b_g(z))
            if mask is not None:
                a = a * mask
                b = b * mask
            return a, b

        if not torch.is_grad_enabled():
            if self._fuse_projections and not self.training:
                w = self._fused_ab_weight
                b = self._fused_ab_bias
                if w is None or w.device != self.linear_a_p.weight.device or w.dtype != self.linear_a_p.weight.dtype:
                    self.fuse_weights()
                    w, b = self._fused_ab_weight, self._fused_ab_bias
                payload, gate = F.linear(z, w, b).chunk(2, dim=-1)
            else:
                mods = (self.linear_a_p, self.linear_b_p, self.linear_a_g, self.linear_b_g)
                bias = None if mods[0].bias is None else torch.cat([m.bias for m in mods])
                payload, gate = F.linear(z, torch.cat([m.weight for m in mods]), bias).chunk(2, dim=-1)
        else:
            def _lin(modules: tuple[Linear, ...]) -> torch.Tensor:
                bias = None if modules[0].bias is None else torch.cat([m.bias for m in modules])
                return F.linear(z, torch.cat([m.weight for m in modules]), bias)

            payload = _lin((self.linear_a_p, self.linear_b_p))
            gate = _lin((self.linear_a_g, self.linear_b_g))

        gated = payload * self.sigmoid(gate)
        if mask is not None:
            gated = gated * mask
        return gated.chunk(2, dim=-1)

    def forward(self, z: torch.Tensor, mask: torch.Tensor | None = None) -> torch.Tensor:
        if (
            self.backend == "cuequivariance"
            and z.is_cuda
            and z.dim() == 4
            and (mask is None or mask.shape == z.shape[:-1])
            and has_static_value(z.shape[0])
            and has_static_value(z.shape[1])
            and self._plain_linears()
        ):
            cueq_mask = z.new_ones(z.shape[:-1]) if mask is None else mask
            parameters = self._cueq_parameters()
            tensors = [t for t in (z, *parameters.values()) if t is not None]
            training = torch.is_grad_enabled() and any(t.requires_grad for t in tensors)
            autocast_bf16 = torch.is_autocast_enabled("cuda") and torch.get_autocast_dtype("cuda") == torch.bfloat16
            bf16 = z.dtype == torch.bfloat16 or autocast_bf16
            if (training or torch.compiler.is_compiling()) and _cueq_supported(
                int(z.shape[0]), int(z.shape[1]), self.c_z, self.c_hidden, z.device.index, training, bf16
            ):
                return triangle_multiplicative_update(
                    z, self._direction, cueq_mask, eps=self.layer_norm_in.eps, **parameters
                )

        mask_exp = None if mask is None else mask.unsqueeze(-1)
        z = self.layer_norm_in(z)
        a, b = self._gated_projections(z, mask_exp)
        x = self._combine_projections(a, b)
        x = self.layer_norm_out(x)
        x = self.linear_z(x)
        g = self.sigmoid(self.linear_g(z))
        return x * g


class TriangleMultiplicationOutgoing(TriangleMultiplicativeUpdate):
    """Outgoing triangle multiplicative update."""

    _direction = "outgoing"

    def _combine_projections(self, a: torch.Tensor, b: torch.Tensor) -> torch.Tensor:
        p = torch.matmul(
            permute_final_dims(a, (2, 0, 1)),
            permute_final_dims(b, (2, 1, 0)),
        )
        return permute_final_dims(p, (1, 2, 0))


class TriangleMultiplicationIncoming(TriangleMultiplicativeUpdate):
    """Incoming triangle multiplicative update."""

    _direction = "incoming"

    def _combine_projections(self, a: torch.Tensor, b: torch.Tensor) -> torch.Tensor:
        p = torch.matmul(
            permute_final_dims(a, (2, 1, 0)),
            permute_final_dims(b, (2, 0, 1)),
        )
        return permute_final_dims(p, (1, 2, 0))
