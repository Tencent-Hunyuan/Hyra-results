"""Core adaptive normalization and feed-forward transition modules.

Supports an exact unpadded fast path when ``mask is None`` (eliminating redundant
elementwise mask multiplications when every token in the batch is valid).
"""
from __future__ import annotations

from typing import Literal

import torch
import torch.nn as nn
import torch.nn.functional as F

from .norm import make_norm
from .primitives import LayerNorm, Linear


class SwiGLU(nn.Module):
    """SwiGLU activation splitting the last dimension in half."""

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        x, gates = x.chunk(2, dim=-1)
        return F.silu(gates) * x


class AdaptiveLayerNorm(nn.Module):
    """Conditioned normalization with optional input-dtype preservation before modulation."""

    def __init__(self, *, dim: int, dim_cond: int, preserve_dtype: bool = False) -> None:
        super().__init__()
        self.preserve_dtype = preserve_dtype
        self.norm = make_norm(dim, elementwise_affine=False)
        self.norm_cond = make_norm(dim_cond)
        self.to_gamma = nn.Sequential(nn.Linear(dim_cond, dim), nn.Sigmoid())
        self.to_beta = nn.Linear(dim_cond, dim, bias=False)

    def forward(self, x: torch.Tensor, cond: torch.Tensor, mask: torch.Tensor | None) -> torch.Tensor:
        normed = self.norm(x)
        if self.preserve_dtype:
            normed = normed.to(x.dtype)
        normed_cond = self.norm_cond(cond)

        gamma = self.to_gamma(normed_cond)
        beta = self.to_beta(normed_cond)
        if cond.ndim == 2 and x.ndim > 2:
            broadcast_shape = (cond.shape[0],) + (1,) * (x.ndim - 2) + (x.shape[-1],)
            gamma = gamma.reshape(broadcast_shape)
            beta = beta.reshape(broadcast_shape)
        out = normed * gamma + beta
        return out if mask is None else out * mask[..., None]


class AdaptiveOutputScale(nn.Module):
    """Adaptive sigmoid gating of a representation given conditioning variables."""

    def __init__(self, *, dim: int, dim_cond: int, adaln_zero_bias_init_value: float = -2.0) -> None:
        super().__init__()
        adaln_zero_gamma_linear = nn.Linear(dim_cond, dim)
        if adaln_zero_gamma_linear.weight.device.type != "meta":
            nn.init.zeros_(adaln_zero_gamma_linear.weight)
            nn.init.constant_(adaln_zero_gamma_linear.bias, adaln_zero_bias_init_value)
        self.to_adaln_zero_gamma = nn.Sequential(adaln_zero_gamma_linear, nn.Sigmoid())

    def forward(self, x: torch.Tensor, cond: torch.Tensor, mask: torch.Tensor | None) -> torch.Tensor:
        gamma = self.to_adaln_zero_gamma(cond)
        out = x * gamma
        return out if mask is None else out * mask[..., None]


class AdaptiveLayerNormIdentical(nn.Module):
    """Adaptive LayerNorm for spatially constant per-example conditioning."""

    def __init__(
        self,
        *,
        dim: int,
        dim_cond: int,
        mode: Literal["single", "pair"],
        use_ln_cond: bool = False,
    ) -> None:
        super().__init__()
        if mode not in ("single", "pair"):
            raise ValueError(f"Mode {mode!r} not valid for AdaptiveLayerNormIdentical")
        self.mode = mode
        self.use_ln_cond = use_ln_cond
        self.norm = nn.LayerNorm(dim, elementwise_affine=False)
        if use_ln_cond:
            self.norm_cond = nn.LayerNorm(dim_cond)
        self.to_gamma = nn.Sequential(nn.Linear(dim_cond, dim), nn.Sigmoid())
        self.to_beta = nn.Linear(dim_cond, dim, bias=False)

    def forward(self, x: torch.Tensor, cond: torch.Tensor, mask: torch.Tensor | None) -> torch.Tensor:
        normed = self.norm(x)
        normed_cond = self.norm_cond(cond) if self.use_ln_cond else cond
        gamma = self.to_gamma(normed_cond)
        beta = self.to_beta(normed_cond)
        if self.mode == "single":
            gamma_brc, beta_brc = gamma[..., None, :], beta[..., None, :]
        else:
            gamma_brc, beta_brc = gamma[..., None, None, :], beta[..., None, None, :]
        out = normed * gamma_brc + beta_brc
        return out if mask is None else out * mask[..., None]


class Transition(nn.Module):
    """SwiGLU feed-forward transition layer."""

    def __init__(self, dim: int, expansion_factor: int = 4, layer_norm: bool = False) -> None:
        super().__init__()
        dim_inner = int(dim * expansion_factor)
        self.use_layer_norm = layer_norm
        if self.use_layer_norm:
            self.ln = nn.LayerNorm(dim)
        self.swish_linear = nn.Sequential(
            nn.Linear(dim, dim_inner * 2, bias=False),
            SwiGLU(),
        )
        self.linear_out = nn.Linear(dim_inner, dim, bias=False)

    def forward(self, x: torch.Tensor, mask: torch.Tensor | None) -> torch.Tensor:
        if self.use_layer_norm:
            x = self.ln(x)
        x = self.linear_out(self.swish_linear(x))
        return x if mask is None else x * mask[..., None]


class TransitionADALN(nn.Module):
    """Transition layer with AdaptiveLayerNorm input and AdaptiveOutputScale output."""

    def __init__(self, *, dim: int, dim_cond: int, expansion_factor: int = 4) -> None:
        super().__init__()
        self.adaln = AdaptiveLayerNorm(dim=dim, dim_cond=dim_cond)
        self.transition = Transition(dim=dim, expansion_factor=expansion_factor, layer_norm=False)
        self.scale_output = AdaptiveOutputScale(dim=dim, dim_cond=dim_cond)

    def forward(self, x: torch.Tensor, cond: torch.Tensor, mask: torch.Tensor | None) -> torch.Tensor:
        x = self.adaln(x, cond, mask)
        x = self.transition(x, mask)
        x = self.scale_output(x, cond, mask)
        return x if mask is None else x * mask[..., None]


class PairTransition(nn.Module):
    """OpenFold ReLU pair transition module (used by plain PairReprUpdate)."""

    def __init__(self, c_z: int, n: int) -> None:
        super().__init__()
        self.c_z = c_z
        self.n = n
        self.layer_norm = LayerNorm(self.c_z)
        self.linear_1 = Linear(self.c_z, self.n * self.c_z, init="relu")
        self.relu = nn.ReLU()
        self.linear_2 = Linear(self.n * self.c_z, c_z, init="final")

    def forward(self, z: torch.Tensor, mask: torch.Tensor | None = None) -> torch.Tensor:
        z = self.layer_norm(z)
        z = self.linear_2(self.relu(self.linear_1(z)))
        return z if mask is None else z * mask.unsqueeze(-1)
