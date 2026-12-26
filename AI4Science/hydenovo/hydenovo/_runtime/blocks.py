"""Transformer sequence and pair update blocks plus inference weight-fusion helpers."""
from __future__ import annotations

import torch
import torch.nn as nn
from torch.utils.checkpoint import checkpoint

from .layers import PairTransition, TransitionADALN
from .pair_bias_attn import (
    CuEqMultiHeadBiasedAttentionADALN_MM,
    MultiHeadBiasedAttentionADALN_MM,
    PairBiasAttention,
)
from .tri_mult import (
    TriangleMultiplicationIncoming,
    TriangleMultiplicationOutgoing,
    TriangleMultiplicativeUpdate,
)

PAIR_WRITE_MODES = ("sum", "hadamard")


class MultiheadAttnAndTransition(nn.Module):
    """Adaptive pair-biased self-attention + SwiGLU transition block."""

    def __init__(
        self,
        dim_token: int,
        dim_pair: int,
        nheads: int,
        dim_cond: int,
        residual_mha: bool,
        residual_transition: bool,
        parallel_mha_transition: bool,
        use_attn_pair_bias: bool,
        use_qkln: bool,
        dropout: float = 0.0,
        expansion_factor: int = 4,
        attention_type: str = "torch",
    ) -> None:
        super().__init__()
        self.parallel = parallel_mha_transition
        self.use_attn_pair_bias = use_attn_pair_bias
        if self.parallel and residual_mha and residual_transition:
            residual_transition = False
        self.residual_mha = residual_mha
        self.residual_transition = residual_transition

        if attention_type not in ("torch", "cuequivariance"):
            raise ValueError(f"attention_type must be 'torch' or 'cuequivariance', got {attention_type!r}")
        if attention_type == "cuequivariance":
            if not use_attn_pair_bias:
                raise ValueError("cuequivariance attention has no unbiased path; use attention_type='torch'")
            self.mhba = CuEqMultiHeadBiasedAttentionADALN_MM(
                dim_token=dim_token,
                dim_pair=dim_pair,
                nheads=nheads,
                dim_cond=dim_cond,
                use_qkln=use_qkln,
            )
        else:
            self.mhba = MultiHeadBiasedAttentionADALN_MM(
                dim_token=dim_token,
                dim_pair=dim_pair if use_attn_pair_bias else None,
                nheads=nheads,
                dim_cond=dim_cond,
                use_qkln=use_qkln,
            )
        self.transition = TransitionADALN(dim=dim_token, dim_cond=dim_cond, expansion_factor=expansion_factor)

    def _apply_mha(
        self,
        x: torch.Tensor,
        pair_rep: torch.Tensor | None,
        cond: torch.Tensor,
        mask: torch.Tensor | None,
    ) -> torch.Tensor:
        x_attn = self.mhba(x, pair_rep if self.use_attn_pair_bias else None, cond, mask)
        if self.residual_mha:
            x_attn = x_attn + x
        return x_attn if mask is None else x_attn * mask[..., None]

    def _apply_transition(
        self, x: torch.Tensor, cond: torch.Tensor, mask: torch.Tensor | None
    ) -> torch.Tensor:
        x_tr = self.transition(x, cond, mask)
        if self.residual_transition:
            x_tr = x_tr + x
        return x_tr if mask is None else x_tr * mask[..., None]

    def forward(
        self,
        x: torch.Tensor,
        pair_rep: torch.Tensor | None,
        cond: torch.Tensor,
        mask: torch.Tensor | None,
    ) -> torch.Tensor:
        if mask is not None:
            x = x * mask[..., None]
        if self.parallel:
            x = self._apply_mha(x, pair_rep, cond, mask) + self._apply_transition(x, cond, mask)
        else:
            x = self._apply_mha(x, pair_rep, cond, mask)
            x = self._apply_transition(x, cond, mask)
        return x if mask is None else x * mask[..., None]


class PairReprUpdate(nn.Module):
    """Update pair representations with single-to-pair write, triangle mult, and transition."""

    def __init__(
        self,
        token_dim: int,
        pair_dim: int,
        expansion_factor_transition: int = 2,
        use_tri_mult: bool = False,
        tri_mult_c: int = 196,
        tri_mult_bias: bool = True,
        pair_write: str = "sum",
        checkpoint_tri_mult: bool = True,
        tri_mult_backend: str = "torch",
    ) -> None:
        super().__init__()
        if pair_write not in PAIR_WRITE_MODES:
            raise ValueError(f"Unknown pair_write {pair_write!r}; expected {PAIR_WRITE_MODES}")

        self.use_tri_mult = use_tri_mult
        self.pair_write = pair_write
        self.checkpoint_tri_mult = checkpoint_tri_mult
        self.layer_norm_in = nn.LayerNorm(token_dim)
        self.linear_x = nn.Linear(token_dim, int(2 * pair_dim), bias=False)

        if use_tri_mult:
            kwargs = {
                "c_z": pair_dim,
                "c_hidden": tri_mult_c,
                "bias": tri_mult_bias,
                "backend": tri_mult_backend,
            }
            self.tri_mult_out = TriangleMultiplicationOutgoing(**kwargs)
            self.tri_mult_in = TriangleMultiplicationIncoming(**kwargs)
        self.transition_out = PairTransition(c_z=pair_dim, n=expansion_factor_transition)

    def _apply_mask(self, pair_rep: torch.Tensor, pair_mask: torch.Tensor | None) -> torch.Tensor:
        return pair_rep if pair_mask is None else pair_rep * pair_mask[..., None]

    def _write_single(self, x: torch.Tensor, pair_rep: torch.Tensor) -> torch.Tensor:
        pi, pj = self.linear_x(self.layer_norm_in(x)).chunk(2, dim=-1)
        if self.pair_write == "sum":
            return pair_rep + pi[:, None, :, :] + pj[:, :, None, :]
        return pair_rep + pi[:, None, :, :] * pj[:, :, None, :]

    def forward(
        self,
        x: torch.Tensor,
        pair_rep: torch.Tensor,
        mask: torch.Tensor | None,
    ) -> torch.Tensor:
        pair_mask = None if mask is None else (mask[:, None, :] * mask[:, :, None])
        if mask is not None:
            x = x * mask[..., None]
        pair_rep = self._apply_mask(self._write_single(x, pair_rep), pair_mask)
        use_ckpt = self.checkpoint_tri_mult and torch.is_grad_enabled()
        run = (
            (lambda module, *args: checkpoint(module, *args, use_reentrant=False))
            if use_ckpt
            else (lambda module, *args: module(*args))
        )
        if self.use_tri_mult:
            pair_rep = self._apply_mask(pair_rep + run(self.tri_mult_out, pair_rep, pair_mask), pair_mask)
            pair_rep = self._apply_mask(pair_rep + run(self.tri_mult_in, pair_rep, pair_mask), pair_mask)
        pair_rep = self._apply_mask(pair_rep + run(self.transition_out, pair_rep, pair_mask), pair_mask)
        return pair_rep


def fuse_inference_weights(module: nn.Module) -> int:
    """Pre-fuse TriangleMult and PairBiasAttention projection weights for zero-concat eval."""
    count = 0
    for m in module.modules():
        if isinstance(m, (TriangleMultiplicativeUpdate, PairBiasAttention)):
            m.fuse_weights()
            count += 1
    return count


def invalidate_fused_weights(module: nn.Module, *, refresh: bool = False) -> int:
    """Invalidate (or refresh in-place) cached fused projection weights."""
    count = 0
    for m in module.modules():
        if isinstance(m, (TriangleMultiplicativeUpdate, PairBiasAttention)):
            m.invalidate_fused_weights(refresh=refresh)
            count += 1
    return count
