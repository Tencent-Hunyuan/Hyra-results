"""Pair-biased multi-head self-attention (pure PyTorch, zero einops dependency).

Includes:
  - Pre-fused single QKVG GEMM in eval mode (auto-invalidated on weight swap or device move).
  - Exact unpadded fast path when ``mask is None`` (skips pair_mask construction and masked_fill).
  - Optional cuEquivariance fused attention backend when installed.
"""
from __future__ import annotations

from collections.abc import Iterator
from contextlib import contextmanager

import torch
import torch.nn as nn
import torch.nn.functional as F
from torch import Tensor

from .layers import AdaptiveLayerNorm, AdaptiveOutputScale
from .norm import make_norm

NEG_INF = -1e4


@contextmanager
def sdpa_training_context() -> Iterator[None]:
    """Exclude cuDNN during an eager training step, including its backward pass."""
    if not torch.is_grad_enabled():
        yield
        return
    enabled = torch.backends.cuda.cudnn_sdp_enabled()
    try:
        torch.backends.cuda.enable_cudnn_sdp(False)
        yield
    finally:
        torch.backends.cuda.enable_cudnn_sdp(enabled)


try:
    import cuequivariance_ops_torch  # noqa: F401
    from cuequivariance_torch import attention_pair_bias as cuet_attention_pair_bias

    CUET_AVAILABLE = True
except Exception:
    CUET_AVAILABLE = False
    cuet_attention_pair_bias = None


class PairBiasAttention(nn.Module):
    """Pair-bias multi-head attention via ``F.scaled_dot_product_attention``."""

    def __init__(
        self,
        node_dim: int,
        dim_head: int,
        heads: int,
        bias: bool,
        dim_out: int | None,
        qkln: bool,
        pair_dim: int | None = None,
        **kwargs: object,
    ) -> None:
        super().__init__()
        inner_dim = dim_head * heads
        self.node_dim, self.pair_dim = node_dim, pair_dim
        self.heads = heads
        self.dim_head = dim_head

        self.node_norm = make_norm(node_dim)
        self.to_qkv = nn.Linear(node_dim, inner_dim * 3, bias=bias)
        self.to_g = nn.Linear(node_dim, inner_dim)

        self.q_layer_norm = make_norm(inner_dim) if qkln else nn.Identity()
        self.k_layer_norm = make_norm(inner_dim) if qkln else nn.Identity()

        self.to_out_node = nn.Linear(inner_dim, dim_out if dim_out is not None else node_dim, bias=bias)

        if pair_dim is not None:
            self.to_bias = nn.Linear(pair_dim, heads, bias=False)
            self.pair_norm = make_norm(pair_dim)
        else:
            self.to_bias, self.pair_norm = None, None

        # Non-persistent fused QKVG weight cache for single-GEMM eval inference.
        self._fuse_projections = False
        self._fused_qkvg_weight: Tensor | None = None
        self._fused_qkvg_bias: Tensor | None = None

    def _can_fuse_qkvg(self) -> bool:
        return (
            type(self.to_qkv) is nn.Linear
            and type(self.to_g) is nn.Linear
            and (self.to_qkv.bias is not None) == (self.to_g.bias is not None)
        )

    def fuse_weights(self) -> None:
        """Pre-pack ``to_qkv`` and ``to_g`` into one contiguous ``[4*inner, node_dim]`` GEMM."""
        self._fuse_projections = True
        if not self._can_fuse_qkvg():
            self._fused_qkvg_weight = None
            self._fused_qkvg_bias = None
            return
        if self.to_qkv.weight.device.type == "meta" or self.to_g.weight.device.type == "meta":
            self._fused_qkvg_weight = None
            self._fused_qkvg_bias = None
            return
        with torch.no_grad():
            w_list = [self.to_qkv.weight.detach(), self.to_g.weight.detach()]
            out_shape = (w_list[0].shape[0] + w_list[1].shape[0], w_list[0].shape[1])
            if (
                self._fused_qkvg_weight is not None
                and tuple(self._fused_qkvg_weight.shape) == out_shape
                and self._fused_qkvg_weight.device == w_list[0].device
                and self._fused_qkvg_weight.dtype == w_list[0].dtype
            ):
                torch.cat(w_list, dim=0, out=self._fused_qkvg_weight)
            else:
                self._fused_qkvg_weight = torch.cat(w_list, dim=0).contiguous()
            if self.to_qkv.bias is not None and self.to_g.bias is not None:
                b_list = [self.to_qkv.bias.detach(), self.to_g.bias.detach()]
                b_shape = (b_list[0].shape[0] + b_list[1].shape[0],)
                if (
                    self._fused_qkvg_bias is not None
                    and tuple(self._fused_qkvg_bias.shape) == b_shape
                    and self._fused_qkvg_bias.device == b_list[0].device
                    and self._fused_qkvg_bias.dtype == b_list[0].dtype
                ):
                    torch.cat(b_list, dim=0, out=self._fused_qkvg_bias)
                else:
                    self._fused_qkvg_bias = torch.cat(b_list, dim=0).contiguous()
            else:
                self._fused_qkvg_bias = None

    def invalidate_fused_weights(self, *, refresh: bool = False) -> None:
        if refresh and self._fuse_projections:
            self.fuse_weights()
        else:
            self._fused_qkvg_weight = None
            self._fused_qkvg_bias = None

    def _apply(self, fn):
        self.invalidate_fused_weights()
        return super()._apply(fn)

    def forward(
        self,
        node_feats: Tensor,
        pair_feats: Tensor | None,
        mask: Tensor | None,
    ) -> Tensor:
        b, n, _ = node_feats.shape
        h = self.heads
        d = self.dim_head
        target_dtype = (
            torch.get_autocast_dtype("cuda")
            if node_feats.is_cuda and torch.is_autocast_enabled("cuda")
            else node_feats.dtype
        )

        node_feats = self.node_norm(node_feats)

        if self._fuse_projections and not self.training and not torch.is_grad_enabled() and self._can_fuse_qkvg():
            w = self._fused_qkvg_weight
            bias = self._fused_qkvg_bias
            if w is None or w.device != self.to_qkv.weight.device or w.dtype != self.to_qkv.weight.dtype:
                self.fuse_weights()
                w, bias = self._fused_qkvg_weight, self._fused_qkvg_bias
            q, k, v, g = F.linear(node_feats, w, bias).chunk(4, dim=-1)
        else:
            q, k, v = self.to_qkv(node_feats).chunk(3, dim=-1)
            g = self.to_g(node_feats)

        q = self.q_layer_norm(q)
        k = self.k_layer_norm(k)

        # [b, n, h * d] -> [b, h, n, d]
        q = q.reshape(b, n, h, d).transpose(1, 2)
        k = k.reshape(b, n, h, d).transpose(1, 2)
        v = v.reshape(b, n, h, d).transpose(1, 2)
        g = g.reshape(b, n, h, d).transpose(1, 2)

        # Pair bias: [b, n, n, pair_dim] -> [b, h, n, n]
        if pair_feats is not None and self.to_bias is not None and self.pair_norm is not None:
            pair_feats = self.pair_norm(pair_feats)
            attn_bias: Tensor | None = self.to_bias(pair_feats).permute(0, 3, 1, 2).to(target_dtype)
        else:
            attn_bias = None

        if mask is not None:
            mask_expanded = mask.unsqueeze(1)  # [b, 1, n, n]
            if attn_bias is not None:
                attn_bias = torch.masked_fill(attn_bias, ~mask_expanded, NEG_INF)
            else:
                attn_bias = torch.zeros(b, h, n, n, device=node_feats.device, dtype=target_dtype)
                attn_bias = torch.masked_fill(attn_bias, ~mask_expanded, NEG_INF)
            attn_bias = attn_bias.masked_fill(~mask_expanded.any(dim=-1, keepdim=True), 0.0)

        if not node_feats.is_cuda:
            scale = d**-0.5
            sim = torch.matmul(q, k.transpose(-1, -2)) * scale
            if attn_bias is not None:
                sim = sim + attn_bias
            attn = torch.softmax(sim, dim=-1)
            o = torch.matmul(attn, v)
        else:
            # Cast only when needed; mem-efficient SDPA supports transposed [b, h, n, d] directly
            # while requiring a contiguous last dimension for attn_mask.
            q_sdpa = q.to(target_dtype) if q.dtype != target_dtype else q
            k_sdpa = k.to(target_dtype) if k.dtype != target_dtype else k
            v_sdpa = v.to(target_dtype) if v.dtype != target_dtype else v
            o = F.scaled_dot_product_attention(
                q_sdpa,
                k_sdpa,
                v_sdpa,
                attn_mask=attn_bias.contiguous() if attn_bias is not None else None,
            )

        o_gated = torch.sigmoid(g) * o
        out = o_gated.transpose(1, 2).reshape(b, n, h * d)
        return self.to_out_node(out)


class CuEqPairBiasAttention(nn.Module):
    """Pair bias attention using cuEquivariance fused kernel."""

    def __init__(
        self,
        node_dim: int,
        dim_head: int,
        heads: int,
        bias: bool,
        dim_out: int | None,
        qkln: bool,
        pair_dim: int | None = None,
        **kwargs: object,
    ) -> None:
        super().__init__()
        if not CUET_AVAILABLE:
            raise ImportError(
                "cuequivariance_torch is required for CuEqPairBiasAttention. "
                "Install it or use attention_type='torch'."
            )
        inner_dim = dim_head * heads
        self.node_dim, self.pair_dim = node_dim, pair_dim
        self.heads = heads
        self.dim_head = dim_head

        self.node_norm = make_norm(node_dim)
        self.to_qkv = nn.Linear(node_dim, inner_dim * 3, bias=bias)
        self.to_g = nn.Linear(node_dim, inner_dim)
        self.to_out_node = nn.Linear(inner_dim, dim_out if dim_out is not None else node_dim, bias=bias)

        self.q_layer_norm = make_norm(inner_dim) if qkln else nn.Identity()
        self.k_layer_norm = make_norm(inner_dim) if qkln else nn.Identity()

        if pair_dim is not None:
            self.pair_norm = make_norm(pair_dim)
            self.to_bias = nn.Linear(pair_dim, heads, bias=False)
        else:
            self.pair_norm, self.to_bias = None, None

    def forward(
        self,
        node_feats: Tensor,
        pair_feats: Tensor | None,
        mask: Tensor | None,
    ) -> Tensor:
        cueq_mask = (
            torch.ones(node_feats.shape[:2], dtype=torch.bool, device=node_feats.device) if mask is None else mask
        )
        q_weight, k_weight, v_weight = self.to_qkv.weight.chunk(3)
        q_bias, k_bias, v_bias = self.to_qkv.bias.chunk(3) if self.to_qkv.bias is not None else (None, None, None)
        result = cuet_attention_pair_bias(
            single_repr=node_feats,
            pair_repr=pair_feats,
            mask=cueq_mask,
            num_heads=self.heads,
            w_ln_a=self.node_norm.weight,
            b_ln_a=getattr(self.node_norm, "bias", None),
            w_proj_q=q_weight,
            b_proj_q=q_bias,
            w_proj_k=k_weight,
            b_proj_k=k_bias,
            w_proj_v=v_weight,
            b_proj_v=v_bias,
            w_ln_q=getattr(self.q_layer_norm, "weight", None),
            b_ln_q=getattr(self.q_layer_norm, "bias", None),
            w_ln_k=getattr(self.k_layer_norm, "weight", None),
            b_ln_k=getattr(self.k_layer_norm, "bias", None),
            w_proj_z=self.to_bias.weight if self.to_bias is not None else None,
            w_ln_z=getattr(self.pair_norm, "weight", None),
            b_ln_z=getattr(self.pair_norm, "bias", None),
            w_proj_g=self.to_g.weight,
            b_proj_g=self.to_g.bias,
            w_proj_o=self.to_out_node.weight,
            b_proj_o=self.to_out_node.bias,
            inf=-NEG_INF,
            eps=self.node_norm.eps,
            norm_kind="rms_norm" if isinstance(self.node_norm, nn.RMSNorm) else "layer_norm",
        )
        return result[0] if isinstance(result, tuple) else result


class MultiHeadBiasedAttentionADALN_MM(nn.Module):
    """Pair-biased multi-head self-attention with AdaLN input and adaptive output scale."""

    def __init__(self, dim_token: int, dim_pair: int | None, nheads: int, dim_cond: int, use_qkln: bool) -> None:
        super().__init__()
        dim_head = int(dim_token // nheads)
        self.adaln = AdaptiveLayerNorm(dim=dim_token, dim_cond=dim_cond)
        self.mha = PairBiasAttention(
            node_dim=dim_token,
            dim_head=dim_head,
            heads=nheads,
            bias=True,
            dim_out=dim_token,
            qkln=use_qkln,
            pair_dim=dim_pair,
        )
        self.scale_output = AdaptiveOutputScale(dim=dim_token, dim_cond=dim_cond)

    def forward(
        self, x: Tensor, pair_rep: Tensor | None, cond: Tensor, mask: Tensor | None
    ) -> Tensor:
        pair_mask = None if mask is None else (mask[:, :, None] * mask[:, None, :])
        x = self.adaln(x, cond, mask)
        x = self.mha(node_feats=x, pair_feats=pair_rep, mask=pair_mask)
        x = self.scale_output(x, cond, mask)
        return x if mask is None else x * mask[..., None]


class CuEqMultiHeadBiasedAttentionADALN_MM(nn.Module):
    """Pair-biased multi-head self-attention using cuEquivariance fused kernel."""

    def __init__(self, dim_token: int, dim_pair: int, nheads: int, dim_cond: int, use_qkln: bool) -> None:
        super().__init__()
        dim_head = int(dim_token // nheads)
        self.adaln = AdaptiveLayerNorm(dim=dim_token, dim_cond=dim_cond)
        self.mha = CuEqPairBiasAttention(
            node_dim=dim_token,
            dim_head=dim_head,
            heads=nheads,
            bias=True,
            dim_out=dim_token,
            qkln=use_qkln,
            pair_dim=dim_pair,
        )
        self.scale_output = AdaptiveOutputScale(dim=dim_token, dim_cond=dim_cond)

    def forward(
        self, x: Tensor, pair_rep: Tensor | None, cond: Tensor, mask: Tensor | None
    ) -> Tensor:
        x = self.adaln(x, cond, mask)
        x = self.mha(node_feats=x, pair_feats=pair_rep, mask=mask)
        x = self.scale_output(x, cond, mask)
        return x if mask is None else x * mask[..., None]
