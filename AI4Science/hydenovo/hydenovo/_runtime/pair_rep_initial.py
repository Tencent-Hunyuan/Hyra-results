"""Initial pair representation builder with exact static-feature caching."""
from __future__ import annotations

from typing import Any

import torch
import torch.nn as nn

from .feature_factory import FeatureFactory
from .layers import AdaptiveLayerNorm


class PairReprBuilder(nn.Module):
    """Build pair features, broadcasting per-example conditioning from ``[b, dim_cond]``."""

    def __init__(
        self,
        feats_repr: list,
        feats_cond: list | None,
        dim_feats_out: int,
        dim_cond_pair: int,
        **kwargs: object,
    ) -> None:
        super().__init__()
        self.init_repr_factory = FeatureFactory(
            feats=feats_repr,
            dim_feats_out=dim_feats_out,
            use_ln_out=True,
            mode="pair",
            **kwargs,
        )
        self.cond_factory = None
        if feats_cond is not None and len(feats_cond) > 0:
            self.cond_factory = FeatureFactory(
                feats=feats_cond,
                dim_feats_out=dim_cond_pair,
                use_ln_out=True,
                mode="pair",
                compact=True,
                **kwargs,
            )
            self.adaln = AdaptiveLayerNorm(dim=dim_feats_out, dim_cond=dim_cond_pair, preserve_dtype=True)

    @torch.no_grad()
    def precompute_static(self, batch: dict, *, all_valid: bool = False) -> dict[str, Any] | None:
        return self.init_repr_factory.precompute_static(batch, all_valid=all_valid)

    def forward(
        self,
        batch_nn: dict,
        *,
        static_cache: dict[str, Any] | None = None,
        all_valid: bool = False,
    ) -> torch.Tensor:
        pair_mask = None if all_valid else (batch_nn["padding_mask"][:, :, None] * batch_nn["padding_mask"][:, None, :])
        rep = self.init_repr_factory(batch_nn, static_cache=static_cache)
        if self.cond_factory is not None:
            cond = self.cond_factory(batch_nn)
            rep = self.adaln(rep, cond, pair_mask)
        return rep
