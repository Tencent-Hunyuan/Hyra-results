"""LocalLatentsTransformer score-network trunk (standalone embedded runtime).

Includes zero-loss inference optimizations:
  - Cycle-0 zero-state recycle skip (avoids allocating and projecting an all-zero pair tensor).
  - Deduplicated recycle-remaining conditioning when clamped count does not change across cycles.
  - Exact static-feature precomputation across denoising steps via ``sampling_cache_context``.
  - Unpadded fast path (``mask=None`` passed to trunk blocks when all tokens are valid).
  - Working eval-time ``compile_trunk()`` without requiring ``_shapes_reserved``.
"""
from __future__ import annotations

import contextlib
import logging
from collections.abc import Iterator, Sequence
from typing import Any

import torch
import torch.nn as nn
from torch.utils.checkpoint import checkpoint

from .blocks import MultiheadAttnAndTransition, PairReprUpdate
from .feature_factory import RECYCLE_GRAD_DEPTHS, FeatureFactory, RecycleRemainingBatchFeat
from .layers import Transition
from .model_masks import compute_flow_emit_masks
from .norm import make_norm, set_norm_type
from .pair_rep_initial import PairReprBuilder
from .vocab import UNIFIED_ATOM37_ENCODING

CHECKPOINT_LEVELS = {
    "none": (False, False),
    "low": (False, True),
    "medium": (True, True),
}

_TRAIN_COMPILE_CACHE_SLOTS = 32
logger = logging.getLogger(__name__)


def _configure_flash_attention_backends() -> None:
    if torch.cuda.is_available():
        torch.backends.cuda.enable_flash_sdp(True)
        torch.backends.cuda.enable_mem_efficient_sdp(True)
        torch.backends.cuda.enable_math_sdp(False)


class LocalLatentsTransformer(nn.Module):
    """Pair-biased transformer denoiser with recycling and optional compilation."""

    RUNTIME_OPTIONS = ("torch_compile_mode", "torch_compile_fullgraph", "tri_mult_backend", "attention_type")

    def __init__(self, **kwargs: Any) -> None:
        super().__init__()
        set_norm_type(kwargs.get("norm_type"))
        self.nlayers = int(kwargs["nlayers"])
        self.token_dim = int(kwargs["token_dim"])
        self.pair_repr_dim = int(kwargs["pair_repr_dim"])
        self.update_pair_repr = bool(kwargs["update_pair_repr"])
        self.update_pair_repr_every_n = int(kwargs["update_pair_repr_every_n"])
        self.use_tri_mult = bool(kwargs["use_tri_mult"])
        self.use_qkln = bool(kwargs["use_qkln"])
        self.output_param = kwargs["output_parameterization"]
        self.attention_type = kwargs.get("attention_type", "torch")

        if self.attention_type != "cuequivariance":
            _configure_flash_attention_backends()

        self.init_repr_factory = FeatureFactory(
            feats=kwargs["feats_seq"],
            dim_feats_out=self.token_dim,
            use_ln_out=False,
            mode="seq",
            **kwargs,
        )

        self.condition_on_recycle_remaining = "recycle_remaining" in (kwargs["feats_cond_seq"] or [])
        self.cond_factory = FeatureFactory(
            feats=kwargs["feats_cond_seq"],
            dim_feats_out=int(kwargs["dim_cond"]),
            use_ln_out=False,
            mode="seq",
            **kwargs,
        )
        self._recycle_cond_dim = 1
        if not self.cond_factory.ret_zero:
            for creator in self.cond_factory.feat_creators:
                if isinstance(creator, RecycleRemainingBatchFeat):
                    self._recycle_cond_dim = int(creator.dim)

        self.transition_c_1 = Transition(int(kwargs["dim_cond"]), expansion_factor=2)
        self.transition_c_2 = Transition(int(kwargs["dim_cond"]), expansion_factor=2)

        self.pair_repr_builder = PairReprBuilder(
            feats_repr=kwargs["feats_pair_repr"],
            feats_cond=kwargs["feats_pair_cond"],
            dim_feats_out=self.pair_repr_dim,
            dim_cond_pair=int(kwargs["dim_cond"]),
            **kwargs,
        )

        checkpointing = kwargs.get("checkpointing", "none")
        if checkpointing not in CHECKPOINT_LEVELS:
            raise ValueError(f"nn.checkpointing must be one of {sorted(CHECKPOINT_LEVELS)}, got {checkpointing!r}")
        self.recycle_checkpoint, self.checkpoint_pair_update = CHECKPOINT_LEVELS[checkpointing]

        self.transformer_layers = nn.ModuleList(
            [
                MultiheadAttnAndTransition(
                    dim_token=self.token_dim,
                    dim_pair=self.pair_repr_dim,
                    nheads=int(kwargs["nheads"]),
                    dim_cond=int(kwargs["dim_cond"]),
                    residual_mha=True,
                    residual_transition=True,
                    parallel_mha_transition=False,
                    use_attn_pair_bias=True,
                    use_qkln=self.use_qkln,
                    attention_type=self.attention_type,
                )
                for _ in range(self.nlayers)
            ]
        )

        if self.update_pair_repr:
            self.pair_update_layers = nn.ModuleList(
                [
                    (
                        PairReprUpdate(
                            token_dim=self.token_dim,
                            pair_dim=self.pair_repr_dim,
                            use_tri_mult=self.use_tri_mult,
                            tri_mult_c=int(kwargs["tri_mult_c"]),
                            tri_mult_bias=bool(kwargs.get("tri_mult_bias", True)),
                            pair_write=kwargs.get("pair_write", "sum"),
                            checkpoint_tri_mult=self.checkpoint_pair_update,
                            tri_mult_backend=kwargs.get("tri_mult_backend", "torch"),
                        )
                        if i % self.update_pair_repr_every_n == 0
                        else None
                    )
                    for i in range(self.nlayers - 1)
                ]
            )

        recycle_cfg = kwargs.get("recycle", {}) or {}
        self.recycle_enabled = bool(recycle_cfg.get("enabled", False))
        self.recycle_grad = recycle_cfg.get("grad", "last")
        self.recycle_condition_probability = float(recycle_cfg.get("condition_probability", 0.5))
        if self.recycle_enabled:
            if self.recycle_grad != "all" and self.recycle_grad not in RECYCLE_GRAD_DEPTHS:
                raise ValueError(f"nn.recycle.grad must be one of last|last2|all, got {self.recycle_grad!r}")
            self.s_cycle_norm = make_norm(self.token_dim)
            self.s_cycle_proj = nn.Linear(self.token_dim, self.token_dim, bias=False)
            if self.s_cycle_proj.weight.device.type != "meta":
                nn.init.zeros_(self.s_cycle_proj.weight)
            self.z_cycle_norm = make_norm(self.pair_repr_dim)
            self.z_cycle_proj = nn.Linear(self.pair_repr_dim, self.pair_repr_dim, bias=False)
            if self.z_cycle_proj.weight.device.type != "meta":
                nn.init.zeros_(self.z_cycle_proj.weight)

        self.local_latents_linear = nn.Sequential(
            make_norm(self.token_dim),
            nn.Linear(self.token_dim, int(kwargs["latent_dim"]), bias=False),
        )
        self.ca_linear = nn.Sequential(
            make_norm(self.token_dim),
            nn.Linear(self.token_dim, 3, bias=False),
        )

        sequence_readout_cfg = kwargs.get("sequence_readout", {}) or {}
        self.sequence_readout_enabled = bool(sequence_readout_cfg.get("enabled", False))
        self.sequence_readout_detach = bool(sequence_readout_cfg.get("detach", True))
        if self.sequence_readout_enabled:
            self.sequence_readout = nn.Sequential(
                make_norm(self.token_dim),
                nn.Linear(
                    self.token_dim,
                    int(sequence_readout_cfg.get("num_classes", UNIFIED_ATOM37_ENCODING.n_tokens)),
                    bias=False,
                ),
            )

        self.insertion_q_proj = nn.Linear(self.token_dim, self.token_dim, bias=False)
        self.insertion_k_proj = nn.Linear(self.token_dim, self.token_dim, bias=False)
        self._insertion_head_scale = self.token_dim**-0.5

        self.use_torch_compile = bool(kwargs.get("use_torch_compile", False))
        self._compiled_attn_blocks: list[Any] = []
        self._compiled_pair_blocks: list[Any] = []
        self._trunk_compiled = False
        self._compile_eval = False
        self._shapes_reserved = False
        self._compile_kwargs: dict[str, Any] = {
            "mode": kwargs.get("torch_compile_mode", "default"),
            "fullgraph": bool(kwargs.get("torch_compile_fullgraph", False)),
        }
        self._sampling_static_cache: dict[str, Any] | None = None

        if self.use_torch_compile:
            self._setup_compiled_trunk()

    def _setup_compiled_trunk(self) -> None:
        self._compiled_attn_blocks = [torch.compile(layer, **self._compile_kwargs) for layer in self.transformer_layers]
        if self.update_pair_repr:
            self._compiled_pair_blocks = [
                torch.compile(layer, **self._compile_kwargs) if layer is not None else None
                for layer in self.pair_update_layers
            ]
        torch._dynamo.config.cache_size_limit = max(torch._dynamo.config.cache_size_limit, _TRAIN_COMPILE_CACHE_SLOTS)
        self._trunk_compiled = True

    def compile_trunk(self, *, mode: str = "default", fullgraph: bool = False) -> None:
        """Compile each trunk attention and pair-update block for inference acceleration."""
        self._compile_kwargs = {"mode": mode, "fullgraph": fullgraph}
        self.use_torch_compile = True
        self._compile_eval = True
        self._setup_compiled_trunk()

    def reserve_shape_cache(self, lengths: list[int]) -> None:
        if not self._trunk_compiled:
            self._setup_compiled_trunk()
        self._shapes_reserved = True
        self._compile_eval = True
        n_shapes = max(2 * len(lengths) + 4, _TRAIN_COMPILE_CACHE_SLOTS)
        torch._dynamo.config.cache_size_limit = max(torch._dynamo.config.cache_size_limit, n_shapes)

    @contextlib.contextmanager
    def sampling_cache_context(self, batch: dict, *, all_valid: bool | None = None) -> Iterator[None]:
        """Precompute trajectory-invariant sequence, pair, and cond feature projections once."""
        if all_valid is None:
            all_valid = bool(batch["padding_mask"].all().item())
        cache = {
            "all_valid": all_valid,
            "seq": self.init_repr_factory.precompute_static(batch, all_valid=all_valid),
            "pair": self.pair_repr_builder.precompute_static(batch, all_valid=all_valid),
            "cond": self.cond_factory.precompute_static(batch, all_valid=all_valid),
        }
        prev = self._sampling_static_cache
        self._sampling_static_cache = cache
        try:
            yield
        finally:
            self._sampling_static_cache = prev

    def _can_skip_cycle0_zero_state(self) -> bool:
        return (
            not torch.is_grad_enabled()
            and getattr(self.s_cycle_norm, "bias", None) is None
            and self.s_cycle_proj.bias is None
            and getattr(self.z_cycle_norm, "bias", None) is None
            and self.z_cycle_proj.bias is None
        )

    def _compute_cond(
        self,
        inp: dict,
        seq_mask: torch.Tensor,
        *,
        recycle_remaining: int | None,
        cond_cache: dict[str, Any] | None,
        all_valid: bool,
    ) -> torch.Tensor:
        batch_c = {**inp, "recycle_remaining": recycle_remaining}
        c = self.cond_factory(batch_c, static_cache=cond_cache)
        m = None if all_valid else seq_mask
        return self.transition_c_2(self.transition_c_1(c, m), m)

    def forward(self, input: dict) -> dict[str, dict[str, torch.Tensor]]:
        return self._forward_impl(input)

    def _forward_impl(self, input: dict) -> dict[str, dict[str, torch.Tensor]]:
        seq_mask = input["padding_mask"]
        cache = self._sampling_static_cache
        all_valid = bool(cache["all_valid"]) if cache is not None else bool(input.get("_all_valid", False))
        seq_cache = cache["seq"] if cache is not None else None
        pair_cache = cache["pair"] if cache is not None else None
        cond_cache = cache["cond"] if cache is not None else None

        c = self._compute_cond(input, seq_mask, recycle_remaining=None, cond_cache=cond_cache, all_valid=all_valid)

        seq_f_repr = self.init_repr_factory(input, static_cache=seq_cache)
        s_init = seq_f_repr if all_valid else (seq_f_repr * seq_mask[..., None])
        z_init = self.pair_repr_builder(input, static_cache=pair_cache, all_valid=all_valid)

        trunk_mask = None if all_valid else seq_mask
        s, _z = self._run_trunk(input, s_init, z_init, c, seq_mask, trunk_mask=trunk_mask)

        emit_masks = compute_flow_emit_masks(input)
        local_latents_out = self.local_latents_linear(s) * emit_masks["local_latents"][..., None]
        ca_nm_out = self.ca_linear(s) * emit_masks["bb_ca"][..., None]
        nn_out: dict[str, dict[str, torch.Tensor]] = {
            "bb_ca": {self.output_param["bb_ca"]: ca_nm_out},
            "local_latents": {self.output_param["local_latents"]: local_latents_out},
        }

        skip_aux = bool(input.get("_skip_aux_heads", False))
        if self.sequence_readout_enabled and not skip_aux:
            sequence_seqs = s.detach() if self.sequence_readout_detach else s
            seq_logits = self.sequence_readout(sequence_seqs)
            nn_out["sequence"] = {"logits": seq_logits if all_valid else seq_logits * seq_mask[..., None]}

        if not skip_aux:
            insertion_seqs = s.detach()
            q = self.insertion_q_proj(insertion_seqs)
            k = self.insertion_k_proj(insertion_seqs)
            nn_out["insertion"] = {"logits": torch.bmm(q, k.transpose(1, 2)) * self._insertion_head_scale}

        return nn_out

    def _apply_trunk(
        self,
        s: torch.Tensor,
        z: torch.Tensor,
        c: torch.Tensor,
        trunk_mask: torch.Tensor | None,
        attn_layers: Sequence,
        pair_layers: Sequence,
    ) -> tuple[torch.Tensor, torch.Tensor]:
        for i in range(self.nlayers):
            s = attn_layers[i](s, z, c, trunk_mask)
            if self.update_pair_repr and i < self.nlayers - 1 and pair_layers[i] is not None:
                z = pair_layers[i](s, z, trunk_mask)
        return s, z

    def _trunk_step(
        self,
        s: torch.Tensor,
        z: torch.Tensor,
        c: torch.Tensor,
        trunk_mask: torch.Tensor | None,
    ) -> tuple[torch.Tensor, torch.Tensor]:
        use_compiled = bool(self._compiled_attn_blocks) and (
            self.training or self._shapes_reserved or self._compile_eval
        )
        attn = self._compiled_attn_blocks if use_compiled else self.transformer_layers
        if not self.update_pair_repr:
            pair: Sequence = []
        else:
            pair = self._compiled_pair_blocks if use_compiled else self.pair_update_layers
        return self._apply_trunk(s, z, c, trunk_mask, attn, pair)

    def _run_trunk(
        self,
        input: dict,
        s_init: torch.Tensor,
        z_init: torch.Tensor,
        c: torch.Tensor,
        seq_mask: torch.Tensor,
        *,
        trunk_mask: torch.Tensor | None = None,
    ) -> tuple[torch.Tensor, torch.Tensor]:
        all_valid = trunk_mask is None and (
            (self._sampling_static_cache is not None and bool(self._sampling_static_cache["all_valid"]))
            or bool(input.get("_all_valid", False))
        )
        effective_mask = None if all_valid else (seq_mask if trunk_mask is None else trunk_mask)
        cond_cache = self._sampling_static_cache["cond"] if self._sampling_static_cache is not None else None
        trunk = self._trunk_step

        if not self.recycle_enabled:
            return trunk(s_init, z_init, c, effective_mask)

        n_recycle = max(1, int(input.get("n_recycle", 1)))
        grad_k = n_recycle if self.recycle_grad == "all" else RECYCLE_GRAD_DEPTHS[self.recycle_grad]
        condition_remaining = self.condition_on_recycle_remaining and n_recycle > 1
        if condition_remaining:
            condition_remaining = (
                bool(torch.rand(()) < self.recycle_condition_probability)
                if self.training
                else bool(input.get("condition_on_recycle_remaining", True))
            )

        skip_cycle0 = self._can_skip_cycle0_zero_state()
        s: torch.Tensor | None = None if skip_cycle0 else torch.zeros_like(s_init)
        z: torch.Tensor | None = None if skip_cycle0 else torch.zeros_like(z_init)
        last_clamped_rem: int | None = None

        for cycle in range(n_recycle):
            if cycle == 0 and skip_cycle0:
                s_in = s_init
                z_in = z_init.contiguous()
            else:
                assert s is not None and z is not None
                z_in = (z_init + self.z_cycle_proj(self.z_cycle_norm(z))).contiguous()
                s_in = s_init + self.s_cycle_proj(self.s_cycle_norm(s))

            grad_on = torch.is_grad_enabled() and cycle >= n_recycle - grad_k
            with torch.set_grad_enabled(grad_on):
                if cycle > 0 and condition_remaining:
                    rem = n_recycle - cycle - 1
                    clamped_rem = min(rem, self._recycle_cond_dim - 1)
                    if clamped_rem != last_clamped_rem:
                        c = self._compute_cond(
                            input,
                            seq_mask,
                            recycle_remaining=rem,
                            cond_cache=cond_cache,
                            all_valid=all_valid,
                        )
                        last_clamped_rem = clamped_rem
                if grad_on and self.recycle_checkpoint:
                    s, z = checkpoint(trunk, s_in, z_in, c, effective_mask, use_reentrant=False)
                else:
                    s, z = trunk(s_in, z_in, c, effective_mask)
            if not grad_on:
                s, z = s.detach(), z.detach()

        assert s is not None and z is not None
        return s, z
