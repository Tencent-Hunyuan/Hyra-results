"""Derive autoencoder and flow-model masks from token-level batch primitives."""
from __future__ import annotations

from torch import Tensor


def compute_ae_masks(batch: dict[str, Tensor]) -> tuple[Tensor, Tensor]:
    """Return the autoencoder attention mask and local-latent emit mask."""
    attention_mask = batch["padding_mask"] & ~batch["is_in_context_conditioning"]
    local_latent_emit_mask = attention_mask & batch["supports_local_latent"]
    return attention_mask, local_latent_emit_mask


def compute_flow_emit_masks(batch: dict[str, Tensor]) -> dict[str, Tensor]:
    """Return the tokens emitted for each flow modality."""
    generated = batch["padding_mask"] & ~batch["is_in_context_conditioning"]
    return {
        "bb_ca": generated,
        "local_latents": generated & batch["supports_local_latent"],
    }


def compute_flow_supervision_masks(batch: dict[str, Tensor]) -> dict[str, Tensor]:
    """Return the resolved tokens supervised for each flow modality."""
    emit = compute_flow_emit_masks(batch)
    resolved = batch["is_resolved_mask"]
    return {mode: mask & resolved for mode, mask in emit.items()}
