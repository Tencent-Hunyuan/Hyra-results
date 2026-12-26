"""Masked centering, proper-rotation fitting, and noise-frame alignment (pure PyTorch).

Adapted from GeoDock (MIT) and RFD4-Proteina (BSD-3-Clause).
"""
from __future__ import annotations

import torch
from torch import Tensor


def mean_w_mask(a: Tensor, mask: Tensor, keepdim: bool = True) -> Tensor:
    """Compute masked mean along dimension -2."""
    mask_e = mask[..., None]
    num_elements = torch.sum(mask_e, dim=-2, keepdim=True)
    safe_denom = torch.where(num_elements == 0, num_elements.new_ones(()), num_elements).to(a.dtype)
    a_masked = torch.masked_fill(a, ~mask_e, 0.0)
    mean = torch.sum(a_masked, dim=-2, keepdim=True) / safe_denom
    mean = torch.masked_fill(mean, num_elements == 0, 0.0)
    if not keepdim:
        mean = mean.squeeze(-2)
    return mean


def proper_rotation(covariance: Tensor) -> Tensor:
    """Fit proper row-vector rotations in float32 (``source @ rotation``)."""
    with torch.autocast(device_type=covariance.device.type, enabled=False):
        u, singular, vh = torch.linalg.svd(covariance.float())
        determinant = torch.linalg.det(u @ vh)
        signs = torch.ones_like(singular)
        signs[..., -1] = determinant.sign()
        return (u * signs[..., None, :]) @ vh


@torch.no_grad()
def align_chirality(
    chirality_vectors: Tensor,
    batch: dict,
    translate: bool = False,
    *,
    rotate: bool = True,
) -> Tensor:
    """Align packed stereochemical vectors to the current noisy ``x_t['bb_ca']`` state."""
    if not (rotate or translate):
        return chirality_vectors
    batch_size, n_tokens, feature_dim = chirality_vectors.shape
    n_blocks = feature_dim // 3
    valid_tokens = batch["padding_mask"]
    frames = batch["chiral_frame_atoms"]
    bi, ci, blocks = torch.where((frames[..., 0] >= 0) & valid_tokens[..., None])
    if bi.numel() == 0:
        return chirality_vectors * valid_tokens[..., None]
    noisy_anchor_coords = batch["x_t"]["bb_ca"].float()
    origins = frames[bi, ci, blocks, :2]
    neighbors = frames[bi, ci, blocks, 2:]
    present_neighbors = neighbors >= 0
    neighbors = neighbors.clamp_min(0)
    packed = chirality_vectors.reshape(batch_size, n_tokens, n_blocks, 3)
    supplied_vectors = packed[bi[:, None], neighbors, blocks[:, None]].float()
    noisy_origin = noisy_anchor_coords[bi[:, None], origins].mean(-2, keepdim=True)
    noisy_vectors = noisy_anchor_coords[bi[:, None], neighbors] - noisy_origin
    if not (
        (valid_tokens[bi[:, None], neighbors] | ~present_neighbors).all() & valid_tokens[bi[:, None], origins].all()
    ):
        raise ValueError("Chiral frame references padding tokens")
    if not (
        (torch.isfinite(supplied_vectors).all(-1) | ~present_neighbors).all()
        & (torch.isfinite(noisy_vectors).all(-1) | ~present_neighbors).all()
    ):
        raise ValueError("Nonfinite chiral conditioning or noisy coordinates")
    with torch.autocast(device_type=chirality_vectors.device.type, enabled=False):
        frame_index = torch.zeros(
            batch_size,
            n_tokens * n_blocks,
            device=chirality_vectors.device,
            dtype=torch.long,
        )
        frame_index[bi, ci * n_blocks + blocks] = torch.arange(1, len(bi) + 1, device=chirality_vectors.device)
        owners = batch["chiral_slot_owner"]
        slot_indices = frame_index[
            torch.arange(batch_size, device=chirality_vectors.device)[:, None, None],
            owners.clamp_min(0),
        ]
        aligned = packed
        if rotate:
            supplied_vectors = torch.where(present_neighbors[..., None], supplied_vectors, 0.0)
            noisy_vectors = torch.where(present_neighbors[..., None], noisy_vectors, 0.0)
            norms = torch.linalg.vector_norm(noisy_vectors, dim=-1, keepdim=True)
            noisy_vectors = noisy_vectors / norms.clamp_min(1e-8)
            covariance = supplied_vectors.transpose(-1, -2) @ noisy_vectors
            rotation = proper_rotation(covariance)
            rotations = torch.cat([torch.eye(3, device=chirality_vectors.device)[None], rotation])
            aligned = torch.einsum("bnsx,bnsxy->bnsy", packed.float(), rotations[slot_indices])
        if translate:
            translations = torch.cat([noisy_origin.new_zeros(1, 3), noisy_origin[:, 0]])
            aligned = aligned + translations[slot_indices]
        aligned = torch.where((owners >= 0)[..., None], aligned, packed)
    return aligned.reshape_as(chirality_vectors) * valid_tokens[..., None]


@torch.no_grad()
def align_internal_coords(
    supplied_coords: Tensor,
    coord_group_ids: Tensor,
    conditioned_atoms: Tensor,
    noisy_anchor_coords: Tensor,
    valid_tokens: Tensor,
    translate: bool = False,
    *,
    rotate: bool = True,
) -> Tensor:
    """Align each internal-coordinate group using its slot-1 CA/atomized anchors."""
    if not (rotate or translate):
        return supplied_coords
    result = torch.zeros_like(supplied_coords)
    for b in range(supplied_coords.shape[0]):
        valid_conditioned_atoms = conditioned_atoms[b] & valid_tokens[b, :, None]
        for group in torch.unique(coord_group_ids[b][valid_conditioned_atoms]):
            group_atoms = valid_conditioned_atoms & (coord_group_ids[b] == group)
            group_anchor_tokens = group_atoms[:, 1]
            if not group_anchor_tokens.any():
                result[b][group_atoms] = supplied_coords[b][group_atoms]
                continue
            supplied_anchors = supplied_coords[b, group_anchor_tokens, 1].float()
            noisy_anchors = noisy_anchor_coords[b, group_anchor_tokens].float()
            if not torch.isfinite(supplied_anchors).all() or not torch.isfinite(noisy_anchors).all():
                raise ValueError("Nonfinite internal conditioning or noisy anchor coordinates")
            supplied_centroid = supplied_anchors.mean(0)
            noisy_centroid = noisy_anchors.mean(0)
            with torch.autocast(device_type=supplied_coords.device.type, enabled=False):
                aligned = supplied_coords[b][group_atoms].float() - supplied_centroid
                if rotate:
                    rotation = proper_rotation(
                        (supplied_anchors - supplied_centroid).T @ (noisy_anchors - noisy_centroid)
                    )
                    aligned = aligned @ rotation
                if translate:
                    aligned = aligned + noisy_centroid
                result[b][group_atoms] = aligned
    return result
