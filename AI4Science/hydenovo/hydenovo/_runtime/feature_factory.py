"""Sequence and pair feature factories (pure PyTorch, zero atomworks/einops/jaxtyping).

Includes exact static-feature precomputation across denoising steps (``precompute_static`` /
``forward_with_static``) and direct embedding projection for one-hot distance bins.
"""
from __future__ import annotations

import logging
import math
from functools import lru_cache
from typing import Any, Literal

import torch
import torch.nn as nn
import torch.nn.functional as F

from .align import align_chirality, align_internal_coords
from .conditions import (
    C_CATH,
    C_CENTROID,
    C_CRD,
    C_CRDGRP,
    C_HB,
    C_HOT,
    C_HPHOB,
    C_IDXGRP,
    C_INTCRD,
    C_MCOORD,
    C_PICATION,
    C_PISTACK,
    C_RAS,
    C_SALT,
    C_SEC,
    C_SEQ,
    MAX_OVERLAPPING_CENTERS,
    SEQUENCE_PROBABILITY_CONDITIONS,
    HBondEnum,
    MetalCoordEnum,
    PiCationEnum,
    RasaEnum,
    SaltBridgeEnum,
)
from .norm import make_norm
from .vocab import NUM_TOKEN_TYPES, UNIFIED_ATOM37_ENCODING, TokenType

logger = logging.getLogger(__name__)

RECYCLE_GRAD_DEPTHS = {"last": 1, "last2": 2}

_HB_DONOR, _HB_ACCEPTOR, _HB_BOTH = int(HBondEnum.DONOR), int(HBondEnum.ACCEPTOR), int(HBondEnum.BOTH)
_PC_AROMATIC, _PC_CATION, _PC_BOTH = int(PiCationEnum.AROMATIC), int(PiCationEnum.CATION), int(PiCationEnum.BOTH)
_SALT_NONE = int(SaltBridgeEnum.NONE)
_MCOORD_NONE = int(MetalCoordEnum.NONE)

# Features whose outputs depend on the denoising trajectory state (x_t, t, recycle_remaining).
_ALWAYS_DYNAMIC_FEATS = frozenset(
    {
        "xt_bb_ca",
        "xt_local_latents",
        "xt_bb_ca_pair_dists",
        "time_emb_bb_ca",
        "time_emb_local_latents",
        "recycle_remaining",
    }
)


def _require_condition_in_batch(batch: dict, full_name: str, feature_name: str) -> None:
    if full_name not in batch:
        raise KeyError(
            f"{feature_name}: required conditioning annotation '{full_name}' is missing from the batch."
        )


@lru_cache(maxsize=128)
def _warn_once(msg: str) -> None:
    logger.warning(msg)


def get_time_embedding(t: torch.Tensor, edim: int, max_positions: int = 2000) -> torch.Tensor:
    assert len(t.shape) == 1
    t = t * max_positions
    half_dim = edim // 2
    emb = math.log(max_positions) / (half_dim - 1)
    emb = torch.exp(torch.arange(half_dim, dtype=torch.float32, device=t.device) * -emb)
    emb = t.float()[:, None] * emb[None, :]
    emb = torch.cat([torch.sin(emb), torch.cos(emb)], dim=1)
    if edim % 2 == 1:
        emb = F.pad(emb, (0, 1), mode="constant")
    return emb


def one_hot_pair_feature(indices: torch.Tensor, num_classes: int) -> torch.Tensor:
    device_type = indices.device.type
    dtype = torch.get_autocast_dtype(device_type) if torch.is_autocast_enabled(device_type) else torch.float32
    out = torch.zeros((*indices.shape, num_classes), device=indices.device, dtype=dtype)
    return out.scatter_(-1, indices.unsqueeze(-1), 1.0)


def bin_and_one_hot(tensor: torch.Tensor, bin_limits: torch.Tensor) -> torch.Tensor:
    bin_indices = torch.bucketize(tensor, bin_limits)
    return one_hot_pair_feature(bin_indices, len(bin_limits) + 1)


def bin_pairwise_distances(x: torch.Tensor, min_dist: float, max_dist: float, dim: int) -> torch.Tensor:
    pair_dists_nm = torch.cdist(x.float(), x.float(), compute_mode="donot_use_mm_for_euclid_dist")
    bin_limits = torch.linspace(min_dist, max_dist, dim - 1, device=x.device, dtype=pair_dists_nm.dtype)
    return bin_and_one_hot(pair_dists_nm, bin_limits)


class Feature(nn.Module):
    """Base class for features."""

    def __init__(self, dim: int) -> None:
        super().__init__()
        self.dim = dim

    def get_dim(self) -> int:
        return self.dim

    def forward(self, batch: dict) -> torch.Tensor:
        raise NotImplementedError

    def extract_bs_and_n(self, batch: dict) -> tuple[int, int]:
        if "x_t" in batch and "bb_ca" in batch["x_t"]:
            v = batch["x_t"]["bb_ca"]
        elif "coords" in batch:
            v = batch["coords"]
        elif "z_latent" in batch:
            v = batch["z_latent"]
        elif "padding_mask" in batch:
            v = batch["padding_mask"]
        else:
            raise OSError("Cannot extract batch size and n from batch")
        return int(v.shape[0]), int(v.shape[1])

    def extract_device(self, batch: dict) -> torch.device:
        if "x_t" in batch and "bb_ca" in batch["x_t"]:
            return batch["x_t"]["bb_ca"].device
        if "coords" in batch:
            return batch["coords"].device
        if "z_latent" in batch:
            return batch["z_latent"].device
        if "padding_mask" in batch:
            return batch["padding_mask"].device
        raise OSError("Cannot extract device from batch")


class ZeroFeat(Feature):
    def __init__(
        self,
        dim_feats_out: int = 128,
        mode: Literal["seq", "pair"] = "seq",
        name: str | None = None,
        **kwargs: Any,
    ) -> None:
        super().__init__(dim=dim_feats_out)
        self.mode = mode

    def forward(self, batch: dict) -> torch.Tensor:
        b, n = self.extract_bs_and_n(batch)
        device = self.extract_device(batch)
        if self.mode == "seq":
            return torch.zeros((b, n, self.dim), device=device)
        if self.mode == "pair":
            return torch.zeros((b, n, n, self.dim), device=device)
        raise OSError(f"Invalid mode {self.mode!r} for ZeroFeat")


class FoldEmbeddingSeqFeat(Feature):
    def __init__(self, cath_emb_dim: int = 32, **kwargs: Any) -> None:
        super().__init__(dim=cath_emb_dim * 3)
        self.register_buffer("_device_param", torch.tensor(0), persistent=False)
        self.embedding_C = nn.Embedding(5 + 1, cath_emb_dim)
        self.embedding_A = nn.Embedding(43 + 1, cath_emb_dim)
        self.embedding_T = nn.Embedding(1472 + 1, cath_emb_dim)

    def forward(self, batch: dict) -> torch.Tensor:
        cath_codes = batch[C_CATH.full_name] + 1
        return torch.cat(
            [
                self.embedding_C(cath_codes[:, :, 0]),
                self.embedding_A(cath_codes[:, :, 1]),
                self.embedding_T(cath_codes[:, :, 2]),
            ],
            dim=-1,
        )


class TimeEmbeddingBatchFeat(Feature):
    def __init__(self, data_mode_use: str, t_emb_dim: int, **kwargs: Any) -> None:
        super().__init__(dim=t_emb_dim)
        self.data_mode_use = data_mode_use

    def forward(self, batch: dict) -> torch.Tensor:
        return get_time_embedding(batch["t"][self.data_mode_use], edim=self.dim)


class RecycleRemainingBatchFeat(Feature):
    def __init__(self, recycle: dict, **kwargs: Any) -> None:
        grad = recycle.get("grad", "last")
        if grad == "all":
            grad_depth = recycle.get("training_max_recycles")
            if not isinstance(grad_depth, int) or grad_depth < 1:
                raise ValueError("recycle_remaining with grad=all requires positive training_max_recycles")
        elif grad in RECYCLE_GRAD_DEPTHS:
            grad_depth = RECYCLE_GRAD_DEPTHS[grad]
        else:
            raise ValueError(f"nn.recycle.grad must be one of last|last2|all, got {grad!r}")
        conditioning_dim = recycle.get("conditioning_dim", grad_depth)
        if not isinstance(conditioning_dim, int) or conditioning_dim < 1:
            raise ValueError("nn.recycle.conditioning_dim must be a positive integer")
        super().__init__(dim=conditioning_dim)

    def forward(self, batch: dict) -> torch.Tensor:
        mask = batch["padding_mask"]
        remaining = batch.get("recycle_remaining")
        if remaining is None:
            return batch["x_t"]["bb_ca"].new_zeros((mask.shape[0], self.dim))
        indices = torch.full((mask.shape[0],), min(remaining, self.dim - 1), device=mask.device, dtype=torch.long)
        return one_hot_pair_feature(indices, self.dim)


class XtBBCASeqFeat(Feature):
    def __init__(self, **kwargs: Any) -> None:
        super().__init__(dim=3)

    def forward(self, batch: dict) -> torch.Tensor:
        return batch["x_t"]["bb_ca"]


class XtLocalLatentsSeqFeat(Feature):
    def __init__(self, latent_dim: int, **kwargs: Any) -> None:
        super().__init__(dim=latent_dim)

    def forward(self, batch: dict) -> torch.Tensor:
        return batch["x_t"]["local_latents"]


class CaCoorsNanometersSeqFeat(Feature):
    def __init__(self, **kwargs: Any) -> None:
        super().__init__(dim=3)

    def forward(self, batch: dict) -> torch.Tensor:
        if "ca_coors_nm" in batch:
            return batch["ca_coors_nm"]
        return batch["coords_nm"][:, :, 1, :]


class AtomChargeSeqFeat(Feature):
    _CHARGE_OFFSET = 4
    _NUM_CLASSES = 11

    def __init__(self, charge_emb_dim: int = 16, **kwargs: Any) -> None:
        super().__init__(dim=charge_emb_dim)
        self._has_logged = False
        self.embedding = nn.Embedding(self._NUM_CLASSES, charge_emb_dim)
        if self.embedding.weight.device.type != "meta":
            self._init_embedding_from_charge_values(charge_emb_dim)

    def _init_embedding_from_charge_values(self, dim: int) -> None:
        charges = torch.arange(-self._CHARGE_OFFSET, self._NUM_CLASSES - self._CHARGE_OFFSET, dtype=torch.float32)
        with torch.no_grad():
            half = dim // 2
            i = torch.arange(half, dtype=torch.float32)
            freqs = 1.0 / (10.0 ** (2 * i / dim))
            for idx, c in enumerate(charges):
                self.embedding.weight[idx, 0::2] = torch.sin(c * freqs)
                self.embedding.weight[idx, 1::2] = torch.cos(c * freqs)

    @classmethod
    def embed_charge(cls, embedding: nn.Embedding, charges: torch.Tensor) -> torch.Tensor:
        indices = (charges.long() + cls._CHARGE_OFFSET).clamp(0, cls._NUM_CLASSES - 1)
        return embedding(indices)

    def forward(self, batch: dict) -> torch.Tensor:
        b, n = self.extract_bs_and_n(batch)
        device = self.extract_device(batch)
        if "charge" in batch and "token_type" in batch:
            charge_slot1 = batch["charge"][:, :, 1].long()
            emb = self.embed_charge(self.embedding, charge_slot1)
            is_atomized = (batch["token_type"] == TokenType.ATOMIZED).unsqueeze(-1)
            return emb * is_atomized
        if not self._has_logged:
            logger.warning("No charge/token_type in batch, returning zeros for AtomChargeSeqFeat")
            self._has_logged = True
        return torch.zeros(b, n, self.dim, device=device) + 0.0 * self.embedding.weight.sum()


class Atom37ElementChargeEmbeddingSeqFeat(Feature):
    def __init__(self, charge_emb_dim: int = 16, **kwargs: Any) -> None:
        super().__init__(dim=37 * (8 + charge_emb_dim))
        self.element_embedding = nn.Embedding(119, 8)
        self.charge_embedding = AtomChargeSeqFeat(charge_emb_dim=charge_emb_dim).embedding

    def forward(self, batch: dict) -> torch.Tensor:
        mask = batch["atom37_mask"].bool()
        elements = batch["ground_truth_element"].long().masked_fill(~mask, 0)
        charges = batch["charge"].long().masked_fill(~mask, 0)
        encoded = torch.cat(
            (self.element_embedding(elements), AtomChargeSeqFeat.embed_charge(self.charge_embedding, charges)),
            dim=-1,
        )
        return (encoded * mask.unsqueeze(-1)).flatten(start_dim=-2)


class IncidentBondTypeCountsSeqFeat(Feature):
    def __init__(self, **kwargs: Any) -> None:
        super().__init__(dim=37 * 10)

    def forward(self, batch: dict) -> torch.Tensor:
        counts = batch["incident_bond_type_counts"].float()
        return (counts * batch["atom37_mask"].unsqueeze(-1)).flatten(start_dim=-2)


class ConditionalResidueTypeSeqFeat(Feature):
    def __init__(self, num_classes: int | None = None, learnable: bool = False, **kwargs: Any) -> None:
        if num_classes is None:
            num_classes = kwargs.get("n_residue_types", UNIFIED_ATOM37_ENCODING.n_tokens)
        super().__init__(dim=num_classes)
        self._has_logged = False
        self.num_classes = num_classes
        self.embedding = nn.Embedding(num_classes, num_classes)
        if not learnable:
            if self.embedding.weight.device.type != "meta":
                self.embedding.weight.data = torch.eye(num_classes)
            self.embedding.weight.requires_grad = False

    def forward(self, batch: dict) -> torch.Tensor:
        if C_SEQ.full_name in batch:
            rtype = batch[C_SEQ.full_name]
            seq_cond_mask = rtype != UNIFIED_ATOM37_ENCODING.token_to_idx["<M>"]
            rtype = rtype * seq_cond_mask
            rtype_embedded = self.embedding(rtype)
            return rtype_embedded * seq_cond_mask[..., None]
        b, n = self.extract_bs_and_n(batch)
        device = self.extract_device(batch)
        if not self._has_logged:
            logger.warning("No %s in batch, returning zeros for ConditionalResidueTypeSeqFeat", C_SEQ.full_name)
            self._has_logged = True
        return torch.zeros(b, n, self.num_classes, device=device)


class TokenTypeSeqFeat(Feature):
    def __init__(self, token_type_emb_dim: int = 32, num_token_types: int | None = None, **kwargs: Any) -> None:
        super().__init__(dim=token_type_emb_dim)
        self.token_type_emb_dim = token_type_emb_dim
        if num_token_types is None:
            num_token_types = NUM_TOKEN_TYPES
        self.embedding = nn.Embedding(num_token_types, token_type_emb_dim)

    def forward(self, batch: dict) -> torch.Tensor:
        return self.embedding(batch["token_type"].long())


class Atom37NanometersCoorsSeqFeat(Feature):
    def __init__(self, rel: bool = False, **kwargs: Any) -> None:
        super().__init__(dim=37 * 4)
        self.rel = rel

    def forward(self, batch: dict) -> torch.Tensor:
        coors = batch["coords_nm"]
        coors_mask = batch["atom37_mask"] if "atom37_mask" in batch else batch["coord_mask"]
        coors = coors * coors_mask[..., None]
        if self.rel:
            ca_coors = coors[:, :, 1, :]
            coors = (coors - ca_coors[:, :, None, :]) * coors_mask[..., None]
        coors_flat = coors.flatten(start_dim=-2)
        return torch.cat([coors_flat, coors_mask.float()], dim=-1)


class ConditionalAtom37NanometersCoorsSeqFeat(Feature):
    def __init__(self, rel: bool = False, **kwargs: Any) -> None:
        super().__init__(dim=37 * 4)
        self.rel = rel
        self._has_logged = False

    def forward(self, batch: dict) -> torch.Tensor:
        if C_CRD.full_name in batch:
            conditioned_coords = batch[C_CRD.full_name]
            coors_mask = torch.isfinite(conditioned_coords).any(dim=-1)
            coors = (torch.nan_to_num(conditioned_coords, nan=0.0) / 10.0) * coors_mask[..., None]
            if self.rel:
                ca_coors = coors[:, :, 1, :]
                coors = (coors - ca_coors[:, :, None, :]) * coors_mask[..., None]
            return torch.cat([coors.flatten(start_dim=-2), coors_mask.float()], dim=-1)
        b, n = self.extract_bs_and_n(batch)
        device = self.extract_device(batch)
        if not self._has_logged:
            logger.warning("No %s in batch, returning zeros", C_CRD.full_name)
            self._has_logged = True
        return torch.zeros(b, n, self.dim, device=device)


class ConditionalAtom37NanometersInternalCoorsSeqFeat(Feature):
    def __init__(
        self,
        noise_align_internal_coords: bool = False,
        noise_align_internal_coords_translate: bool = False,
        **kwargs: Any,
    ) -> None:
        super().__init__(dim=37 * 4)
        self._has_logged = False
        self.noise_align = noise_align_internal_coords
        self.translate = noise_align_internal_coords_translate

    def forward(self, batch: dict) -> torch.Tensor:
        if C_INTCRD.full_name in batch and C_CRDGRP.full_name in batch:
            conditioned_internal_coords = batch[C_INTCRD.full_name]
            coord_groups = batch[C_CRDGRP.full_name]
            internal_coords_mask = (coord_groups != C_CRDGRP.UNKNOWN_COORDS) & (
                coord_groups != C_CRDGRP.KNOWN_ABSOLUTE_COORDS
            )
            internal_coords = (torch.nan_to_num(conditioned_internal_coords) / 10.0) * internal_coords_mask[..., None]
            if self.noise_align or self.translate:
                selected = internal_coords_mask & batch["padding_mask"][..., None]
                if not torch.isfinite(conditioned_internal_coords[selected]).all():
                    raise ValueError("Internal-coordinate conditioning must be finite within each supplied group")
                internal_coords = align_internal_coords(
                    internal_coords,
                    coord_groups,
                    internal_coords_mask,
                    batch["x_t"]["bb_ca"],
                    batch["padding_mask"],
                    translate=self.translate,
                    rotate=self.noise_align,
                )
            return torch.cat([internal_coords.flatten(start_dim=-2), internal_coords_mask.float()], dim=-1)
        b, n = self.extract_bs_and_n(batch)
        device = self.extract_device(batch)
        if not self._has_logged:
            logger.warning("Missing %s or %s in batch, returning zeros", C_INTCRD.full_name, C_CRDGRP.full_name)
            self._has_logged = True
        return torch.zeros(b, n, self.dim, device=device)


class ChiralitySeqFeat(Feature):
    def __init__(
        self, noise_align_chirality: bool = False, noise_align_chirality_translate: bool = False, **kwargs: Any
    ) -> None:
        super().__init__(dim=MAX_OVERLAPPING_CENTERS * 3)
        self.noise_align = noise_align_chirality
        self.translate = noise_align_chirality_translate

    def forward(self, batch: dict) -> torch.Tensor:
        if "chirality" in batch:
            feature = batch["chirality"].float()
            if self.noise_align or self.translate:
                return align_chirality(feature, batch, translate=self.translate, rotate=self.noise_align)
            return feature
        b, n = self.extract_bs_and_n(batch)
        device = self.extract_device(batch)
        _warn_once("No chirality in batch, returning zeros")
        return torch.zeros(b, n, self.dim, device=device)


class CoordGroupSeqFeat(Feature):
    def __init__(self, **kwargs: Any) -> None:
        super().__init__(dim=37)

    def forward(self, batch: dict) -> torch.Tensor:
        coord_group = batch[C_CRDGRP.full_name].long().clone()
        non_padding_mask = coord_group != C_CRDGRP.UNKNOWN_COORDS
        if non_padding_mask.any():
            unique_groups, inverse_indices = torch.unique(coord_group[non_padding_mask], return_inverse=True)
            permuted_index_groups = torch.randperm(len(unique_groups), device=coord_group.device)
            coord_group[non_padding_mask] = permuted_index_groups[inverse_indices]
        return coord_group.float()


class LatentVariableSeqFeat(Feature):
    def __init__(self, latent_z_dim: int, **kwargs: Any) -> None:
        super().__init__(dim=latent_z_dim)

    def forward(self, batch: dict) -> torch.Tensor:
        return batch["z_latent"]


class RasaBinnedSeqFeat(Feature):
    def __init__(self, **kwargs: Any) -> None:
        super().__init__(dim=37)

    def forward(self, batch: dict) -> torch.Tensor:
        if C_RAS.full_name not in batch:
            b, n = self.extract_bs_and_n(batch)
            return torch.zeros(b, n, 37, device=self.extract_device(batch))
        rasa_atom37 = batch[C_RAS.full_name].float().clone()
        rasa_atom37[~batch["atom37_mask"].bool()] = float(RasaEnum.UNSPECIFIED)
        return rasa_atom37


class ChainCentroidXyzSeqFeat(Feature):
    def __init__(self, **kwargs: Any) -> None:
        super().__init__(dim=3)

    def forward(self, batch: dict) -> torch.Tensor:
        if C_CENTROID.full_name not in batch:
            b, n = self.extract_bs_and_n(batch)
            _warn_once("No C_CENTROID in batch, returning zeros")
            return torch.zeros(b, n, self.dim, device=self.extract_device(batch))
        centroid_angstrom = batch[C_CENTROID.full_name].float()
        included = torch.isfinite(centroid_angstrom).all(dim=-1)
        return torch.where(included.unsqueeze(-1), centroid_angstrom / 10.0, torch.zeros_like(centroid_angstrom))


class SecondaryStructureSeqFeat(Feature):
    def __init__(self, embed_dim: int = 16, **kwargs: Any) -> None:
        super().__init__(dim=embed_dim)
        self.ss_embedding = nn.Embedding(4, embed_dim, padding_idx=0)

    def forward(self, batch: dict) -> torch.Tensor:
        if C_SEC.full_name not in batch:
            b, n = self.extract_bs_and_n(batch)
            return torch.zeros(b, n, self.dim, device=self.extract_device(batch)) + 0.0 * self.ss_embedding.weight.sum()
        return self.ss_embedding(batch[C_SEC.full_name].long())


class ModernizedHydrogenBondSeqFeat(Feature):
    def __init__(self, **kwargs: Any) -> None:
        super().__init__(dim=74)

    def forward(self, batch: dict) -> torch.Tensor:
        _require_condition_in_batch(batch, C_HB.full_name, "ModernizedHydrogenBondSeqFeat")
        hb = batch[C_HB.full_name]
        atom37_mask = batch["atom37_mask"].float()
        is_donor = ((hb == _HB_DONOR) | (hb == _HB_BOTH)).float() * atom37_mask
        is_acceptor = ((hb == _HB_ACCEPTOR) | (hb == _HB_BOTH)).float() * atom37_mask
        return torch.cat([is_donor, is_acceptor], dim=-1)


class PiStackingSeqFeat(Feature):
    def __init__(self, **kwargs: Any) -> None:
        super().__init__(dim=37)

    def forward(self, batch: dict) -> torch.Tensor:
        _require_condition_in_batch(batch, C_PISTACK.full_name, "PiStackingSeqFeat")
        return batch[C_PISTACK.full_name].float() * batch["atom37_mask"].float()


class PiCationSeqFeat(Feature):
    def __init__(self, **kwargs: Any) -> None:
        super().__init__(dim=74)

    def forward(self, batch: dict) -> torch.Tensor:
        _require_condition_in_batch(batch, C_PICATION.full_name, "PiCationSeqFeat")
        pc = batch[C_PICATION.full_name]
        atom37_mask = batch["atom37_mask"].float()
        is_aromatic = ((pc == _PC_AROMATIC) | (pc == _PC_BOTH)).float() * atom37_mask
        is_cation = ((pc == _PC_CATION) | (pc == _PC_BOTH)).float() * atom37_mask
        return torch.cat([is_aromatic, is_cation], dim=-1)


class SaltBridgeSeqFeat(Feature):
    def __init__(self, **kwargs: Any) -> None:
        super().__init__(dim=37)

    def forward(self, batch: dict) -> torch.Tensor:
        _require_condition_in_batch(batch, C_SALT.full_name, "SaltBridgeSeqFeat")
        return (batch[C_SALT.full_name].long() != _SALT_NONE).float() * batch["atom37_mask"].float()


class HydrophobicSeqFeat(Feature):
    def __init__(self, **kwargs: Any) -> None:
        super().__init__(dim=37)

    def forward(self, batch: dict) -> torch.Tensor:
        _require_condition_in_batch(batch, C_HPHOB.full_name, "HydrophobicSeqFeat")
        return batch[C_HPHOB.full_name].float() * batch["atom37_mask"].float()


class MetalCoordinationSeqFeat(Feature):
    def __init__(self, **kwargs: Any) -> None:
        super().__init__(dim=37)

    def forward(self, batch: dict) -> torch.Tensor:
        _require_condition_in_batch(batch, C_MCOORD.full_name, "MetalCoordinationSeqFeat")
        return (batch[C_MCOORD.full_name].long() != _MCOORD_NONE).float() * batch["atom37_mask"].float()


class HotspotSeqFeat(Feature):
    def __init__(self, **kwargs: Any) -> None:
        super().__init__(dim=37)

    def forward(self, batch: dict) -> torch.Tensor:
        if C_HOT.full_name not in batch:
            b, n = self.extract_bs_and_n(batch)
            return torch.zeros(b, n, 37, device=self.extract_device(batch))
        return batch[C_HOT.full_name].float() * batch["atom37_mask"].float()


class SequenceProbabilitiesSeqFeat(Feature):
    def __init__(self, **kwargs: Any) -> None:
        super().__init__(dim=2 * len(SEQUENCE_PROBABILITY_CONDITIONS))

    def forward(self, batch: dict) -> torch.Tensor:
        probabilities = torch.stack(
            [batch[condition.full_name] for condition in SEQUENCE_PROBABILITY_CONDITIONS], dim=-1
        ).float()
        masks = ~torch.isnan(probabilities)
        return torch.cat((probabilities.masked_fill(~masks, 0.0), masks.float()), dim=-1)


class AtomicElementSeqFeat(Feature):
    def __init__(self, max_atomic_num: int = 128, element_emb_dim: int = 16, **kwargs: Any) -> None:
        super().__init__(dim=element_emb_dim)
        self._has_logged = False
        self.max_atomic_num = max_atomic_num
        self.embedding = nn.Embedding(max_atomic_num, element_emb_dim)

    def forward(self, batch: dict) -> torch.Tensor:
        b, n = self.extract_bs_and_n(batch)
        device = self.extract_device(batch)
        if "element" in batch and "token_type" in batch:
            element_slot1 = batch["element"][:, :, 1].long().clamp(0, self.max_atomic_num - 1)
            emb = self.embedding(element_slot1)
            is_atomized = (batch["token_type"] == TokenType.ATOMIZED).unsqueeze(-1)
            return emb * is_atomized
        if not self._has_logged:
            logger.warning("No element/token_type in batch, returning zeros for AtomicElementSeqFeat")
            self._has_logged = True
        return torch.zeros(b, n, self.dim, device=device) + 0.0 * self.embedding.weight.sum()


class ChainIdxSeqFeat(Feature):
    def __init__(self, **kwargs: Any) -> None:
        super().__init__(dim=1)

    def forward(self, batch: dict) -> torch.Tensor:
        return batch["chain_iid"].unsqueeze(-1).float()


class NucleicSecondaryStructureStateSeqFeat(Feature):
    def __init__(self, **kwargs: Any) -> None:
        super().__init__(dim=2)
        self._has_logged = False

    def forward(self, batch: dict[str, Any]) -> torch.Tensor:
        b, n = self.extract_bs_and_n(batch)
        device = self.extract_device(batch)
        if "na_ss_state" in batch and "na_ss_state_mask" in batch:
            na_ss_state = batch["na_ss_state"].to(device=device, dtype=torch.float32)[..., None]
            na_ss_state_mask = batch["na_ss_state_mask"].to(device=device, dtype=torch.float32)[..., None]
            return torch.cat([na_ss_state, na_ss_state_mask], dim=-1)
        if not self._has_logged:
            logger.warning("No na_ss_state in batch, returning zeros")
            self._has_logged = True
        return torch.zeros(b, n, self.dim, device=device)


# --- Pair features ---


class IndexGroupPairFeat(Feature):
    def __init__(self, **kwargs: Any) -> None:
        super().__init__(dim=1)

    def forward(self, batch: dict) -> torch.Tensor:
        idx_group = batch[C_IDXGRP.full_name].long()
        return (idx_group[:, :, None] == idx_group[:, None, :]).unsqueeze(-1).float()


class TokenBondPathLengthPairFeat(Feature):
    def __init__(self, seq_sep_dim: int, **kwargs: Any) -> None:
        super().__init__(dim=seq_sep_dim)

    def forward(self, batch: dict) -> torch.Tensor:
        clipped = batch["token_bond_path_length"].long().clamp(max=self.dim - 1)
        return one_hot_pair_feature(clipped, num_classes=self.dim)


class XtBBCAPairwiseDistancesPairFeat(Feature):
    def __init__(self, xt_pair_dist_dim: int, xt_pair_dist_min: float, xt_pair_dist_max: float, **kwargs: Any) -> None:
        super().__init__(dim=xt_pair_dist_dim)
        self.min_dist = float(xt_pair_dist_min)
        self.max_dist = float(xt_pair_dist_max)
        self._cached_limits: torch.Tensor | None = None

    def _get_limits(self, device: torch.device, dtype: torch.dtype) -> torch.Tensor:
        lim = self._cached_limits
        if lim is None or lim.device != device or lim.dtype != dtype:
            lim = torch.linspace(self.min_dist, self.max_dist, self.dim - 1, device=device, dtype=dtype)
            self._cached_limits = lim
        return lim

    def bin_indices(self, batch: dict) -> torch.Tensor:
        x = batch["x_t"]["bb_ca"].float()
        pair_dists_nm = torch.cdist(x, x, compute_mode="donot_use_mm_for_euclid_dist")
        return torch.bucketize(pair_dists_nm, self._get_limits(x.device, pair_dists_nm.dtype))

    def forward(self, batch: dict) -> torch.Tensor:
        return one_hot_pair_feature(self.bin_indices(batch), self.dim)


class CaCoorsNanometersPairwiseDistancesPairFeat(Feature):
    def __init__(self, **kwargs: Any) -> None:
        super().__init__(dim=30)
        self.min_dist = 0.1
        self.max_dist = 3.0

    def forward(self, batch: dict) -> torch.Tensor:
        ca_coors = batch["ca_coors_nm"] if "ca_coors_nm" in batch else batch["coords_nm"][:, :, 1, :]
        return bin_pairwise_distances(ca_coors, self.min_dist, self.max_dist, self.dim)


class BackbonePairDistancesNanometerPairFeat(Feature):
    def __init__(self, **kwargs: Any) -> None:
        super().__init__(dim=4 * 21)

    def forward(self, batch: dict) -> torch.Tensor:
        coords = batch["coords_nm"]
        atom_mask = batch["atom37_mask"] if "atom37_mask" in batch else batch["coord_mask"]
        mask = atom_mask[:, :, 1]
        pair_mask = mask[:, None, :] * mask[:, :, None]
        has_cb = atom_mask[:, :, 3]

        N, CA, C, CB = coords[:, :, 0, :], coords[:, :, 1, :], coords[:, :, 2, :], coords[:, :, 3, :]
        CA_i = CA[:, :, None, :]
        CA_N = torch.linalg.norm(CA_i - N[:, None, :, :], dim=-1) * pair_mask
        CA_CA = torch.linalg.norm(CA_i - CA[:, None, :, :], dim=-1) * pair_mask
        CA_C = torch.linalg.norm(CA_i - C[:, None, :, :], dim=-1) * pair_mask
        CA_CB = torch.linalg.norm(CA_i - CB[:, None, :, :], dim=-1) * has_cb[:, None, :] * pair_mask

        bin_limits = torch.linspace(0.1, 2.0, 20, device=coords.device)
        feat = torch.cat([bin_and_one_hot(v, bin_limits) for v in (CA_N, CA_CA, CA_C, CA_CB)], dim=-1)
        return feat * pair_mask[..., None]


class MoleculeIdxPairFeat(Feature):
    def __init__(self, **kwargs: Any) -> None:
        super().__init__(dim=1)

    def forward(self, batch: dict) -> torch.Tensor:
        m = batch["molecule_iid"].long()
        return (m[:, :, None] == m[:, None, :]).unsqueeze(-1).float()


class MoleculeEntityPairFeat(Feature):
    def __init__(self, **kwargs: Any) -> None:
        super().__init__(dim=1)

    def forward(self, batch: dict) -> torch.Tensor:
        e = batch["molecule_entity_id"].long()
        return (e[:, :, None] == e[:, None, :]).unsqueeze(-1).float()


class CanonicalPolymerOrderingPairFeat(Feature):
    def __init__(self, **kwargs: Any) -> None:
        super().__init__(dim=1)
        self._has_logged = False

    def forward(self, batch: dict) -> torch.Tensor:
        if "canonical_polymer_ordering" in batch:
            return batch["canonical_polymer_ordering"][..., None].float()
        b, n = self.extract_bs_and_n(batch)
        if not self._has_logged:
            logger.warning("No canonical_polymer_ordering in batch, returning zeros")
            self._has_logged = True
        return torch.zeros(b, n, n, 1, device=self.extract_device(batch))


class BondMaskPairFeat(Feature):
    def __init__(self, **kwargs: Any) -> None:
        super().__init__(dim=1)
        self._has_logged = False

    def forward(self, batch: dict) -> torch.Tensor:
        if "bond_mask" in batch:
            return batch["bond_mask"][..., None].float()
        b, n = self.extract_bs_and_n(batch)
        if not self._has_logged:
            logger.warning("No bond_mask in batch, returning zeros")
            self._has_logged = True
        return torch.zeros(b, n, n, 1, device=self.extract_device(batch))


class BondOrderPairFeat(Feature):
    def __init__(self, num_bond_orders: int = 5, **kwargs: Any) -> None:
        super().__init__(dim=num_bond_orders)
        self._has_logged = False
        self.num_bond_orders = num_bond_orders

    def forward(self, batch: dict) -> torch.Tensor:
        if "bond_order" in batch:
            return one_hot_pair_feature(batch["bond_order"].long(), num_classes=self.num_bond_orders)
        b, n = self.extract_bs_and_n(batch)
        if not self._has_logged:
            logger.warning("No bond_order in batch, returning zeros")
            self._has_logged = True
        return torch.zeros(b, n, n, self.num_bond_orders, device=self.extract_device(batch))


class IsAromaticPairFeat(Feature):
    def __init__(self, **kwargs: Any) -> None:
        super().__init__(dim=1)
        self._has_logged = False

    def forward(self, batch: dict) -> torch.Tensor:
        if "is_aromatic" in batch:
            return batch["is_aromatic"][..., None].float()
        b, n = self.extract_bs_and_n(batch)
        if not self._has_logged:
            logger.warning("No is_aromatic in batch, returning zeros")
            self._has_logged = True
        return torch.zeros(b, n, n, 1, device=self.extract_device(batch))


class NucleicSecondaryStructurePairFeat(Feature):
    def __init__(self, **kwargs: Any) -> None:
        super().__init__(dim=2)
        self._has_logged = False

    def forward(self, batch: dict[str, Any]) -> torch.Tensor:
        b, n = self.extract_bs_and_n(batch)
        device = self.extract_device(batch)
        if "na_ss_pair" in batch and "na_ss_pair_mask" in batch:
            na_ss_pair = batch["na_ss_pair"].to(device=device, dtype=torch.float32)[..., None]
            na_ss_pair_mask = batch["na_ss_pair_mask"].to(device=device, dtype=torch.float32)[..., None]
            return torch.cat([na_ss_pair, na_ss_pair_mask], dim=-1)
        if not self._has_logged:
            logger.warning("No na_ss_pair in batch, returning zeros")
            self._has_logged = True
        return torch.zeros(b, n, n, self.dim, device=device)


class FeatureFactory(nn.Module):
    """Concatenate and linearly project sequence or pair features with exact static caching."""

    def __init__(
        self,
        feats: list[str] | None,
        dim_feats_out: int,
        use_ln_out: bool,
        mode: Literal["seq", "pair"],
        compact: bool = False,
        **kwargs: Any,
    ) -> None:
        super().__init__()
        self.mode = mode
        self.compact = compact
        self.feat_names: tuple[str, ...] = tuple(feats or ())
        self.ret_zero = len(self.feat_names) == 0
        if self.ret_zero:
            self.zero_creator = ZeroFeat(dim_feats_out=dim_feats_out, mode=mode)
            self._feat_slices: tuple[tuple[int, int], ...] = ()
            return

        self.feat_creators = nn.ModuleList([self.get_creator(f, **kwargs) for f in self.feat_names])
        slices: list[tuple[int, int]] = []
        offset = 0
        for creator in self.feat_creators:
            dim = creator.get_dim()
            slices.append((offset, offset + dim))
            offset += dim
        self._feat_slices = tuple(slices)
        self.ln_out = make_norm(dim_feats_out) if use_ln_out else nn.Identity()
        self.linear_out = nn.Linear(offset, dim_feats_out, bias=False)

    def get_creator(self, f: str, **kwargs: Any) -> Feature:
        if f == "time_emb_bb_ca":
            return TimeEmbeddingBatchFeat(data_mode_use="bb_ca", **kwargs)
        if f == "time_emb_local_latents":
            return TimeEmbeddingBatchFeat(data_mode_use="local_latents", **kwargs)

        if self.mode == "seq":
            creators: dict[str, Any] = {
                "recycle_remaining": RecycleRemainingBatchFeat,
                "chain_idx_seq": ChainIdxSeqFeat,
                "token_type": TokenTypeSeqFeat,
                "incident_bond_type_counts": IncidentBondTypeCountsSeqFeat,
                "atom37_element_charge_embedding": Atom37ElementChargeEmbeddingSeqFeat,
                "ca_coors_nm": CaCoorsNanometersSeqFeat,
                "x1_a37coors_nm": lambda **kw: Atom37NanometersCoorsSeqFeat(rel=False, **kw),
                "x1_a37coors_nm_rel": lambda **kw: Atom37NanometersCoorsSeqFeat(rel=True, **kw),
                "xt_bb_ca": XtBBCASeqFeat,
                "xt_local_latents": XtLocalLatentsSeqFeat,
                "z_latent_seq": LatentVariableSeqFeat,
                "rasa_binned": RasaBinnedSeqFeat,
                "chain_centroid_xyz": ChainCentroidXyzSeqFeat,
                "secondary_structure": SecondaryStructureSeqFeat,
                "hbond_modernized": ModernizedHydrogenBondSeqFeat,
                "pistack": PiStackingSeqFeat,
                "pication": PiCationSeqFeat,
                "saltbridge": SaltBridgeSeqFeat,
                "hydrophobic": HydrophobicSeqFeat,
                "metal_coord": MetalCoordinationSeqFeat,
                "hotspot": HotspotSeqFeat,
                "sequence_probabilities": SequenceProbabilitiesSeqFeat,
                "na_ss_state": NucleicSecondaryStructureStateSeqFeat,
                "coord_group_seq": CoordGroupSeqFeat,
                "cath_code": FoldEmbeddingSeqFeat,
                "atom_charge": AtomChargeSeqFeat,
                "atomic_element": AtomicElementSeqFeat,
                "cond_residue_type": ConditionalResidueTypeSeqFeat,
                "cond_a37coors_nm": ConditionalAtom37NanometersCoorsSeqFeat,
                "cond_a37coors_internal_nm": ConditionalAtom37NanometersInternalCoorsSeqFeat,
                "chirality": ChiralitySeqFeat,
            }
            if f in creators:
                return creators[f](**kwargs)
            raise OSError(f"Sequence feature {f!r} not implemented.")

        if self.mode == "pair":
            pair_creators: dict[str, Any] = {
                "token_bond_path_length": TokenBondPathLengthPairFeat,
                "xt_bb_ca_pair_dists": XtBBCAPairwiseDistancesPairFeat,
                "ca_coors_nm_pair_dists": CaCoorsNanometersPairwiseDistancesPairFeat,
                "x1_bb_pair_dists_nm": BackbonePairDistancesNanometerPairFeat,
                "molecule_idx_pair": MoleculeIdxPairFeat,
                "molecule_entity_pair": MoleculeEntityPairFeat,
                "index_group_pair": IndexGroupPairFeat,
                "bond_mask": BondMaskPairFeat,
                "bond_order": BondOrderPairFeat,
                "is_aromatic": IsAromaticPairFeat,
                "na_ss_pair": NucleicSecondaryStructurePairFeat,
                "canonical_polymer_ordering": CanonicalPolymerOrderingPairFeat,
            }
            if f in pair_creators:
                return pair_creators[f](**kwargs)
            raise OSError(f"Pair feature {f!r} not implemented.")

        raise OSError(f"Wrong feature mode {self.mode!r}; expected 'seq' or 'pair'.")

    def apply_padding_mask(self, feature_tensor: torch.Tensor, mask: torch.Tensor | None) -> torch.Tensor:
        if mask is None:
            return feature_tensor
        if feature_tensor.ndim == 2:
            return feature_tensor * mask.any(dim=-1, keepdim=True)
        if self.mode == "seq":
            return feature_tensor * mask[..., None]
        if self.mode == "pair":
            mask_pair = mask[:, None, :] * mask[:, :, None]
            return feature_tensor * mask_pair[..., None]
        raise OSError(f"Wrong feature mode: {self.mode!r}")

    def _is_dynamic_for_batch(self, idx: int, batch: dict) -> bool:
        name = self.feat_names[idx]
        if name in _ALWAYS_DYNAMIC_FEATS:
            return True
        creator = self.feat_creators[idx]
        if name == "coord_group_seq":
            cg = batch.get(C_CRDGRP.full_name)
            return cg is not None and bool((cg != C_CRDGRP.UNKNOWN_COORDS).any().item())
        if name == "chirality":
            if not (getattr(creator, "noise_align", False) or getattr(creator, "translate", False)):
                return False
            frames = batch.get("chiral_frame_atoms")
            if frames is None or "chirality" not in batch:
                return False
            return bool(((frames[..., 0] >= 0) & batch["padding_mask"][..., None]).any().item())
        if name == "cond_a37coors_internal_nm":
            if not (getattr(creator, "noise_align", False) or getattr(creator, "translate", False)):
                return False
            return C_INTCRD.full_name in batch and C_CRDGRP.full_name in batch
        return False

    def _expand_spatial(self, feature: torch.Tensor, n: int) -> torch.Tensor:
        if feature.ndim != 2:
            return feature
        spatial_shape = (n,) if self.mode == "seq" else (n, n)
        return feature.reshape(feature.shape[0], *((1,) * len(spatial_shape)), -1).expand(-1, *spatial_shape, -1)

    @torch.no_grad()
    def precompute_static(self, batch: dict, *, all_valid: bool = False) -> dict[str, Any] | None:
        """Precompute the exact projected sum of all trajectory-invariant features.

        Because ``self.linear_out`` has ``bias=False``, splitting ``cat(features) @ W^T``
        into ``static_proj + dyn_proj`` is algebraically exact.
        """
        if self.ret_zero or self.linear_out.bias is not None:
            return None
        static_indices: list[int] = []
        dynamic_indices: list[int] = []
        for idx in range(len(self.feat_creators)):
            if self._is_dynamic_for_batch(idx, batch):
                dynamic_indices.append(idx)
            else:
                static_indices.append(idx)
        if not static_indices:
            return None

        mask = None if all_valid else batch["padding_mask"]
        n = batch["padding_mask"].shape[-1]
        device_type = batch["padding_mask"].device.type
        autocast_enabled = torch.is_autocast_enabled(device_type)
        target_dtype = (
            torch.get_autocast_dtype(device_type) if autocast_enabled else self.linear_out.weight.dtype
        )

        # Accumulate static features slice-by-slice without allocating one huge concatenated tensor.
        w_full = self.linear_out.weight
        static_proj: torch.Tensor | None = None
        for idx in static_indices:
            feat = self.feat_creators[idx](batch)
            if feat.dtype != target_dtype:
                feat = feat.to(target_dtype)
            feat = self._expand_spatial(feat, n)
            if mask is not None:
                feat = self.apply_padding_mask(feat, mask)
            s, e = self._feat_slices[idx]
            w_slice = w_full[:, s:e]
            if w_slice.dtype != feat.dtype:
                w_slice = w_slice.to(feat.dtype)
            part = F.linear(feat, w_slice)
            static_proj = part if static_proj is None else (static_proj + part)

        # Pre-slice dynamic weight matrix (or transposed embedding table for single one-hot pair dist).
        dyn_single_dist_idx: int | None = None
        dyn_weight: torch.Tensor | None = None
        if (
            len(dynamic_indices) == 1
            and isinstance(self.feat_creators[dynamic_indices[0]], XtBBCAPairwiseDistancesPairFeat)
        ):
            dyn_single_dist_idx = dynamic_indices[0]
            s, e = self._feat_slices[dyn_single_dist_idx]
            dyn_weight = w_full[:, s:e].t().contiguous()
            if dyn_weight.dtype != target_dtype:
                dyn_weight = dyn_weight.to(target_dtype)
        elif dynamic_indices:
            dyn_weight = torch.cat(
                [w_full[:, self._feat_slices[i][0] : self._feat_slices[i][1]] for i in dynamic_indices],
                dim=1,
            ).contiguous()
            if dyn_weight.dtype != target_dtype:
                dyn_weight = dyn_weight.to(target_dtype)

        return {
            "static_proj": static_proj,
            "dynamic_indices": tuple(dynamic_indices),
            "dyn_single_dist_idx": dyn_single_dist_idx,
            "dyn_weight": dyn_weight,
            "all_valid": all_valid,
            "dtype": target_dtype,
        }

    def forward_with_static(self, batch: dict, static_cache: dict[str, Any]) -> torch.Tensor:
        """Evaluate only the dynamic features and add them to ``static_cache['static_proj']``."""
        all_valid = bool(static_cache["all_valid"])
        mask = None if all_valid else batch["padding_mask"]
        n = batch["padding_mask"].shape[-1]
        static_proj: torch.Tensor = static_cache["static_proj"]
        target_dtype = static_proj.dtype

        dyn_single = static_cache["dyn_single_dist_idx"]
        dyn_weight: torch.Tensor | None = static_cache["dyn_weight"]
        if dyn_single is not None and dyn_weight is not None:
            creator = self.feat_creators[dyn_single]
            assert isinstance(creator, XtBBCAPairwiseDistancesPairFeat)
            bin_idx = creator.bin_indices(batch)
            dyn_proj = F.embedding(bin_idx, dyn_weight)
            if mask is not None:
                dyn_proj = self.apply_padding_mask(dyn_proj, mask)
            projected = static_proj + dyn_proj
        elif static_cache["dynamic_indices"] and dyn_weight is not None:
            dyn_raw = []
            for idx in static_cache["dynamic_indices"]:
                feat = self.feat_creators[idx](batch)
                if feat.dtype != target_dtype:
                    feat = feat.to(target_dtype)
                dyn_raw.append(feat)
            if all(t.ndim == 2 for t in dyn_raw):
                dyn_cat = dyn_raw[0] if len(dyn_raw) == 1 else torch.cat(dyn_raw, dim=-1)
                dyn_proj = self._expand_spatial(F.linear(dyn_cat, dyn_weight), n)
                if mask is not None:
                    dyn_proj = self.apply_padding_mask(dyn_proj, mask)
                projected = static_proj + dyn_proj
            else:
                dyn_tensors = [self._expand_spatial(t, n) for t in dyn_raw]
                dyn_cat = dyn_tensors[0] if len(dyn_tensors) == 1 else torch.cat(dyn_tensors, dim=-1)
                if mask is not None:
                    dyn_cat = self.apply_padding_mask(dyn_cat, mask)
                projected = static_proj + F.linear(dyn_cat, dyn_weight)
        else:
            projected = static_proj

        features_proc = self.ln_out(projected).to(projected.dtype)
        return self.apply_padding_mask(features_proc, mask)

    def forward(self, batch: dict, *, static_cache: dict[str, Any] | None = None) -> torch.Tensor:
        if self.ret_zero:
            return self.zero_creator(batch)
        if static_cache is not None:
            return self.forward_with_static(batch, static_cache)

        device_type = batch["padding_mask"].device.type
        autocast_enabled = torch.is_autocast_enabled(device_type)
        feature_tensors = []
        for fcreator in self.feat_creators:
            feature = fcreator(batch)
            if autocast_enabled:
                feature = feature.to(torch.get_autocast_dtype(device_type))
            feature_tensors.append(feature)

        if not (self.compact and all(feature.ndim == 2 for feature in feature_tensors)):
            n = batch["padding_mask"].shape[-1]
            feature_tensors = [self._expand_spatial(f, n) for f in feature_tensors]

        features = torch.cat(feature_tensors, dim=-1)
        features = self.apply_padding_mask(features, batch["padding_mask"])
        projected = self.linear_out(features)
        features_proc = self.ln_out(projected).to(projected.dtype)
        return self.apply_padding_mask(features_proc, batch["padding_mask"])
