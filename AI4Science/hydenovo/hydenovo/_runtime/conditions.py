"""Lightweight conditioning descriptors & enums matching RFD4-Proteina / AtomWorks schema keys.

Provides exact ``.full_name`` tensor keys (e.g. ``condition_sequence_1_residue``,
``condition_coordinate_1_atom``) without importing ``atomworks`` or ``biotite``.
"""
from __future__ import annotations

from dataclasses import dataclass
from enum import IntEnum

from .vocab import STANDARD_POLYMER_RESIDUES, UNIFIED_ATOM37_ENCODING

MAX_OVERLAPPING_CENTERS: int = 6


class SSEnum(IntEnum):
    NONE = 0
    HELIX = 1
    SHEET = 2
    LOOP = 3
    NON_PROTEIN = 4


class RasaEnum(IntEnum):
    UNSPECIFIED = 0
    BURIED = 1
    INTERMEDIATE = 2
    EXPOSED = 3


class HBondEnum(IntEnum):
    NONE = 0
    DONOR = 1
    ACCEPTOR = 2
    BOTH = 3


class PiCationEnum(IntEnum):
    NONE = 0
    AROMATIC = 1
    CATION = 2
    BOTH = 3


class SaltBridgeEnum(IntEnum):
    NONE = 0
    POSITIVE = 1
    NEGATIVE = 2


class MetalCoordEnum(IntEnum):
    NONE = 0
    METAL = 1
    COORDINATING = 2


class BasePairEnum(IntEnum):
    UNSPECIFIED = 0
    PAIR = 1
    LOOP = 2


@dataclass(frozen=True)
class ConditionSpec:
    name: str
    n_body: int
    level: str
    token_name: str = ""
    token_index: int = -1
    KNOWN_ABSOLUTE_COORDS: int = 0
    UNKNOWN_COORDS: int = -1

    @property
    def full_name(self) -> str:
        return f"condition_{self.name}_{self.n_body}_{self.level}"


C_SEQ = ConditionSpec("sequence", 1, "residue")
C_CRD = ConditionSpec("coordinate", 1, "atom")
C_IDX = ConditionSpec("index", 1, "residue")
C_HOT = ConditionSpec("hotspot", 1, "atom")
C_RAS = ConditionSpec("rasa-binned", 1, "atom")
C_SEC = ConditionSpec("secondary-structure", 1, "residue")
C_HB = ConditionSpec("hbond", 1, "atom")
C_PISTACK = ConditionSpec("pistack", 1, "atom")
C_PICATION = ConditionSpec("pication", 1, "atom")
C_SALT = ConditionSpec("saltbridge", 1, "atom")
C_HPHOB = ConditionSpec("hydrophobic", 1, "atom")
C_MCOORD = ConditionSpec("metal-coord", 1, "atom")
C_IDXGRP = ConditionSpec("index-group", 1, "token")
C_CATH = ConditionSpec("cath-label", 1, "residue")
C_INTCRD = ConditionSpec("InternalCoordinate", 1, "atom")
C_CRDGRP = ConditionSpec("CoordinateGroup", 1, "atom")
C_CENTROID = ConditionSpec("ChainCentroid", 1, "atom")
C_BP = ConditionSpec("basepair", 2, "residue")
C_NA_SS_STATE = ConditionSpec("na-ss-state", 1, "residue")

SEQUENCE_PROBABILITY_CONDITIONS: tuple[ConditionSpec, ...] = tuple(
    ConditionSpec(
        name=f"sequence-probability-{token_name}",
        n_body=1,
        level="residue",
        token_name=str(token_name),
        token_index=token_index,
    )
    for token_index, token_name in enumerate(UNIFIED_ATOM37_ENCODING.tokens)
    if token_name in STANDARD_POLYMER_RESIDUES
)
