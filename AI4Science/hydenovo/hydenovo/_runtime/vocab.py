"""Canonical 147-class Atom37 residue vocabulary (standalone, zero atomworks dependency).

Derived from RFD4-Proteina (BSD-3-Clause, University of Washington IPD).
"""
from __future__ import annotations

from dataclasses import dataclass
from importlib.resources import files
from typing import Mapping

import numpy as np
import torch
import yaml

TOKEN_TYPE_IDS: dict[str, int] = {
    "aa": 0,
    "rna": 1,
    "dna": 2,
    "atomized": 3,
    "unknown": 4,
    "glycan": 5,
    "ncaa": 6,
    "mask": 4,
}


class TokenType:
    """Token type constants matching RFD4-Proteina's ``token_type`` annotation."""

    PROTEIN = TOKEN_TYPE_IDS["aa"]
    RNA = TOKEN_TYPE_IDS["rna"]
    DNA = TOKEN_TYPE_IDS["dna"]
    ATOMIZED = TOKEN_TYPE_IDS["atomized"]
    UNKNOWN = TOKEN_TYPE_IDS["unknown"]
    GLYCAN = TOKEN_TYPE_IDS["glycan"]
    NCAA = TOKEN_TYPE_IDS["ncaa"]


NUM_TOKEN_TYPES: int = max(TOKEN_TYPE_IDS.values()) + 1

STANDARD_AA: tuple[str, ...] = (
    "ALA", "ARG", "ASN", "ASP", "CYS", "GLN", "GLU", "GLY", "HIS", "ILE",
    "LEU", "LYS", "MET", "PHE", "PRO", "SER", "THR", "TRP", "TYR", "VAL",
)
STANDARD_RNA: tuple[str, ...] = ("A", "C", "G", "U")
STANDARD_DNA: tuple[str, ...] = ("DA", "DC", "DG", "DT")
STANDARD_POLYMER_RESIDUES: tuple[str, ...] = (*STANDARD_AA, *STANDARD_RNA, *STANDARD_DNA)

AA3_TO_1: dict[str, str] = {
    "ALA": "A", "ARG": "R", "ASN": "N", "ASP": "D", "CYS": "C",
    "GLN": "Q", "GLU": "E", "GLY": "G", "HIS": "H", "ILE": "I",
    "LEU": "L", "LYS": "K", "MET": "M", "PHE": "F", "PRO": "P",
    "SER": "S", "THR": "T", "TRP": "W", "TYR": "Y", "VAL": "V",
    "UNK": "X",
}
AA1_TO_3: dict[str, str] = {v: k for k, v in AA3_TO_1.items() if k != "UNK"}


@dataclass(frozen=True)
class UnifiedAtom37Encoding:
    """Ordered 147-token unified residue vocabulary with 37-slot atom layouts."""

    tokens: tuple[str, ...]
    token_to_idx: Mapping[str, int]
    idx_to_token: Mapping[int, str]
    token_atoms: Mapping[str, np.ndarray]

    @property
    def n_tokens(self) -> int:
        return len(self.tokens)


def _load_vocabulary() -> tuple[UnifiedAtom37Encoding, dict[str, tuple[str, ...]]]:
    resource = files("hydenovo._runtime").joinpath("resources/aa_rna_dna_glycan_ncaa.yaml")
    spec = yaml.safe_load(resource.read_text(encoding="utf-8"))
    groups = spec["residues"]
    tokens: list[str] = []
    token_atoms: dict[str, np.ndarray] = {}
    for group, residues in groups.items():
        if group not in TOKEN_TYPE_IDS:
            raise ValueError(f"Unknown vocabulary token type: {group}")
        for name, layout in residues.items():
            atoms = [atom if atom != "-" else "" for atom in layout.split()]
            occupied = [atom for atom in atoms if atom]
            if not 1 <= len(atoms) <= 37 or len(set(occupied)) != len(occupied):
                raise ValueError(f"Invalid 37-slot atom layout for {name!r}")
            tokens.append(name)
            token_atoms[name] = np.array(atoms + [""] * (37 - len(atoms)))
    tok_tuple = tuple(tokens)
    enc = UnifiedAtom37Encoding(
        tokens=tok_tuple,
        token_to_idx={t: i for i, t in enumerate(tok_tuple)},
        idx_to_token={i: t for i, t in enumerate(tok_tuple)},
        token_atoms=token_atoms,
    )
    return enc, {group: tuple(residues) for group, residues in groups.items()}


UNIFIED_ATOM37_ENCODING, RESIDUES_BY_TOKEN_TYPE = _load_vocabulary()
NCAA_NAMES: tuple[str, ...] = RESIDUES_BY_TOKEN_TYPE["ncaa"]
GLYCAN_NAMES: tuple[str, ...] = RESIDUES_BY_TOKEN_TYPE["glycan"]


def _build_unified_atom37_mask() -> np.ndarray:
    n_tokens = UNIFIED_ATOM37_ENCODING.n_tokens
    mask = np.zeros((n_tokens, 37), dtype=np.float32)
    for token_idx, token_name in enumerate(UNIFIED_ATOM37_ENCODING.tokens):
        atom_names = UNIFIED_ATOM37_ENCODING.token_atoms.get(token_name)
        if atom_names is None:
            continue
        for pos_idx in range(min(37, len(atom_names))):
            if str(atom_names[pos_idx]).strip():
                mask[token_idx, pos_idx] = 1.0
    return mask


UNIFIED_RESTYPE_ATOM37_MASK: np.ndarray = _build_unified_atom37_mask()


def get_allowed_residue_type_mask(device: torch.device | None = None) -> torch.Tensor:
    """Return ``[NUM_TOKEN_TYPES, 147]`` boolean mask of legal residue classes per token type."""
    allowed = torch.zeros((NUM_TOKEN_TYPES, UNIFIED_ATOM37_ENCODING.n_tokens), dtype=torch.bool, device=device)
    for group, names in RESIDUES_BY_TOKEN_TYPE.items():
        if TOKEN_TYPE_IDS[group] != TokenType.UNKNOWN:
            allowed[TOKEN_TYPE_IDS[group], [UNIFIED_ATOM37_ENCODING.token_to_idx[name] for name in names]] = True
    allowed[TokenType.UNKNOWN] = allowed.any(dim=0)
    return allowed


def get_atom_mask(device: torch.device | None = None) -> torch.Tensor:
    """Return ``[147, 37]`` boolean mask of legal Atom37 slots per residue class."""
    return torch.from_numpy(UNIFIED_RESTYPE_ATOM37_MASK).to(dtype=torch.bool, device=device)
