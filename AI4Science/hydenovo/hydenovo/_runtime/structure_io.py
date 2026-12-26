"""Standalone pure-Python structure I/O and multimodal batch builders (zero atomworks/biotite).

Provides:
  - ``make_monomer_batch``: de novo protein monomer design of arbitrary length ``L`` and batch size ``B``.
  - ``make_ppi_batch``: protein-protein interface (PPI) binder design (all-atom or backbone-only,
    with optional target chain selection and residue hotspots).
  - ``make_motif_batch``: motif scaffolding from fixed structure segments and generated linkers.
  - ``make_ligand_binder_batch``: small-molecule ligand binder design with atomized heavy-atom
    element, charge, and covalent bond-graph conditioning.
  - ``make_nucleic_binder_batch``: DNA / RNA binder design with nucleotide Atom37 conditioning.
  - ``read_protein_structure``: parse a PDB or mmCIF protein file into an Atom37 batch for
    ``encode``, ``predict_function``, ``predict_sites_v15``, ``inverse_fold``, or ``partial_diffuse``.
  - ``decode_sequence``: convert predicted 147-class token IDs to 1-letter sequences.
  - ``write_mmcif`` / ``write_pdb``: write single- or multi-chain complexes (including HETATM
    ligands and nucleotides) compatible with Boltz-2, AlphaFold2/3, PyMOL, and ChimeraX.
"""
from __future__ import annotations

from collections import deque
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Sequence

import numpy as np
import torch

from .conditions import (
    C_CATH,
    C_CENTROID,
    C_CRD,
    C_CRDGRP,
    C_HB,
    C_HOT,
    C_HPHOB,
    C_IDX,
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
    SSEnum,
)
from .vocab import (
    AA3_TO_1,
    GLYCAN_NAMES,
    NCAA_NAMES,
    STANDARD_AA,
    STANDARD_DNA,
    STANDARD_RNA,
    UNIFIED_ATOM37_ENCODING,
    TokenType,
)

_SOLVENT_RESNAMES = frozenset({"HOH", "WAT", "DOD", "H2O", "SOL"})

_PROTEIN_BB_SLOTS = (0, 1, 2, 4)  # N, CA, C, O
_NUCLEIC_BB_SLOTS = (0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11)  # P, C1'..O5', OP1, OP2

_NUCLEIC_ALIASES: dict[str, str] = {
    "RA": "A", "RC": "C", "RG": "G", "RU": "U",
    "ADE": "A", "CYT": "C", "GUA": "G", "URA": "U",
    "THY": "DT", "T": "DT",
}

_ATOM_NAME_TO_ELEMENT: dict[str, str] = {
    "N": "N", "CA": "C", "C": "C", "CB": "C", "O": "O", "CG": "C", "CG1": "C", "CG2": "C",
    "OG": "O", "OG1": "O", "SG": "S", "CD": "C", "CD1": "C", "CD2": "C", "ND1": "N", "ND2": "N",
    "OD1": "O", "OD2": "O", "SD": "S", "CE": "C", "CE1": "C", "CE2": "C", "CE3": "C", "NE": "N",
    "NE1": "N", "NE2": "N", "OE1": "O", "OE2": "O", "CH2": "C", "NH1": "N", "NH2": "N", "OH": "O",
    "CZ": "C", "CZ2": "C", "CZ3": "C", "NZ": "N", "OXT": "O",
    "P": "P", "OP1": "O", "OP2": "O", "OP3": "O", "O5'": "O", "C5'": "C", "C4'": "C", "O4'": "O",
    "C3'": "C", "O3'": "O", "C2'": "C", "O2'": "O", "C1'": "C", "SE": "SE",
    "N1": "N", "C2": "C", "O2": "O", "N2": "N", "N3": "N", "C4": "C", "N4": "N", "O4": "O",
    "C5": "C", "C6": "C", "N6": "N", "O6": "O", "N7": "N", "C7": "C", "C8": "C", "N9": "N",
}

_ELEMENT_TO_ATOMIC_NUM: dict[str, int] = {
    "H": 1, "B": 5, "C": 6, "N": 7, "O": 8, "F": 9, "NA": 11, "MG": 12, "AL": 13, "SI": 14,
    "P": 15, "S": 16, "CL": 17, "K": 19, "CA": 20, "V": 23, "CR": 24, "MN": 25, "FE": 26,
    "CO": 27, "NI": 28, "CU": 29, "ZN": 30, "AS": 33, "SE": 34, "BR": 35, "MO": 42, "RU": 44,
    "PD": 46, "AG": 47, "CD": 48, "I": 53, "PT": 78, "AU": 79, "HG": 80,
}

# Single-bond covalent radii in Angstroms (Cordero et al. / Alvarez) for fallback bond perception.
_COVALENT_RADIUS_ANG: dict[str, float] = {
    "B": 0.84, "C": 0.76, "N": 0.71, "O": 0.66, "F": 0.57, "SI": 1.11, "P": 1.07,
    "S": 1.05, "CL": 1.02, "AS": 1.19, "SE": 1.20, "BR": 1.20, "I": 1.39,
    "MG": 1.41, "CA": 1.76, "MN": 1.39, "FE": 1.32, "CO": 1.26, "NI": 1.24,
    "CU": 1.32, "ZN": 1.22,
}

_CHAIN_ALPHABET = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789"


@dataclass
class _ParsedAtom:
    serial: int
    record: str  # "ATOM" or "HETATM"
    chain: str
    res_seq: int
    res_name: str
    atom_name: str
    x: float
    y: float
    z: float
    element: str
    charge: int = 0


def _infer_element(atom_name: str) -> str:
    clean = atom_name.strip().upper()
    if clean in _ATOM_NAME_TO_ELEMENT:
        return _ATOM_NAME_TO_ELEMENT[clean]
    letters = "".join(ch for ch in clean if ch.isalpha())
    if len(letters) >= 2 and letters[:2] in _ELEMENT_TO_ATOMIC_NUM and letters[0] not in ("C", "N", "O", "P", "S"):
        return letters[:2]
    if letters[:2] in ("CL", "BR", "SE", "FE", "ZN", "MG", "CA", "MN", "CU", "CO", "NI", "NA", "SI"):
        return letters[:2]
    if letters and letters[0] in _ELEMENT_TO_ATOMIC_NUM:
        return letters[0]
    return "C"


def _normalize_atom_name(atom_name: str) -> str:
    aname = atom_name.strip()
    if "*" in aname:
        aname = aname.replace("*", "'")
    if aname == "O1P":
        return "OP1"
    if aname == "O2P":
        return "OP2"
    return aname


def _normalize_res_name(res_name: str, atom_names: set[str] | None = None) -> str:
    r = res_name.strip().upper()
    if r == "MSE":
        return "MET"
    if r in _NUCLEIC_ALIASES:
        return _NUCLEIC_ALIASES[r]
    # PDB legacy DNA sometimes uses A/C/G without O2' alongside C2'
    if r in ("A", "C", "G") and atom_names is not None and "C2'" in atom_names and "O2'" not in atom_names:
        return f"D{r}"
    return r


def _classify_residue_token_type(res_name: str, record: str) -> int:
    if res_name in STANDARD_AA or res_name == "UNK":
        return TokenType.PROTEIN
    if res_name in STANDARD_RNA or res_name == "N":
        return TokenType.RNA
    if res_name in STANDARD_DNA or res_name == "DN":
        return TokenType.DNA
    if res_name in NCAA_NAMES and record == "ATOM":
        return TokenType.NCAA
    if res_name in GLYCAN_NAMES:
        return TokenType.GLYCAN
    return TokenType.ATOMIZED


def _parse_pdb_charge(raw: str) -> int:
    s = raw.strip()
    if not s:
        return 0
    if len(s) == 2 and s[0].isdigit() and s[1] in "+-":
        return int(s[0]) * (1 if s[1] == "+" else -1)
    if len(s) == 2 and s[1].isdigit() and s[0] in "+-":
        return int(s[1]) * (1 if s[0] == "+" else -1)
    try:
        return int(s)
    except ValueError:
        return 0


def _parse_pdb_records(text: str) -> tuple[list[_ParsedAtom], list[tuple[int, int]]]:
    atoms: list[_ParsedAtom] = []
    conect_pairs: list[tuple[int, int]] = []
    in_model = False
    for line in text.splitlines():
        if line.startswith("MODEL "):
            if in_model:
                break
            in_model = True
            continue
        if line.startswith("ENDMDL"):
            break
        if line.startswith(("ATOM  ", "HETATM")):
            alt = line[16:17].strip()
            if alt not in ("", "A", "1"):
                continue
            record = line[:6].strip()
            try:
                serial = int(line[6:11].strip())
            except ValueError:
                serial = len(atoms) + 1
            aname = _normalize_atom_name(line[12:16])
            res_name = line[17:20].strip().upper()
            chain = line[21:22].strip() or "A"
            res_seq = int(line[22:26].strip())
            x = float(line[30:38])
            y = float(line[38:46])
            z = float(line[46:54])
            raw_elem = line[76:78].strip().upper() if len(line) >= 78 else ""
            elem = raw_elem or _infer_element(aname)
            if elem in ("H", "D"):
                continue
            charge = _parse_pdb_charge(line[78:80]) if len(line) >= 80 else 0
            atoms.append(_ParsedAtom(serial, record, chain, res_seq, res_name, aname, x, y, z, elem, charge))
        elif line.startswith("CONECT"):
            fields = [line[6:11], line[11:16], line[16:21], line[21:26], line[26:31]]
            nums = []
            for f in fields:
                s = f.strip()
                if s.isdigit():
                    nums.append(int(s))
            if len(nums) >= 2:
                src = nums[0]
                for dst in nums[1:]:
                    if dst != src:
                        conect_pairs.append((src, dst))
    return atoms, conect_pairs


def _tokenize_cif_row(row: str) -> list[str]:
    """Tokenize a single mmCIF data row preserving single/double-quoted tokens."""
    out: list[str] = []
    n = len(row)
    i = 0
    while i < n:
        while i < n and row[i].isspace():
            i += 1
        if i >= n:
            break
        ch = row[i]
        if ch in ("'", '"'):
            quote = ch
            i += 1
            start = i
            while i < n and row[i] != quote:
                i += 1
            out.append(row[start:i])
            if i < n:
                i += 1
        else:
            start = i
            while i < n and not row[i].isspace():
                i += 1
            out.append(row[start:i])
    return out


def _parse_mmcif_records(text: str) -> tuple[list[_ParsedAtom], list[tuple[int, int]]]:
    lines = text.splitlines()
    atoms: list[_ParsedAtom] = []
    i = 0
    while i < len(lines):
        s = lines[i].strip()
        if s == "loop_":
            i += 1
            loop_cols: list[str] = []
            while i < len(lines) and lines[i].strip().startswith("_"):
                loop_cols.append(lines[i].strip().split()[0])
                i += 1
            if loop_cols and loop_cols[0].startswith("_atom_site."):
                col_idx = {c: idx for idx, c in enumerate(loop_cols)}
                while i < len(lines):
                    row = lines[i].strip()
                    if not row or row.startswith("#") or row.startswith("_") or row == "loop_" or row.startswith("data_"):
                        break
                    parts = _tokenize_cif_row(row)
                    if len(parts) < len(loop_cols):
                        i += 1
                        continue
                    group = parts[col_idx.get("_atom_site.group_PDB", 0)].upper()
                    if group not in ("ATOM", "HETATM"):
                        i += 1
                        continue
                    alt_i = col_idx.get("_atom_site.label_alt_id")
                    if alt_i is not None and parts[alt_i] not in (".", "?", "A", "1"):
                        i += 1
                        continue
                    model_i = col_idx.get("_atom_site.pdbx_PDB_model_num")
                    if model_i is not None and parts[model_i] not in ("1", ".", "?"):
                        i += 1
                        continue
                    serial_i = col_idx.get("_atom_site.id")
                    serial = int(parts[serial_i]) if (serial_i is not None and parts[serial_i].isdigit()) else len(atoms) + 1
                    chain_i = col_idx.get("_atom_site.auth_asym_id", col_idx.get("_atom_site.label_asym_id"))
                    chain = parts[chain_i] if chain_i is not None else "A"
                    seq_i = col_idx.get("_atom_site.auth_seq_id", col_idx.get("_atom_site.label_seq_id"))
                    raw_seq = parts[seq_i] if seq_i is not None else "1"
                    try:
                        res_seq = int(raw_seq)
                    except ValueError:
                        res_seq = 1
                    comp_i = col_idx.get("_atom_site.auth_comp_id", col_idx.get("_atom_site.label_comp_id"))
                    res_name = parts[comp_i].upper() if comp_i is not None else "UNK"
                    atom_i = col_idx.get("_atom_site.auth_atom_id", col_idx.get("_atom_site.label_atom_id"))
                    aname = _normalize_atom_name(parts[atom_i]) if atom_i is not None else "C"
                    x = float(parts[col_idx["_atom_site.Cartn_x"]])
                    y = float(parts[col_idx["_atom_site.Cartn_y"]])
                    z = float(parts[col_idx["_atom_site.Cartn_z"]])
                    elem_i = col_idx.get("_atom_site.type_symbol")
                    elem = (parts[elem_i].upper() if (elem_i is not None and parts[elem_i] not in (".", "?")) else _infer_element(aname))
                    if elem in ("H", "D"):
                        i += 1
                        continue
                    chg_i = col_idx.get("_atom_site.pdbx_formal_charge")
                    charge = 0
                    if chg_i is not None and parts[chg_i] not in (".", "?"):
                        charge = _parse_pdb_charge(parts[chg_i])
                    atoms.append(_ParsedAtom(serial, group, chain, res_seq, res_name, aname, x, y, z, elem, charge))
                    i += 1
                break
        i += 1
    return atoms, []


def _parse_structure_file(path: str | Path) -> tuple[list[_ParsedAtom], list[tuple[int, int]]]:
    p = Path(path)
    text = p.read_text(encoding="utf-8")
    if p.suffix.lower() in (".cif", ".mmcif"):
        return _parse_mmcif_records(text)
    return _parse_pdb_records(text)


def _group_residues(
    atoms: list[_ParsedAtom],
) -> list[dict[str, Any]]:
    """Group parsed heavy atoms into ordered residue / ligand records."""
    grouped: list[dict[str, Any]] = []
    index: dict[tuple[str, int, str, str], int] = {}
    for a in atoms:
        if a.res_name in _SOLVENT_RESNAMES:
            continue
        key = (a.chain, a.res_seq, a.res_name, a.record)
        if key not in index:
            index[key] = len(grouped)
            grouped.append(
                {
                    "chain": a.chain,
                    "res_seq": a.res_seq,
                    "raw_res_name": a.res_name,
                    "record": a.record,
                    "atoms": [],
                }
            )
        grouped[index[key]]["atoms"].append(a)

    for rec in grouped:
        anames = {a.atom_name for a in rec["atoms"]}
        norm_name = _normalize_res_name(rec["raw_res_name"], atom_names=anames)
        if rec["raw_res_name"] == "MSE":
            for a in rec["atoms"]:
                if a.atom_name == "SE":
                    a.atom_name = "SD"
                    a.element = "S"
        rec["res_name"] = norm_name
        rec["token_type"] = _classify_residue_token_type(norm_name, rec["record"])
    return grouped


def _allocate_empty_batch(
    n: int,
    b: int,
    *,
    device: str | torch.device = "cpu",
    example_prefix: str = "sample",
) -> dict[str, Any]:
    if n < 1 or b < 1:
        raise ValueError(f"n and batch_size must be positive, got n={n}, batch_size={b}")
    dev = torch.device(device)
    mask_idx = UNIFIED_ATOM37_ENCODING.token_to_idx["<M>"]
    batch: dict[str, Any] = {
        "padding_mask": torch.ones((b, n), dtype=torch.bool, device=dev),
        "residue_type": torch.full((b, n), mask_idx, dtype=torch.int64, device=dev),
        C_SEQ.full_name: torch.full((b, n), mask_idx, dtype=torch.int64, device=dev),
        "token_type": torch.full((b, n), TokenType.PROTEIN, dtype=torch.int32, device=dev),
        "tok_idx": torch.arange(n, dtype=torch.int16, device=dev).unsqueeze(0).expand(b, -1).contiguous(),
        "chain_iid": torch.zeros((b, n), dtype=torch.int16, device=dev),
        "molecule_iid": torch.zeros((b, n), dtype=torch.int16, device=dev),
        "molecule_entity_id": torch.ones((b, n), dtype=torch.int16, device=dev),
        "supports_local_latent": torch.ones((b, n), dtype=torch.bool, device=dev),
        "is_in_context_conditioning": torch.zeros((b, n), dtype=torch.bool, device=dev),
        "is_resolved_mask": torch.zeros((b, n), dtype=torch.bool, device=dev),
        "insertion_source_idx": torch.full((b, n), -1, dtype=torch.int32, device=dev),
        "loss_weight": torch.ones((b, n), dtype=torch.float32, device=dev),
        "coord_cond_mask": torch.zeros((b, n), dtype=torch.bool, device=dev),
        "centroid_of_atoms_without_coordinate_conditioning": torch.zeros((b, 3), dtype=torch.float32, device=dev),
        C_SEC.full_name: torch.full((b, n), int(SSEnum.NONE), dtype=torch.int16, device=dev),
        C_IDXGRP.full_name: torch.zeros((b, n), dtype=torch.int16, device=dev),
        "na_ss_state": torch.zeros((b, n), dtype=torch.int16, device=dev),
        "na_ss_state_mask": torch.zeros((b, n), dtype=torch.bool, device=dev),
        C_CATH.full_name: torch.full((b, n, 3), -1, dtype=torch.int32, device=dev),
        C_CENTROID.full_name: torch.full((b, n, 3), float("nan"), dtype=torch.float32, device=dev),
        "chirality": torch.zeros((b, n, MAX_OVERLAPPING_CENTERS * 3), dtype=torch.float32, device=dev),
        "chiral_frame_atoms": torch.full((b, n, MAX_OVERLAPPING_CENTERS, 8), -1, dtype=torch.int64, device=dev),
        "chiral_slot_owner": torch.full((b, n, MAX_OVERLAPPING_CENTERS), -1, dtype=torch.int64, device=dev),
        "tetrahedral_vertices": torch.full((b, n, 4), -1, dtype=torch.int64, device=dev),
        "coords": torch.zeros((b, n, 37, 3), dtype=torch.float32, device=dev),
        "element": torch.full((b, n, 37), -1, dtype=torch.int16, device=dev),
        "ground_truth_element": torch.zeros((b, n, 37), dtype=torch.int16, device=dev),
        "charge": torch.zeros((b, n, 37), dtype=torch.int16, device=dev),
        "incident_bond_type_counts": torch.zeros((b, n, 37, 10), dtype=torch.int16, device=dev),
        "atom37_mask": torch.zeros((b, n, 37), dtype=torch.bool, device=dev),
        C_CRD.full_name: torch.full((b, n, 37, 3), float("nan"), dtype=torch.float32, device=dev),
        C_INTCRD.full_name: torch.full((b, n, 37, 3), float("nan"), dtype=torch.float32, device=dev),
        C_IDX.full_name: torch.ones((b, n, 37), dtype=torch.bool, device=dev),
        C_CRDGRP.full_name: torch.full((b, n, 37), C_CRDGRP.UNKNOWN_COORDS, dtype=torch.int16, device=dev),
        C_HOT.full_name: torch.zeros((b, n, 37), dtype=torch.bool, device=dev),
        C_RAS.full_name: torch.full((b, n, 37), int(RasaEnum.UNSPECIFIED), dtype=torch.int16, device=dev),
        C_HB.full_name: torch.full((b, n, 37), int(HBondEnum.NONE), dtype=torch.int16, device=dev),
        C_PISTACK.full_name: torch.zeros((b, n, 37), dtype=torch.bool, device=dev),
        C_PICATION.full_name: torch.full((b, n, 37), int(PiCationEnum.NONE), dtype=torch.int16, device=dev),
        C_SALT.full_name: torch.full((b, n, 37), int(SaltBridgeEnum.NONE), dtype=torch.int16, device=dev),
        C_HPHOB.full_name: torch.zeros((b, n, 37), dtype=torch.bool, device=dev),
        C_MCOORD.full_name: torch.full((b, n, 37), int(MetalCoordEnum.NONE), dtype=torch.int16, device=dev),
        "bond_mask": torch.zeros((b, n, n), dtype=torch.bool, device=dev),
        "bond_order": torch.zeros((b, n, n), dtype=torch.int16, device=dev),
        "is_aromatic": torch.zeros((b, n, n), dtype=torch.bool, device=dev),
        "na_ss_pair": torch.zeros((b, n, n), dtype=torch.int16, device=dev),
        "na_ss_pair_mask": torch.zeros((b, n, n), dtype=torch.bool, device=dev),
        "token_bond_path_length": torch.zeros((b, n, n), dtype=torch.int16, device=dev),
        "canonical_polymer_ordering": torch.zeros((b, n, n), dtype=torch.int8, device=dev),
        "example_id_batch": [f"{example_prefix}_{i}" for i in range(b)],
    }
    for cond in SEQUENCE_PROBABILITY_CONDITIONS:
        batch[cond.full_name] = torch.full((b, n), float("nan"), dtype=torch.float32, device=dev)
    return batch


def _apply_sequence_conditioning(batch: dict[str, Any]) -> None:
    """Populate the 28 ``SEQUENCE_PROBABILITY_CONDITIONS`` tensors consistently from ``C_SEQ``.

    Matches RFD4-Proteina's ``CanonicalizeSequenceProbabilityConditions``:
      - Unconditioned tokens (``C_SEQ == <M>``) keep ``NaN`` across all 28 channels.
      - Sequence-conditioned canonical AA/RNA/DNA tokens get an exact one-hot ``1.0 / 0.0``.
      - Sequence-conditioned non-canonical / atomized tokens (e.g. ``<A>``) get ``0.0`` across all 28.
    """
    mask_idx = UNIFIED_ATOM37_ENCODING.token_to_idx["<M>"]
    c_seq = batch[C_SEQ.full_name]
    cond_mask = c_seq != mask_idx
    if not bool(cond_mask.any().item()):
        return
    nan_val = torch.tensor(float("nan"), dtype=torch.float32, device=c_seq.device)
    for cond in SEQUENCE_PROBABILITY_CONDITIONS:
        expected = (c_seq == cond.token_index).to(dtype=torch.float32)
        batch[cond.full_name] = torch.where(cond_mask, expected, nan_val)


def _center_on_conditioned_atoms(batch: dict[str, Any]) -> torch.Tensor:
    """Center ``coords`` and ``C_CRD`` on the centroid of coordinate-conditioned atoms.

    Mirrors ``CenterOnCoordinateConditionedAtoms`` and sets ``coord_cond_mask`` to the
    per-token mask of tokens with at least one finite conditioned coordinate. Returns the
    subtracted ``[B, 3]`` Angstrom centroid (also saved on ``batch["_target_center_angstrom"]``).
    """
    crd = batch[C_CRD.full_name]
    coords = batch["coords"]
    amask = batch["atom37_mask"]
    b = crd.shape[0]
    finite = torch.isfinite(crd).all(dim=-1)  # [B, N, 37]
    centers = torch.zeros((b, 3), dtype=torch.float32, device=crd.device)
    for bi in range(b):
        if bool(finite[bi].any().item()):
            c = crd[bi][finite[bi]].mean(dim=0)
        elif bool(amask[bi].any().item()):
            c = coords[bi][amask[bi]].mean(dim=0)
        else:
            c = torch.zeros(3, dtype=torch.float32, device=crd.device)
        centers[bi] = c
        if bool(amask[bi].any().item()):
            coords[bi] = torch.where(amask[bi][..., None], coords[bi] - c, coords[bi])
        if bool(finite[bi].any().item()):
            crd[bi] = torch.where(finite[bi][..., None], crd[bi] - c, crd[bi])
        c_cent = batch[C_CENTROID.full_name][bi]
        fin_cent = torch.isfinite(c_cent).all(dim=-1)
        if bool(fin_cent.any().item()):
            batch[C_CENTROID.full_name][bi] = torch.where(fin_cent[..., None], c_cent - c, c_cent)

    batch["coord_cond_mask"] = finite.any(dim=-1)
    batch["_target_center_angstrom"] = centers.detach().cpu()
    return centers


def _set_polymer_chain_topology(
    dist_mat: torch.Tensor,
    ordering: torch.Tensor,
    indices: Sequence[int],
    *,
    cutoff: int = 63,
) -> None:
    """Populate linear polymer bond-path lengths and canonical ordering for one chain."""
    m = len(indices)
    if m == 0:
        return
    idx_t = torch.tensor(indices, dtype=torch.long)
    pos = torch.arange(m, dtype=torch.long)
    d = (pos[:, None] - pos[None, :]).abs().clamp(max=cutoff + 1).to(torch.int16)
    dist_mat[idx_t[:, None], idx_t[None, :]] = d
    if m > 1:
        ordering[idx_t[1:], idx_t[:-1]] = 1
        ordering[idx_t[:-1], idx_t[1:]] = -1


def _populate_polymer_residue(
    batch: dict[str, Any],
    tok_i: int,
    rec: dict[str, Any],
    *,
    condition_coords: bool = True,
    backbone_only: bool = False,
    condition_sequence: bool = True,
) -> None:
    res_name = rec["res_name"]
    tok_type = rec["token_type"]
    r_id = UNIFIED_ATOM37_ENCODING.token_to_idx.get(
        res_name,
        UNIFIED_ATOM37_ENCODING.token_to_idx.get(
            "DN" if tok_type == TokenType.DNA else ("N" if tok_type == TokenType.RNA else "UNK"),
            0,
        ),
    )
    batch["residue_type"][:, tok_i] = r_id
    batch["token_type"][:, tok_i] = tok_type
    batch["supports_local_latent"][:, tok_i] = True
    if condition_sequence:
        batch[C_SEQ.full_name][:, tok_i] = r_id

    canon_name = UNIFIED_ATOM37_ENCODING.idx_to_token[r_id]
    layout = UNIFIED_ATOM37_ENCODING.token_atoms.get(canon_name)
    if layout is None:
        return
    slot_by_name = {str(nm): idx for idx, nm in enumerate(layout) if str(nm)}
    bb_slots = _NUCLEIC_BB_SLOTS if tok_type in (TokenType.DNA, TokenType.RNA) else _PROTEIN_BB_SLOTS
    for a in rec["atoms"]:
        slot = slot_by_name.get(a.atom_name)
        if slot is None:
            continue
        batch["coords"][:, tok_i, slot, 0] = a.x
        batch["coords"][:, tok_i, slot, 1] = a.y
        batch["coords"][:, tok_i, slot, 2] = a.z
        batch["atom37_mask"][:, tok_i, slot] = True
        batch["ground_truth_element"][:, tok_i, slot] = _ELEMENT_TO_ATOMIC_NUM.get(a.element.upper(), 6)
        batch["charge"][:, tok_i, slot] = a.charge
        if condition_coords and ((not backbone_only) or (slot in bb_slots)):
            batch[C_CRD.full_name][:, tok_i, slot, 0] = a.x
            batch[C_CRD.full_name][:, tok_i, slot, 1] = a.y
            batch[C_CRD.full_name][:, tok_i, slot, 2] = a.z
            batch[C_CRDGRP.full_name][:, tok_i, slot] = C_CRDGRP.KNOWN_ABSOLUTE_COORDS


def _pick_free_chain_id(used: set[str]) -> str:
    for ch in _CHAIN_ALPHABET:
        if ch not in used:
            return ch
    return "Z"


def _parse_hotspot_spec(
    hotspots: Sequence[str | int | tuple[str, int]] | None,
    default_chain: str | None = None,
) -> set[tuple[str, int]]:
    out: set[tuple[str, int]] = set()
    if not hotspots:
        return out
    for item in hotspots:
        if isinstance(item, tuple):
            out.add((str(item[0]), int(item[1])))
        elif isinstance(item, int):
            if default_chain is None:
                raise ValueError(f"Integer hotspot {item} is ambiguous when multiple target chains exist; use 'A{item}'.")
            out.add((default_chain, int(item)))
        else:
            s = str(item).strip()
            if not s:
                continue
            if ":" in s:
                ch, num = s.split(":", 1)
                out.add((ch.strip(), int(num.strip())))
            elif s[0].isalpha():
                idx = 0
                while idx < len(s) and s[idx].isalpha():
                    idx += 1
                out.add((s[:idx], int(s[idx:])))
            else:
                if default_chain is None:
                    raise ValueError(f"Hotspot {s!r} missing chain prefix; use e.g. 'A{s}'.")
                out.add((default_chain, int(s)))
    return out


def _infer_ligand_bonds(
    lig_atoms: list[_ParsedAtom],
    conect_pairs: list[tuple[int, int]],
) -> list[tuple[int, int, int, bool]]:
    """Return ligand covalent bonds as ``(i, j, bond_order, is_aromatic)`` over local indices."""
    n = len(lig_atoms)
    if n <= 1:
        return []
    serial_to_local = {a.serial: idx for idx, a in enumerate(lig_atoms)}
    edges: dict[tuple[int, int], int] = {}
    for s1, s2 in conect_pairs:
        i = serial_to_local.get(s1)
        j = serial_to_local.get(s2)
        if i is not None and j is not None and i != j:
            key = (min(i, j), max(i, j))
            # PDB CONECT encodes double/triple bonds by repeating the pair.
            edges[key] = min(edges.get(key, 0) + 1, 3)

    if not edges:
        coords = np.array([[a.x, a.y, a.z] for a in lig_atoms], dtype=np.float32)
        radii = np.array([_COVALENT_RADIUS_ANG.get(a.element.upper(), 0.77) for a in lig_atoms], dtype=np.float32)
        diff = coords[:, None, :] - coords[None, :, :]
        dists = np.linalg.norm(diff, axis=-1)
        for i in range(n):
            for j in range(i + 1, n):
                d = float(dists[i, j])
                cutoff = float(radii[i] + radii[j]) + 0.42
                if 0.4 <= d <= cutoff:
                    ei, ej = lig_atoms[i].element.upper(), lig_atoms[j].element.upper()
                    order = 1
                    if ei in ("C", "N", "O") and ej in ("C", "N", "O"):
                        if d < 1.24:
                            order = 3
                        elif d < 1.36:
                            order = 2
                    edges[(i, j)] = order

    return [(i, j, order, False) for (i, j), order in sorted(edges.items())]


def _bfs_shortest_paths(n: int, edges: Sequence[tuple[int, int]], cutoff: int = 63) -> np.ndarray:
    adj: list[list[int]] = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    dist = np.zeros((n, n), dtype=np.int16)
    for src in range(n):
        visited = [-1] * n
        visited[src] = 0
        q: deque[int] = deque([src])
        while q:
            u = q.popleft()
            du = visited[u]
            for v in adj[u]:
                if visited[v] == -1:
                    dv = du + 1
                    visited[v] = dv
                    dist[src, v] = min(dv, cutoff + 1)
                    if dv <= cutoff:
                        q.append(v)
    return dist


def _move_batch_tensors(batch: dict[str, Any], device: str | torch.device) -> dict[str, Any]:
    dev = torch.device(device)
    return {
        k: (v.to(dev) if (torch.is_tensor(v) and not k.startswith("_")) else v)
        for k, v in batch.items()
    }


def make_monomer_batch(
    length: int,
    batch_size: int = 1,
    *,
    device: str | torch.device = "cpu",
    example_prefix: str = "monomer",
    fixed_sequence: str | None = None,
) -> dict[str, Any]:
    """Build a complete HyDeNovo-1.0 tensor batch for de novo protein monomer design.

    Args:
        length: Number of protein residues ``L``.
        batch_size: Number of designs to generate in parallel ``B``.
        device: Target PyTorch device.
        example_prefix: Prefix for per-sample ``example_id_batch`` entries.
        fixed_sequence: Optional 1-letter amino acid sequence of length ``L`` (use ``'X'``
            or ``'-'`` for unconditioned positions). When ``None``, all residues are designed.
    """
    n = int(length)
    b = int(batch_size)
    batch = _allocate_empty_batch(n, b, device="cpu", example_prefix=example_prefix)
    mask_idx = UNIFIED_ATOM37_ENCODING.token_to_idx["<M>"]

    dist_mat = torch.zeros((n, n), dtype=torch.int16)
    ordering = torch.zeros((n, n), dtype=torch.int8)
    _set_polymer_chain_topology(dist_mat, ordering, list(range(n)))
    batch["token_bond_path_length"] = dist_mat.unsqueeze(0).expand(b, -1, -1).contiguous()
    batch["canonical_polymer_ordering"] = ordering.unsqueeze(0).expand(b, -1, -1).contiguous()

    if fixed_sequence is not None:
        if len(fixed_sequence) != n:
            raise ValueError(f"fixed_sequence length {len(fixed_sequence)} != length {n}")
        aa1_to_idx = {AA3_TO_1[aa3]: UNIFIED_ATOM37_ENCODING.token_to_idx[aa3] for aa3 in STANDARD_AA}
        seq_ids = [aa1_to_idx[ch] if ch in aa1_to_idx else mask_idx for ch in fixed_sequence.upper()]
        batch[C_SEQ.full_name][:] = torch.tensor(seq_ids, dtype=torch.int64)[None, :]
        _apply_sequence_conditioning(batch)

    return _move_batch_tensors(batch, device)


def make_ppi_batch(
    target_path: str | Path,
    binder_length: int,
    *,
    batch_size: int = 1,
    target_chains: Sequence[str] | str | None = None,
    hotspots: Sequence[str | int | tuple[str, int]] | None = None,
    backbone_only: bool = False,
    fix_target_sequence: bool = True,
    device: str | torch.device = "cpu",
    example_prefix: str = "ppi_binder",
) -> dict[str, Any]:
    """Build a standalone HyDeNovo-1.0 batch for protein-protein interface (PPI) binder design.

    Places ``binder_length`` unconditioned protein residues alongside the target protein chain(s)
    from ``target_path``, centered on the target coordinates. Supports both all-atom and
    backbone-only target conditioning as well as optional hotspot residues (e.g. ``["A45", "A52"]``).
    """
    atoms, _ = _parse_structure_file(target_path)
    grouped = _group_residues(atoms)
    keep_chains = (
        {target_chains} if isinstance(target_chains, str) else (set(target_chains) if target_chains is not None else None)
    )
    target_res = [
        r for r in grouped
        if r["token_type"] in (TokenType.PROTEIN, TokenType.NCAA)
        and (keep_chains is None or r["chain"] in keep_chains)
    ]
    if not target_res:
        raise ValueError(f"No protein residues found in {target_path} (chains={target_chains!r})")

    target_chain_order: list[str] = []
    for r in target_res:
        if r["chain"] not in target_chain_order:
            target_chain_order.append(r["chain"])
    binder_chain = _pick_free_chain_id(set(target_chain_order))
    default_hot_chain = target_chain_order[0] if len(target_chain_order) == 1 else None
    hot_set = _parse_hotspot_spec(hotspots, default_chain=default_hot_chain)

    nb = int(binder_length)
    nt = len(target_res)
    n = nb + nt
    b = int(batch_size)
    batch = _allocate_empty_batch(n, b, device="cpu", example_prefix=example_prefix)

    dist_mat = torch.zeros((n, n), dtype=torch.int16)
    ordering = torch.zeros((n, n), dtype=torch.int8)

    # Binder tokens: [0, nb)
    batch["chain_iid"][:, :nb] = 0
    batch["molecule_iid"][:, :nb] = 0
    batch["molecule_entity_id"][:, :nb] = 1000
    _set_polymer_chain_topology(dist_mat, ordering, list(range(nb)))

    # Target tokens: [nb, nb + nt)
    chain_to_iid = {ch: idx + 1 for idx, ch in enumerate(target_chain_order)}
    chain_token_indices: dict[str, list[int]] = {ch: [] for ch in target_chain_order}
    cond_seq_target = True if (not backbone_only) else bool(fix_target_sequence)
    matched_hotspots = 0

    token_meta: list[dict[str, Any]] = [
        {"chain": binder_chain, "res_seq": i + 1, "is_designed": True, "is_hetatm": False}
        for i in range(nb)
    ]
    for offset, rec in enumerate(target_res):
        ti = nb + offset
        ci = chain_to_iid[rec["chain"]]
        batch["chain_iid"][:, ti] = ci
        batch["molecule_iid"][:, ti] = ci
        batch["molecule_entity_id"][:, ti] = ci
        chain_token_indices[rec["chain"]].append(ti)
        _populate_polymer_residue(
            batch,
            ti,
            rec,
            condition_coords=True,
            backbone_only=backbone_only,
            condition_sequence=cond_seq_target,
        )
        if (rec["chain"], rec["res_seq"]) in hot_set:
            batch[C_HOT.full_name][:, ti, :] = batch["atom37_mask"][:, ti, :]
            matched_hotspots += 1
        token_meta.append(
            {
                "chain": rec["chain"],
                "res_seq": rec["res_seq"],
                "res_name": rec["res_name"],
                "is_designed": False,
                "is_hetatm": False,
            }
        )

    if hot_set and matched_hotspots == 0:
        raise ValueError(f"None of the requested hotspots {sorted(hot_set)} matched target residues in {target_path}")

    for ch in target_chain_order:
        _set_polymer_chain_topology(dist_mat, ordering, chain_token_indices[ch])

    batch["token_bond_path_length"] = dist_mat.unsqueeze(0).expand(b, -1, -1).contiguous()
    batch["canonical_polymer_ordering"] = ordering.unsqueeze(0).expand(b, -1, -1).contiguous()

    _apply_sequence_conditioning(batch)
    centers = _center_on_conditioned_atoms(batch)
    batch["_export_meta"] = {
        "task": "ppi",
        "binder_chain": binder_chain,
        "designed_mask": [True] * nb + [False] * nt,
        "tokens": token_meta,
        "target_center_angstrom": centers[0].detach().cpu().numpy().tolist(),
    }
    return _move_batch_tensors(batch, device)


def _parse_motif_segments(segments: str | Sequence[Any]) -> list[tuple[str, Any]]:
    """Normalize motif scaffolding segments from a contig string or structured list."""
    raw_items: list[Any]
    if isinstance(segments, str):
        raw_items = [tok.strip() for tok in segments.replace(",", "/").split("/") if tok.strip()]
    else:
        raw_items = list(segments)

    parsed: list[tuple[str, Any]] = []
    for item in raw_items:
        if isinstance(item, int):
            parsed.append(("generate", int(item)))
        elif isinstance(item, str):
            s = item.strip()
            if s.isdigit():
                parsed.append(("generate", int(s)))
            else:
                i = 0
                while i < len(s) and s[i].isalpha():
                    i += 1
                chain = s[:i]
                span = s[i:]
                if "-" in span:
                    a, b = span.split("-", 1)
                    parsed.append(("motif", (chain, int(a), int(b))))
                else:
                    r = int(span)
                    parsed.append(("motif", (chain, r, r)))
        elif isinstance(item, (tuple, list)):
            kind = str(item[0]).lower()
            if kind in ("generate", "gen", "scaffold"):
                parsed.append(("generate", int(item[1])))
            elif kind == "motif":
                if len(item) == 4:
                    parsed.append(("motif", (str(item[1]), int(item[2]), int(item[3]))))
                elif len(item) == 3:
                    parsed.append(("motif", (str(item[1]), int(item[2]), int(item[2]))))
                else:
                    raise ValueError(f"Invalid motif segment: {item!r}")
            else:
                raise ValueError(f"Unknown segment kind {item[0]!r}; expected 'generate' or 'motif'")
        else:
            raise ValueError(f"Unsupported segment spec: {item!r}")
    return parsed


def make_motif_batch(
    motif_path: str | Path,
    segments: str | Sequence[Any],
    *,
    batch_size: int = 1,
    fix_motif_sequence: bool = True,
    backbone_only: bool = False,
    device: str | torch.device = "cpu",
    example_prefix: str = "motif_scaffold",
) -> dict[str, Any]:
    """Build a standalone HyDeNovo-1.0 batch for motif scaffolding.

    Args:
        motif_path: Path to PDB or mmCIF containing the fixed structural motif.
        segments: Either a contig string such as ``"30/A15-29/30"`` or a list such as
            ``[("generate", 30), ("motif", "A", 15, 29), ("generate", 30)]``.
        batch_size: Number of designs to generate in parallel ``B``.
        fix_motif_sequence: Keep native amino acid identities on motif residues (always ``True``
            when ``backbone_only=False`` since sidechain coordinates fix residue identity).
        backbone_only: Condition only N/CA/C/O atoms of the motif instead of all heavy atoms.
    """
    atoms, _ = _parse_structure_file(motif_path)
    grouped = _group_residues(atoms)
    res_lookup = {
        (r["chain"], r["res_seq"]): r
        for r in grouped
        if r["token_type"] in (TokenType.PROTEIN, TokenType.NCAA)
    }

    parsed_segs = _parse_motif_segments(segments)
    token_specs: list[dict[str, Any] | None] = []
    for kind, val in parsed_segs:
        if kind == "generate":
            if int(val) < 0:
                raise ValueError(f"Generated segment length must be >= 0, got {val}")
            token_specs.extend([None] * int(val))
        else:
            ch, start, end = val
            found = [
                res_lookup[(ch, rseq)]
                for rseq in range(start, end + 1)
                if (ch, rseq) in res_lookup
            ]
            if not found:
                raise ValueError(f"No motif residues found for {ch}{start}-{end} in {motif_path}")
            token_specs.extend(found)

    n = len(token_specs)
    b = int(batch_size)
    batch = _allocate_empty_batch(n, b, device="cpu", example_prefix=example_prefix)

    dist_mat = torch.zeros((n, n), dtype=torch.int16)
    ordering = torch.zeros((n, n), dtype=torch.int8)
    _set_polymer_chain_topology(dist_mat, ordering, list(range(n)))
    batch["token_bond_path_length"] = dist_mat.unsqueeze(0).expand(b, -1, -1).contiguous()
    batch["canonical_polymer_ordering"] = ordering.unsqueeze(0).expand(b, -1, -1).contiguous()

    cond_seq_motif = True if (not backbone_only) else bool(fix_motif_sequence)
    designed_mask: list[bool] = []
    token_meta: list[dict[str, Any]] = []
    for ti, rec in enumerate(token_specs):
        if rec is None:
            designed_mask.append(True)
            token_meta.append({"chain": "A", "res_seq": ti + 1, "is_designed": True, "is_hetatm": False})
        else:
            _populate_polymer_residue(
                batch,
                ti,
                rec,
                condition_coords=True,
                backbone_only=backbone_only,
                condition_sequence=cond_seq_motif,
            )
            designed_mask.append(False)
            token_meta.append(
                {
                    "chain": "A",
                    "res_seq": ti + 1,
                    "res_name": rec["res_name"],
                    "is_designed": False,
                    "is_hetatm": False,
                }
            )

    _apply_sequence_conditioning(batch)
    centers = _center_on_conditioned_atoms(batch)
    batch["_export_meta"] = {
        "task": "motif",
        "binder_chain": "A",
        "designed_mask": designed_mask,
        "tokens": token_meta,
        "target_center_angstrom": centers[0].detach().cpu().numpy().tolist(),
    }
    return _move_batch_tensors(batch, device)


def make_ligand_binder_batch(
    target_path: str | Path,
    binder_length: int,
    *,
    ligand_resname: str | None = None,
    ligand_chain: str | None = None,
    keep_protein_chains: Sequence[str] | str | None = None,
    hotspots: Sequence[str | int | tuple[str, int]] | None = None,
    batch_size: int = 1,
    device: str | torch.device = "cpu",
    example_prefix: str = "ligand_binder",
) -> dict[str, Any]:
    """Build a standalone HyDeNovo-1.0 batch for small-molecule ligand binder design.

    Atomizes each heavy atom of the selected HETATM ligand into a ``TokenType.ATOMIZED`` token
    (``supports_local_latent = False``, slot-1 coordinates, atomic number, formal charge, and
    covalent bond graph) alongside ``binder_length`` designed protein residues.
    """
    atoms, conect_pairs = _parse_structure_file(target_path)
    grouped = _group_residues(atoms)

    lig_candidates = [
        r for r in grouped
        if r["token_type"] == TokenType.ATOMIZED
        and (ligand_resname is None or r["raw_res_name"] == ligand_resname.strip().upper())
        and (ligand_chain is None or r["chain"] == ligand_chain)
    ]
    if not lig_candidates:
        raise ValueError(
            f"No small-molecule HETATM ligand found in {target_path} "
            f"(ligand_resname={ligand_resname!r}, ligand_chain={ligand_chain!r})"
        )
    # Default to the largest matching ligand (by heavy-atom count).
    ligand_rec = max(lig_candidates, key=lambda r: len(r["atoms"]))
    lig_atoms: list[_ParsedAtom] = ligand_rec["atoms"]

    keep_prot = (
        {keep_protein_chains}
        if isinstance(keep_protein_chains, str)
        else (set(keep_protein_chains) if keep_protein_chains is not None else set())
    )
    ctx_protein = [
        r for r in grouped
        if r["token_type"] in (TokenType.PROTEIN, TokenType.NCAA) and r["chain"] in keep_prot
    ]

    used_chains = {ligand_rec["chain"]} | {r["chain"] for r in ctx_protein}
    binder_chain = _pick_free_chain_id(used_chains)

    nb = int(binder_length)
    np_ctx = len(ctx_protein)
    nl = len(lig_atoms)
    n = nb + np_ctx + nl
    b = int(batch_size)
    batch = _allocate_empty_batch(n, b, device="cpu", example_prefix=example_prefix)

    dist_mat = torch.zeros((n, n), dtype=torch.int16)
    ordering = torch.zeros((n, n), dtype=torch.int8)

    # 1) Designed protein binder: [0, nb)
    batch["chain_iid"][:, :nb] = 0
    batch["molecule_iid"][:, :nb] = 0
    batch["molecule_entity_id"][:, :nb] = 1000
    _set_polymer_chain_topology(dist_mat, ordering, list(range(nb)))

    token_meta: list[dict[str, Any]] = [
        {"chain": binder_chain, "res_seq": i + 1, "is_designed": True, "is_hetatm": False}
        for i in range(nb)
    ]

    # 2) Optional receptor protein context: [nb, nb + np_ctx)
    next_cid = 1
    ctx_chain_to_iid: dict[str, int] = {}
    ctx_chain_toks: dict[str, list[int]] = {}
    hot_set = _parse_hotspot_spec(hotspots, default_chain=next(iter(keep_prot), None) if len(keep_prot) == 1 else None)
    for offset, rec in enumerate(ctx_protein):
        ti = nb + offset
        ch = rec["chain"]
        if ch not in ctx_chain_to_iid:
            ctx_chain_to_iid[ch] = next_cid
            ctx_chain_toks[ch] = []
            next_cid += 1
        ci = ctx_chain_to_iid[ch]
        batch["chain_iid"][:, ti] = ci
        batch["molecule_iid"][:, ti] = ci
        batch["molecule_entity_id"][:, ti] = ci
        ctx_chain_toks[ch].append(ti)
        _populate_polymer_residue(batch, ti, rec, condition_coords=True, backbone_only=False, condition_sequence=True)
        if (ch, rec["res_seq"]) in hot_set:
            batch[C_HOT.full_name][:, ti, :] = batch["atom37_mask"][:, ti, :]
        token_meta.append(
            {"chain": ch, "res_seq": rec["res_seq"], "res_name": rec["res_name"], "is_designed": False, "is_hetatm": False}
        )
    for ch, idxs in ctx_chain_toks.items():
        _set_polymer_chain_topology(dist_mat, ordering, idxs)

    # 3) Atomized small-molecule ligand: [nb + np_ctx, n)
    lig_start = nb + np_ctx
    lig_cid = next_cid
    atom_tok_idx = UNIFIED_ATOM37_ENCODING.token_to_idx["<A>"]
    for li, atom in enumerate(lig_atoms):
        ti = lig_start + li
        z_num = _ELEMENT_TO_ATOMIC_NUM.get(atom.element.upper(), 6)
        batch["residue_type"][:, ti] = atom_tok_idx
        batch[C_SEQ.full_name][:, ti] = atom_tok_idx
        batch["token_type"][:, ti] = TokenType.ATOMIZED
        batch["supports_local_latent"][:, ti] = False
        batch["chain_iid"][:, ti] = lig_cid
        batch["molecule_iid"][:, ti] = lig_cid
        batch["molecule_entity_id"][:, ti] = lig_cid
        batch["coords"][:, ti, 1, 0] = atom.x
        batch["coords"][:, ti, 1, 1] = atom.y
        batch["coords"][:, ti, 1, 2] = atom.z
        batch["atom37_mask"][:, ti, 1] = True
        batch[C_CRD.full_name][:, ti, 1, 0] = atom.x
        batch[C_CRD.full_name][:, ti, 1, 1] = atom.y
        batch[C_CRD.full_name][:, ti, 1, 2] = atom.z
        batch[C_CRDGRP.full_name][:, ti, 1] = C_CRDGRP.KNOWN_ABSOLUTE_COORDS
        batch["element"][:, ti, 1] = z_num
        batch["ground_truth_element"][:, ti, 1] = z_num
        batch["charge"][:, ti, 1] = atom.charge
        token_meta.append(
            {
                "chain": ligand_rec["chain"],
                "res_seq": ligand_rec["res_seq"],
                "res_name": ligand_rec["raw_res_name"],
                "atom_name": atom.atom_name,
                "element": atom.element.upper(),
                "is_designed": False,
                "is_hetatm": True,
            }
        )

    lig_bonds = _infer_ligand_bonds(lig_atoms, conect_pairs)
    for u, v, order, is_arom in lig_bonds:
        gi, gj = lig_start + u, lig_start + v
        batch["bond_mask"][:, gi, gj] = True
        batch["bond_mask"][:, gj, gi] = True
        batch["bond_order"][:, gi, gj] = order
        batch["bond_order"][:, gj, gi] = order
        batch["is_aromatic"][:, gi, gj] = is_arom
        batch["is_aromatic"][:, gj, gi] = is_arom

    if lig_bonds:
        lig_dist = _bfs_shortest_paths(nl, [(u, v) for u, v, _, _ in lig_bonds])
        dist_mat[lig_start:n, lig_start:n] = torch.from_numpy(lig_dist)

    batch["token_bond_path_length"] = dist_mat.unsqueeze(0).expand(b, -1, -1).contiguous()
    batch["canonical_polymer_ordering"] = ordering.unsqueeze(0).expand(b, -1, -1).contiguous()

    _apply_sequence_conditioning(batch)
    centers = _center_on_conditioned_atoms(batch)
    batch["_export_meta"] = {
        "task": "ligand",
        "binder_chain": binder_chain,
        "ligand_resname": ligand_rec["raw_res_name"],
        "designed_mask": [True] * nb + [False] * (np_ctx + nl),
        "tokens": token_meta,
        "target_center_angstrom": centers[0].detach().cpu().numpy().tolist(),
    }
    return _move_batch_tensors(batch, device)


def make_nucleic_binder_batch(
    target_path: str | Path,
    binder_length: int,
    *,
    target_chains: Sequence[str] | str | None = None,
    hotspots: Sequence[str | int | tuple[str, int]] | None = None,
    backbone_only: bool = False,
    batch_size: int = 1,
    device: str | torch.device = "cpu",
    example_prefix: str = "nucleic_binder",
) -> dict[str, Any]:
    """Build a standalone HyDeNovo-1.0 batch for DNA or RNA binder design.

    Conditions on the target DNA (``DA/DC/DG/DT``) and/or RNA (``A/C/G/U``) strands in
    ``target_path`` alongside ``binder_length`` designed protein residues.
    """
    atoms, _ = _parse_structure_file(target_path)
    grouped = _group_residues(atoms)
    keep_chains = (
        {target_chains} if isinstance(target_chains, str) else (set(target_chains) if target_chains is not None else None)
    )
    na_res = [
        r for r in grouped
        if r["token_type"] in (TokenType.DNA, TokenType.RNA)
        and (keep_chains is None or r["chain"] in keep_chains)
    ]
    if not na_res:
        raise ValueError(f"No DNA/RNA nucleotides found in {target_path} (chains={target_chains!r})")

    na_chain_order: list[str] = []
    for r in na_res:
        if r["chain"] not in na_chain_order:
            na_chain_order.append(r["chain"])
    binder_chain = _pick_free_chain_id(set(na_chain_order))
    default_hot_chain = na_chain_order[0] if len(na_chain_order) == 1 else None
    hot_set = _parse_hotspot_spec(hotspots, default_chain=default_hot_chain)

    nb = int(binder_length)
    nt = len(na_res)
    n = nb + nt
    b = int(batch_size)
    batch = _allocate_empty_batch(n, b, device="cpu", example_prefix=example_prefix)

    dist_mat = torch.zeros((n, n), dtype=torch.int16)
    ordering = torch.zeros((n, n), dtype=torch.int8)

    # Binder protein chain: [0, nb)
    batch["chain_iid"][:, :nb] = 0
    batch["molecule_iid"][:, :nb] = 0
    batch["molecule_entity_id"][:, :nb] = 1000
    _set_polymer_chain_topology(dist_mat, ordering, list(range(nb)))

    chain_to_iid = {ch: idx + 1 for idx, ch in enumerate(na_chain_order)}
    chain_toks: dict[str, list[int]] = {ch: [] for ch in na_chain_order}
    token_meta: list[dict[str, Any]] = [
        {"chain": binder_chain, "res_seq": i + 1, "is_designed": True, "is_hetatm": False}
        for i in range(nb)
    ]
    for offset, rec in enumerate(na_res):
        ti = nb + offset
        ci = chain_to_iid[rec["chain"]]
        batch["chain_iid"][:, ti] = ci
        batch["molecule_iid"][:, ti] = ci
        batch["molecule_entity_id"][:, ti] = ci
        chain_toks[rec["chain"]].append(ti)
        _populate_polymer_residue(
            batch,
            ti,
            rec,
            condition_coords=True,
            backbone_only=backbone_only,
            condition_sequence=True,
        )
        if (rec["chain"], rec["res_seq"]) in hot_set:
            batch[C_HOT.full_name][:, ti, :] = batch["atom37_mask"][:, ti, :]
        token_meta.append(
            {"chain": rec["chain"], "res_seq": rec["res_seq"], "res_name": rec["res_name"], "is_designed": False, "is_hetatm": False}
        )

    for ch in na_chain_order:
        _set_polymer_chain_topology(dist_mat, ordering, chain_toks[ch])

    batch["token_bond_path_length"] = dist_mat.unsqueeze(0).expand(b, -1, -1).contiguous()
    batch["canonical_polymer_ordering"] = ordering.unsqueeze(0).expand(b, -1, -1).contiguous()

    _apply_sequence_conditioning(batch)
    centers = _center_on_conditioned_atoms(batch)
    batch["_export_meta"] = {
        "task": "nucleic",
        "binder_chain": binder_chain,
        "designed_mask": [True] * nb + [False] * nt,
        "tokens": token_meta,
        "target_center_angstrom": centers[0].detach().cpu().numpy().tolist(),
    }
    return _move_batch_tensors(batch, device)


def decode_sequence(
    residue_type: torch.Tensor | np.ndarray,
    padding_mask: torch.Tensor | np.ndarray | None = None,
) -> str:
    """Decode a 1D ``[L]`` tensor of unified residue IDs into a 1-letter sequence."""
    ids = residue_type.detach().cpu().tolist() if torch.is_tensor(residue_type) else np.asarray(residue_type).tolist()
    mask = (
        padding_mask.detach().cpu().tolist()
        if torch.is_tensor(padding_mask)
        else (np.asarray(padding_mask).tolist() if padding_mask is not None else [True] * len(ids))
    )
    chars: list[str] = []
    for r_id, valid in zip(ids, mask):
        if not valid:
            continue
        if r_id < 0 or r_id >= UNIFIED_ATOM37_ENCODING.n_tokens:
            chars.append("X")
        else:
            res3 = UNIFIED_ATOM37_ENCODING.idx_to_token[int(r_id)]
            if res3 in AA3_TO_1:
                chars.append(AA3_TO_1[res3])
            elif res3 in ("A", "C", "G", "U"):
                chars.append(res3)
            elif res3 in ("DA", "DC", "DG", "DT"):
                chars.append(res3[1])
            else:
                chars.append("X")
    return "".join(chars)


def _iter_valid_atoms(
    coords: torch.Tensor | np.ndarray,
    residue_type: torch.Tensor | np.ndarray,
    atom_mask: torch.Tensor | np.ndarray,
    padding_mask: torch.Tensor | np.ndarray | None = None,
    chain_ids: list[str] | None = None,
    export_meta: dict[str, Any] | None = None,
):
    coords_np = coords.detach().cpu().float().numpy() if torch.is_tensor(coords) else np.asarray(coords, dtype=np.float32)
    res_np = residue_type.detach().cpu().numpy() if torch.is_tensor(residue_type) else np.asarray(residue_type)
    amask_np = atom_mask.detach().cpu().numpy().astype(bool) if torch.is_tensor(atom_mask) else np.asarray(atom_mask, dtype=bool)
    pmask_np = (
        padding_mask.detach().cpu().numpy().astype(bool)
        if torch.is_tensor(padding_mask)
        else (np.asarray(padding_mask, dtype=bool) if padding_mask is not None else np.ones(len(res_np), dtype=bool))
    )
    meta_tokens = export_meta.get("tokens") if export_meta is not None else None

    atom_serial = 0
    res_counter_by_chain: dict[str, int] = {}
    for tok_idx in range(len(res_np)):
        if not pmask_np[tok_idx]:
            continue
        tmeta = meta_tokens[tok_idx] if (meta_tokens is not None and tok_idx < len(meta_tokens)) else None
        if tmeta is not None and tmeta.get("is_hetatm", False):
            xyz = coords_np[tok_idx, 1]
            if not np.isfinite(xyz).all():
                continue
            atom_serial += 1
            yield (
                "HETATM",
                atom_serial,
                str(tmeta.get("atom_name", "C1")),
                str(tmeta.get("res_name", "LIG")),
                str(tmeta.get("chain", "L")),
                int(tmeta.get("res_seq", 1)),
                float(xyz[0]),
                float(xyz[1]),
                float(xyz[2]),
                str(tmeta.get("element", "C")),
            )
            continue

        r_id = int(res_np[tok_idx])
        if r_id < 0 or r_id >= UNIFIED_ATOM37_ENCODING.n_tokens:
            continue
        res_name = UNIFIED_ATOM37_ENCODING.idx_to_token[r_id]
        atom_names = UNIFIED_ATOM37_ENCODING.token_atoms.get(res_name)
        if atom_names is None:
            continue
        if tmeta is not None:
            chain = str(tmeta.get("chain", "A"))
            res_seq = int(tmeta.get("res_seq", tok_idx + 1))
        else:
            chain = chain_ids[tok_idx] if chain_ids is not None else "A"
            res_counter_by_chain[chain] = res_counter_by_chain.get(chain, 0) + 1
            res_seq = res_counter_by_chain[chain]
        for slot in range(37):
            if not amask_np[tok_idx, slot]:
                continue
            aname = str(atom_names[slot]).strip()
            if not aname or aname == "OXT":
                continue
            xyz = coords_np[tok_idx, slot]
            if not np.isfinite(xyz).all():
                continue
            atom_serial += 1
            elem = _infer_element(aname)
            yield "ATOM", atom_serial, aname, res_name, chain, res_seq, float(xyz[0]), float(xyz[1]), float(xyz[2]), elem


def write_mmcif(
    path: str | Path,
    coords: torch.Tensor | np.ndarray,
    residue_type: torch.Tensor | np.ndarray,
    atom_mask: torch.Tensor | np.ndarray,
    *,
    padding_mask: torch.Tensor | np.ndarray | None = None,
    chain_ids: list[str] | None = None,
    export_meta: dict[str, Any] | None = None,
    entry_id: str = "hydenovo",
) -> Path:
    """Write an all-atom Atom37 prediction (coordinates in Angstroms) to an mmCIF file."""
    out_path = Path(path)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    lines = [
        f"data_{entry_id}",
        "#",
        "loop_",
        "_atom_site.group_PDB",
        "_atom_site.id",
        "_atom_site.type_symbol",
        "_atom_site.label_atom_id",
        "_atom_site.label_alt_id",
        "_atom_site.label_comp_id",
        "_atom_site.label_asym_id",
        "_atom_site.label_entity_id",
        "_atom_site.label_seq_id",
        "_atom_site.pdbx_PDB_ins_code",
        "_atom_site.Cartn_x",
        "_atom_site.Cartn_y",
        "_atom_site.Cartn_z",
        "_atom_site.occupancy",
        "_atom_site.B_iso_or_equiv",
        "_atom_site.auth_seq_id",
        "_atom_site.auth_comp_id",
        "_atom_site.auth_asym_id",
        "_atom_site.auth_atom_id",
        "_atom_site.pdbx_PDB_model_num",
    ]
    chain_to_entity: dict[tuple[str, str], int] = {}
    for group, serial, aname, res_name, chain, res_seq, x, y, z, elem in _iter_valid_atoms(
        coords,
        residue_type,
        atom_mask,
        padding_mask=padding_mask,
        chain_ids=chain_ids,
        export_meta=export_meta,
    ):
        ekey = (group, chain)
        if ekey not in chain_to_entity:
            chain_to_entity[ekey] = len(chain_to_entity) + 1
        ent_id = chain_to_entity[ekey]
        q_atom = f'"{aname}"' if ("'" in aname or " " in aname) else aname
        lbl_seq = "." if group == "HETATM" else str(res_seq)
        lines.append(
            f"{group} {serial} {elem} {q_atom} . {res_name} {chain} {ent_id} {lbl_seq} ? "
            f"{x:.3f} {y:.3f} {z:.3f} 1.00 0.00 {res_seq} {res_name} {chain} {q_atom} 1"
        )
    lines.append("#")
    out_path.write_text("\n".join(lines) + "\n", encoding="utf-8")
    return out_path


def write_pdb(
    path: str | Path,
    coords: torch.Tensor | np.ndarray,
    residue_type: torch.Tensor | np.ndarray,
    atom_mask: torch.Tensor | np.ndarray,
    *,
    padding_mask: torch.Tensor | np.ndarray | None = None,
    chain_ids: list[str] | None = None,
    export_meta: dict[str, Any] | None = None,
) -> Path:
    """Write an all-atom Atom37 prediction (coordinates in Angstroms) to a PDB file."""
    out_path = Path(path)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    lines: list[str] = []
    for group, serial, aname, res_name, chain, res_seq, x, y, z, elem in _iter_valid_atoms(
        coords,
        residue_type,
        atom_mask,
        padding_mask=padding_mask,
        chain_ids=chain_ids,
        export_meta=export_meta,
    ):
        rec_tag = f"{group:<6s}"
        atom_field = f"{aname:<4s}" if len(aname) == 4 else f" {aname:<3s}"
        lines.append(
            f"{rec_tag}{serial % 100000:5d} {atom_field} {res_name:>3s} {chain[0]:1s}{res_seq % 10000:4d}    "
            f"{x:8.3f}{y:8.3f}{z:8.3f}  1.00  0.00          {elem:>2s}"
        )
    lines.append("END")
    out_path.write_text("\n".join(lines) + "\n", encoding="utf-8")
    return out_path


def read_protein_structure(
    path: str | Path,
    *,
    chains: Sequence[str] | str | None = None,
    center: bool = False,
    device: str | torch.device = "cpu",
) -> dict[str, Any]:
    """Read a protein (or protein/nucleic) PDB or mmCIF file into a HyDeNovo-1.0 Atom37 batch.

    Suitable for ``encode``, ``predict_function``, ``predict_sites_v15``, ``inverse_fold``,
    or ``partial_diffuse``. Pass ``center=True`` to shift coordinates to zero center of mass.
    """
    p = Path(path)
    atoms, _ = _parse_structure_file(p)
    grouped = _group_residues(atoms)
    keep_chains = {chains} if isinstance(chains, str) else (set(chains) if chains is not None else None)
    residues = [
        r for r in grouped
        if r["token_type"] in (TokenType.PROTEIN, TokenType.NCAA, TokenType.DNA, TokenType.RNA)
        and (keep_chains is None or r["chain"] in keep_chains)
    ]
    if not residues:
        raise ValueError(f"No polymer ATOM records parsed from {p}")

    n = len(residues)
    batch = _allocate_empty_batch(n, 1, device="cpu", example_prefix=p.stem)
    chain_to_int: dict[str, int] = {}
    chain_toks: dict[str, list[int]] = {}
    token_meta: list[dict[str, Any]] = []

    for i, rec in enumerate(residues):
        ch = rec["chain"]
        if ch not in chain_to_int:
            chain_to_int[ch] = len(chain_to_int)
            chain_toks[ch] = []
        ci = chain_to_int[ch]
        batch["chain_iid"][0, i] = ci
        batch["molecule_iid"][0, i] = ci
        batch["molecule_entity_id"][0, i] = ci
        chain_toks[ch].append(i)
        _populate_polymer_residue(batch, i, rec, condition_coords=False, condition_sequence=False)
        token_meta.append(
            {"chain": ch, "res_seq": rec["res_seq"], "res_name": rec["res_name"], "is_designed": True, "is_hetatm": False}
        )

    dist_mat = torch.zeros((n, n), dtype=torch.int16)
    ordering = torch.zeros((n, n), dtype=torch.int8)
    for ch, idxs in chain_toks.items():
        _set_polymer_chain_topology(dist_mat, ordering, idxs)
    batch["token_bond_path_length"] = dist_mat.unsqueeze(0)
    batch["canonical_polymer_ordering"] = ordering.unsqueeze(0)
    batch["chain_ids"] = [[r["chain"] for r in residues]]
    batch["_export_meta"] = {
        "task": "structure",
        "designed_mask": [True] * n,
        "tokens": token_meta,
    }
    if center:
        ca_mask = batch["atom37_mask"][0, :, 1]
        if bool(ca_mask.any().item()):
            c = batch["coords"][0, ca_mask, 1, :].mean(dim=0)
        elif bool(batch["atom37_mask"][0].any().item()):
            c = batch["coords"][0][batch["atom37_mask"][0]].mean(dim=0)
        else:
            c = torch.zeros(3, dtype=torch.float32)
        batch["coords"][0] = torch.where(batch["atom37_mask"][0][..., None], batch["coords"][0] - c, batch["coords"][0])
        batch["_target_center_angstrom"] = c.unsqueeze(0)

    return _move_batch_tensors(batch, device)
