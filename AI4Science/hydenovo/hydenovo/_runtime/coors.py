"""Coordinate unit conversion helpers (nm <-> Angstrom)."""
from __future__ import annotations

import torch

NM_TO_ANG_SCALE = 10.0


def ang_to_nm(trans: torch.Tensor) -> torch.Tensor:
    return trans / NM_TO_ANG_SCALE


def nm_to_ang(trans: torch.Tensor) -> torch.Tensor:
    return trans * NM_TO_ANG_SCALE


def trans_nm_to_atom37(trans_nm: torch.Tensor) -> torch.Tensor:
    """Place CA coordinates (in nm) into slot 1 of an Atom37 tensor (in Angstroms)."""
    coors = torch.zeros((*trans_nm.shape[:-1], 37, 3), device=trans_nm.device, dtype=trans_nm.dtype)
    coors[..., 1, :] = nm_to_ang(trans_nm)
    return coors
