"""ASE Atoms state extraction (charge, multiplicity, periodicity) for HyFF engines."""
from __future__ import annotations

import numpy as np

from hyff.api import _charge, _multiplicity


def system_state(atoms) -> tuple[float, int, bool]:
    """Return ``(charge, multiplicity, periodic)`` from an ASE ``Atoms`` object."""
    info = atoms.info
    if 'multiplicity' in info and 'spin' in info and info['multiplicity'] != info['spin']:
        raise ValueError('atoms.info has different "multiplicity" and "spin"; give multiplicity 2S+1 once')
    charge = _charge(info.get('charge', 0.0))
    multiplicity = _multiplicity(info.get('multiplicity', info.get('spin', 1)))
    pbc = np.asarray(atoms.pbc, dtype=bool)
    if pbc.any() and not pbc.all():
        raise ValueError('HyFF evaluates isolated (pbc=False) or fully periodic (pbc=True) systems')
    return charge, multiplicity, bool(pbc.all())
