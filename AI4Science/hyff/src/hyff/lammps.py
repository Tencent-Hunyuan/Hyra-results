"""LAMMPS Python bridge for HyFF v1.5 and Gen-1 models (``metal`` units).

Because HyFF is a many-body equivariant neural network potential (not a pairwise potential),
the cleanest Python integration with LAMMPS is ``fix external pf/callback`` (full-system
energy, forces, and virial per MD step in ``units metal``: eV, Angstrom, eV/Angstrom, bar).

Example LAMMPS input (see ``docs/lammps.md`` for full details)::

    units           metal
    atom_style      atomic
    read_data       si.data
    mass            1 28.0855
    pair_style      zero 6.0
    pair_coeff      * *
    fix             hyff all external pf/callback 1 1
    python          hyff_callback input 5 SELF i64 i64 f64 f64 format pii** file hyff_lammps_driver.py
    fix_modify      hyff energy yes virial yes

This module provides :class:`HyFFLAMMPSDriver`, a ready-to-use callback engine that converts
between LAMMPS ``metal`` conventions and HyFF (including virial ``W = -V * sigma`` in eV
and pressure tensor in bar), supporting both fixed-cell fast CUDA engines and variable-cell
(NPT / ``fix box/relax``) eager GPU evaluation.
"""
from __future__ import annotations

import numpy as np

from hyff._device import is_nvidia_cuda
from hyff.graph import stress_to_virial

EV_A3_TO_BAR = 1_602_176.634


def lammps_box_to_cell(boxlo, boxhi, xy=0.0, yz=0.0, xz=0.0) -> np.ndarray:
    """Convert LAMMPS orthogonal/triclinic box bounds to a ``(3, 3)`` row-vector cell in Angstrom.

    LAMMPS convention:
      ``a = (xhi - xlo, 0, 0)``
      ``b = (xy, yhi - ylo, 0)``
      ``c = (xz, yz, zhi - zlo)``
    """
    lx = float(boxhi[0] - boxlo[0])
    ly = float(boxhi[1] - boxlo[1])
    lz = float(boxhi[2] - boxlo[2])
    return np.array([
        [lx, 0.0, 0.0],
        [float(xy), ly, 0.0],
        [float(xz), float(yz), lz],
    ], dtype=np.float64)


def hyff_virial_to_lammps_6(virial_voigt_eV: np.ndarray) -> np.ndarray:
    """Reorder HyFF/ASE Voigt virial ``[xx, yy, zz, yz, xz, xy]`` to LAMMPS ``[xx, yy, zz, xy, xz, yz]`` (eV)."""
    v = np.asarray(virial_voigt_eV, dtype=np.float64).reshape(6)
    return np.array([v[0], v[1], v[2], v[5], v[4], v[3]], dtype=np.float64)


class HyFFLAMMPSDriver:
    """Full-system LAMMPS ``fix external pf/callback`` driver in ``units metal``.

    Args:
        model: HyFF model name (e.g. ``"mat-flash"``, ``"mat-pro"``, ``"mol-flash"``,
            ``"mol-pro"``, ``"presto"``) or checkpoint path.
        type_to_atomic_number: Mapping ``{lammps_type_1based: Z}`` or sequence of atomic
            numbers indexed by ``type - 1`` (e.g. ``[14]`` for pure Si).
        weights: Optional explicit checkpoint path (e.g. fine-tuned weights).
        device: ``"cuda"`` (default) or ``"cpu"``.
        engine: ``"auto"`` (default), ``"fast"``, or ``"eager"``.
        charge: Total system charge (default ``0.0``).
        multiplicity: Spin multiplicity ``2S+1`` (default ``1``).
        **options: Extra options passed to :func:`hyff.create_engine`.
    """

    def __init__(
        self,
        model: str = 'mat-flash',
        type_to_atomic_number=None,
        *,
        weights: str | None = None,
        device: str = 'cuda',
        engine: str = 'auto',
        charge: float = 0.0,
        multiplicity: int = 1,
        fix_id: str = 'hyff',
        **options,
    ):
        if type_to_atomic_number is None:
            raise ValueError('Provide type_to_atomic_number mapping LAMMPS atom types (1..N) to atomic numbers Z')
        if isinstance(type_to_atomic_number, dict):
            self.type_map = {int(k): int(v) for k, v in type_to_atomic_number.items()}
        else:
            self.type_map = {i + 1: int(z) for i, z in enumerate(type_to_atomic_number)}
        max_type = max(self.type_map) if self.type_map else 0
        lut = np.full(max(max_type + 1, 1), -1, dtype=np.int64)
        for t, z in self.type_map.items():
            if t >= 0:
                lut[t] = z
        self._type_lut = lut
        self.model_name = model
        self.weights = weights
        self.device = str(device)
        self.charge = float(charge)
        self.multiplicity = int(multiplicity)
        self.fix_id = str(fix_id)
        self.options = dict(options)
        cuda = is_nvidia_cuda(self.device)
        if engine == 'auto':
            engine = 'fast' if cuda else 'eager'
        if engine not in ('fast', 'eager'):
            raise ValueError(f'engine must be auto, fast, or eager, got {engine!r}')
        if engine == 'fast' and not cuda:
            raise ValueError(
                "engine='fast' needs an NVIDIA CUDA device; use engine='eager' on AMD GPUs and the CPU"
            )
        self.engine_mode = engine
        self._fast = None
        self._fast_cell = None
        self._fast_numbers = None
        self._fast_rebinds = 0
        self._eager = None

    def _ensure_eager(self):
        if self._eager is None:
            import hyff
            eager_opts = {k: v for k, v in self.options.items() if k in ('skin', 'long_range')}
            self._eager = hyff.load(self.model_name, weights=self.weights, device=self.device, **eager_opts)
        return self._eager

    def atomic_numbers(self, atom_types) -> np.ndarray:
        types = np.asarray(atom_types, dtype=np.int64).reshape(-1)
        lut = self._type_lut
        valid = (types >= 0) & (types < len(lut))
        if valid.all():
            z = lut[types]
            if (z >= 0).all():
                return z
        for t in types:
            ti = int(t)
            if ti not in self.type_map:
                raise ValueError(f'LAMMPS atom type {ti} missing from type_to_atomic_number')
        return np.array([self.type_map[int(t)] for t in types], dtype=np.int64)

    def _build_fast(self, pos: np.ndarray, z: np.ndarray, cell_arr: np.ndarray | None) -> None:
        self.close()
        import hyff
        self._fast = hyff.create_engine(
            self.model_name, pos, z, cell_arr,
            charge=self.charge, multiplicity=self.multiplicity,
            weights=self.weights, **self.options,
        )
        self._fast_numbers = z.copy()
        self._fast_cell = None if cell_arr is None else cell_arr.copy()

    def compute(
        self,
        positions: np.ndarray,
        atom_types: np.ndarray,
        cell: np.ndarray | None = None,
        *,
        compute_virial: bool = True,
    ) -> dict[str, np.ndarray | float | None]:
        """Evaluate energy (eV), forces (eV/A), ASE Voigt stress (eV/A^3), and LAMMPS 6-virial (eV).

        LAMMPS ``fix_external_set_virial_global`` expects ``[vxx, vyy, vzz, vxy, vxz, vyz]``
        in ``eV`` (energy units, ``W = -V * sigma``).
        """
        pos = np.asarray(positions, dtype=np.float64)
        z = self.atomic_numbers(atom_types)
        cell_arr = None if cell is None else np.asarray(cell, dtype=np.float64).reshape(3, 3)

        stress_voigt = None
        use_eager = self.engine_mode != 'fast'
        if not use_eager:
            same_sys = (
                self._fast is not None
                and self._fast_numbers is not None
                and np.array_equal(z, self._fast_numbers)
                and ((cell_arr is None) == (self._fast_cell is None))
            )
            if not same_sys:
                try:
                    self._build_fast(pos, z, cell_arr)
                    self._fast_rebinds = 0
                except (ValueError, RuntimeError):
                    use_eager = True
            elif cell_arr is not None and not np.array_equal(cell_arr, self._fast_cell):
                try:
                    self._fast.set_cell(cell_arr)
                    self._fast_cell = cell_arr.copy()
                except (ValueError, NotImplementedError):
                    if self._fast_rebinds < 4 and float(np.linalg.det(cell_arr)) > 0:
                        try:
                            self._build_fast(pos, z, cell_arr)
                            self._fast_rebinds += 1
                        except (ValueError, RuntimeError):
                            use_eager = True
                    else:
                        use_eager = True

        if not use_eager:
            need_strain = bool(compute_virial and cell_arr is not None)
            pos32 = np.ascontiguousarray(pos, dtype=np.float32)
            try:
                e_t, f_t, s_t = self._fast.eval_gpu(pos32, strain=need_strain)
                energy = float(e_t.item())
                forces = f_t.detach().cpu().numpy()
                stress_voigt = None if s_t is None else s_t.detach().double().cpu().numpy()
            except NotImplementedError:
                # Gen-1 compiled engines do not differentiate the cell; use eager for virial.
                if need_strain:
                    eager = self._ensure_eager()
                    energy, forces, stress_voigt = eager.energy_forces_stress(
                        pos, z, cell_arr, self.charge, self.multiplicity)
                else:
                    energy, forces = self._fast.energy_forces(pos32)
        else:
            eager = self._ensure_eager()
            if compute_virial and cell_arr is not None:
                energy, forces, stress_voigt = eager.energy_forces_stress(
                    pos, z, cell_arr, self.charge, self.multiplicity)
            else:
                energy, forces = eager.energy_forces(pos, z, cell_arr, self.charge, self.multiplicity)

        virial_lammps = None
        if stress_voigt is not None and cell_arr is not None:
            virial_ase = stress_to_virial(stress_voigt, cell_arr)
            virial_lammps = hyff_virial_to_lammps_6(virial_ase)
        return dict(
            energy_eV=float(energy),
            forces_eV_A=np.asarray(forces, dtype=np.float64),
            stress_voigt_eV_A3=None if stress_voigt is None else np.asarray(stress_voigt, dtype=np.float64),
            virial_lammps_eV=virial_lammps,
        )

    def callback(self, lmp, ntimestep, nlocal, tag, x, fext):
        """Ready-to-register callback for ``lmp.set_fix_external_callback("hyff", driver.callback, lmp)``.

        Works on single-rank LAMMPS runs (``nlocal == natoms``), including NPT and runs where
        ``atom_modify sort`` reorders local atom storage. For multi-rank MPI LAMMPS runs, gather
        positions on rank 0 or scatter via ``lmp.gather_atoms`` / ``lmp.scatter_atoms``.
        """
        natoms = int(lmp.get_natoms())
        if nlocal != natoms:
            raise RuntimeError(
                'HyFFLAMMPSDriver.callback expects a single-rank LAMMPS run (nlocal == natoms); '
                'for MPI runs gather global coordinates before calling driver.compute().'
            )
        boxlo, boxhi, xy, yz, xz, pbc, _ = lmp.extract_box()
        periodic = all(bool(p) for p in pbc)
        if any(bool(p) for p in pbc) and not periodic:
            raise ValueError('HyFF requires pbc to be all periodic (p p p) or all non-periodic')
        cell = lammps_box_to_cell(boxlo, boxhi, xy, yz, xz) if periodic else None
        atom_types = np.ctypeslib.as_array(lmp.extract_atom('type', 0), shape=(nlocal,))
        pos = np.asarray(x, dtype=np.float64).reshape(nlocal, 3)

        # Preserve canonical atom ordering across LAMMPS `atom_modify sort` reorders so
        # multi-species systems never recompile their bound CUDA engine.
        perm = None
        if self._fast_numbers is not None and len(self._fast_numbers) == nlocal:
            z_local = self.atomic_numbers(atom_types)
            if not np.array_equal(z_local, self._fast_numbers):
                tag_arr = np.asarray(tag, dtype=np.int64).reshape(-1)
                if len(tag_arr) == nlocal and int(tag_arr.min()) == 1 and int(tag_arr.max()) == nlocal:
                    candidate = tag_arr - 1
                    z_canon = np.empty_like(z_local)
                    z_canon[candidate] = z_local
                    if np.array_equal(z_canon, self._fast_numbers):
                        perm = candidate
                        pos_canon = np.empty_like(pos)
                        pos_canon[perm] = pos
                        types_canon = np.empty(nlocal, dtype=atom_types.dtype)
                        types_canon[perm] = atom_types
                        pos = pos_canon
                        atom_types = types_canon

        out = self.compute(pos, atom_types, cell, compute_virial=periodic)
        if perm is not None:
            fext[:] = out['forces_eV_A'][perm]
        else:
            fext[:] = out['forces_eV_A']
        lmp.fix_external_set_energy_global(self.fix_id, out['energy_eV'])
        if out['virial_lammps_eV'] is not None:
            lmp.fix_external_set_virial_global(self.fix_id, out['virial_lammps_eV'].tolist())

    def close(self):
        if self._fast is not None:
            self._fast.close()
            self._fast = self._fast_cell = self._fast_numbers = None

    def __enter__(self):
        return self

    def __exit__(self, *exc):
        self.close()


__all__ = ['EV_A3_TO_BAR', 'HyFFLAMMPSDriver', 'hyff_virial_to_lammps_6', 'lammps_box_to_cell']
