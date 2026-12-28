"""ASE calculator for all HyFF models (Gen-1 presto..largo and v1.5 Flash/Pro).

    from ase.build import bulk
    from hyff.calculator import HyFFCalculator

    atoms = bulk("Si", "diamond", a=5.43)
    atoms.calc = HyFFCalculator("mat-pro")
    energy = atoms.get_potential_energy()   # eV
    forces = atoms.get_forces()             # eV/A
    stress = atoms.get_stress()             # eV/A^3, Voigt [xx, yy, zz, yz, xz, xy]

The calculator returns ``energy`` (eV), ``free_energy`` (eV), ``forces`` (eV/A), and for
fully periodic (``pbc=True``) systems ``stress`` (eV/A^3 in ASE Voigt convention
``sigma = +(1/V) dE/depsilon``, compatible with ``FrechetCellFilter`` and ``ExpCellFilter``).
The total charge and spin multiplicity 2S+1 are read from ``atoms.info["charge"]`` and
``atoms.info["multiplicity"]`` (or ``atoms.info["spin"]``); without them the calculator's
defaults are used.

``engine="fast"`` builds the model's compiled CUDA engine for one fixed system and reuses it
across steps (e.g. fixed-cell MD or fixed-cell geometry optimization). When a variable-cell
filter (such as ``FrechetCellFilter``) changes the periodic cell on a v1.5 fixed-cell engine
(``mat-flash``, ``mat-pro``, ``mol-flash``, ``mol-pro``), the calculator seamlessly delegates
variable-cell evaluations to the shared eager GPU model without recompiling CUDA graphs.
``engine="eager"`` evaluates the plain PyTorch model on any sequence of structures on CPU or GPU.
``engine="auto"`` (default) selects ``fast`` on NVIDIA CUDA and ``eager`` on AMD GPUs and the CPU.
"""
from __future__ import annotations

import numpy as np
from ase.calculators.calculator import Calculator, PropertyNotImplementedError, all_changes

from hyff._device import is_nvidia_cuda
from hyff.api import _charge, _multiplicity, _structure
from hyff.registry import V15_ENGINES

ENGINES = ('auto', 'fast', 'eager')
EAGER_OPTIONS = ('skin', 'long_range')


class HyFFCalculator(Calculator):
    """ASE calculator: ``HyFFCalculator(model, weights=None, charge=0, multiplicity=1, engine='auto', device='cuda')``.

    ``model`` is a model name (``presto``, ``vivace``, ``moderato``, ``andante``, ``largo``,
    ``mat-flash``, ``mat-pro``, ``mol-flash``, ``mol-pro``); ``weights`` is an explicit
    checkpoint such as fine-tuned weights. Further keyword options are forwarded to
    :func:`hyff.create_engine` for ``engine='fast'`` and ``skin``/``long_range`` for ``engine='eager'``.
    """

    implemented_properties = ['energy', 'free_energy', 'forces', 'stress']

    def __init__(self, model=None, *, weights=None, adapter=None, charge=0, multiplicity=1, engine='auto',
                 device='cuda', **options):
        super().__init__()
        if engine not in ENGINES:
            raise ValueError(f'engine must be one of {", ".join(ENGINES)}, got {engine!r}')
        self.device = str(device)
        cuda = is_nvidia_cuda(self.device)
        if adapter is not None:
            if engine == 'fast':
                raise ValueError(
                    "engine='fast' requires a merged checkpoint; merge the LoRA adapter first with "
                    "hyff.merge_lora(adapter, output) and pass weights=output, or use engine='eager'"
                )
            if engine == 'auto':
                engine = 'eager'
        if engine == 'auto':
            engine = 'fast' if cuda else 'eager'
        if engine == 'fast' and not cuda:
            raise ValueError(
                "engine='fast' needs an NVIDIA CUDA device; use engine='eager' on AMD GPUs and the CPU"
            )
        if model is None and weights is None and adapter is None:
            model = 'presto'
        self.model_name, self.weights, self.adapter = model, weights, adapter
        self.default_charge = _charge(charge)
        self.default_multiplicity = _multiplicity(multiplicity)
        self.engine = engine
        self.options = dict(options)
        self._fast = self._fast_key = self._fast_cell = None
        self._eager = None
        if engine == 'eager':
            unknown = sorted(set(self.options) - set(EAGER_OPTIONS))
            if unknown:
                raise ValueError(f"Option {unknown[0]!r} applies to engine='fast'; the eager engine takes "
                                 f"{', '.join(EAGER_OPTIONS)}")
            self._ensure_eager()

    def _ensure_eager(self):
        if self._eager is None:
            import hyff
            eager_opts = {k: v for k, v in self.options.items() if k in EAGER_OPTIONS}
            self._eager = hyff.load(self.model_name, weights=self.weights, adapter=self.adapter,
                                    device=self.device, **eager_opts)
        return self._eager

    def system_state(self, atoms):
        """(charge, multiplicity, periodic) of ``atoms``, from ``atoms.info`` or the calculator defaults."""
        info = atoms.info
        if 'multiplicity' in info and 'spin' in info and info['multiplicity'] != info['spin']:
            raise ValueError('atoms.info has different "multiplicity" and "spin"; give the multiplicity 2S+1 once')
        charge = _charge(info.get('charge', self.default_charge))
        multiplicity = _multiplicity(info.get('multiplicity', info.get('spin', self.default_multiplicity)))
        pbc = np.asarray(atoms.pbc, dtype=bool)
        if pbc.any() and not pbc.all():
            raise ValueError('HyFF evaluates isolated (pbc=False) or fully periodic (pbc=True) systems; '
                             'for a slab use pbc=True with vacuum along the surface normal')
        return charge, multiplicity, bool(pbc.all())

    def check_state(self, atoms, tol=1e-15):
        changes = super().check_state(atoms, tol=tol)
        # ASE compares positions, numbers, cell and pbc; a new charge or multiplicity must also count.
        if self.atoms is not None and self.system_state(atoms)[:2] != self.system_state(self.atoms)[:2]:
            changes.append('charge_or_multiplicity')
        return changes

    def calculate(self, atoms=None, properties=('energy',), system_changes=all_changes):
        super().calculate(atoms, properties, system_changes)
        atoms = self.atoms
        charge, multiplicity, periodic = self.system_state(atoms)
        need_stress = 'stress' in properties
        if need_stress and not periodic:
            raise PropertyNotImplementedError('Stress is only defined for periodic systems (pbc=True)')
        positions, numbers, cell, charge, multiplicity = _structure(
            atoms.positions, atoms.numbers, atoms.cell.array if periodic else None, charge, multiplicity)
        stress = None
        if self.engine == 'eager':
            if need_stress:
                energy, forces, stress = self._ensure_eager().energy_forces_stress(
                    positions, numbers, cell, charge, multiplicity)
            else:
                energy, forces = self._ensure_eager().energy_forces(
                    positions, numbers, cell, charge, multiplicity)
        else:
            energy, forces, stress = self._evaluate_fast(
                positions, numbers, cell, charge, multiplicity, need_stress=need_stress)
        results = dict(energy=float(energy), free_energy=float(energy),
                       forces=np.asarray(forces, dtype=np.float64))
        if stress is not None:
            results['stress'] = np.asarray(stress, dtype=np.float64)
        self.results = results

    def _evaluate_fast(self, positions, numbers, cell, charge, multiplicity, *, need_stress=False):
        key = (numbers.tobytes(), charge, multiplicity, cell is not None)
        if self._fast is None or key != self._fast_key:
            self._build_fast(positions, numbers, cell, charge, multiplicity)
            self._fast_key = key
        elif cell is not None and not np.array_equal(cell, self._fast_cell):
            if self._fast.engine in V15_ENGINES:
                try:
                    self._fast.set_cell(cell)
                    self._fast_cell = cell.copy()
                except (ValueError, NotImplementedError):
                    eager = self._ensure_eager()
                    if need_stress:
                        return eager.energy_forces_stress(positions, numbers, cell, charge, multiplicity)
                    e, f = eager.energy_forces(positions, numbers, cell, charge, multiplicity)
                    return e, f, None
            else:
                self._set_cell(cell)
        if need_stress:
            if self._fast.engine in V15_ENGINES:
                return self._fast.energy_forces_stress(positions)
            # Gen-1 compiled engines do not differentiate the cell; evaluate conservative strain autograd eagerly.
            return self._ensure_eager().energy_forces_stress(positions, numbers, cell, charge, multiplicity)
        energy, forces = self._fast(positions)
        return float(energy.double().sum()), forces.detach().double().cpu().numpy(), None

    def _build_fast(self, positions, numbers, cell, charge, multiplicity):
        import hyff
        from hyff.engines.compiler_budget import CompiledEngineProcessLimitError
        self.close()
        try:
            self._fast = hyff.create_engine(self.model_name, positions, numbers, cell, charge=charge,
                                            multiplicity=multiplicity, weights=self.weights, **self.options)
        except CompiledEngineProcessLimitError as error:
            error.add_note(
                "A process can build at most two compiled HyFF engines, one per system (atoms, "
                "charge, multiplicity, periodicity). To evaluate many different systems, use "
                "HyFFCalculator(..., engine='eager')."
            )
            raise
        self._fast_cell = None if cell is None else cell.copy()

    def _set_cell(self, cell):
        """A new periodic cell for the same Gen-1 system, set in place."""
        import torch
        from hyff.kernels.long_range.backends import lr_kind, set_cell
        made = self._fast._made
        values = torch.from_numpy(np.asarray(cell, dtype=np.float32))
        static = getattr(made['engine'], 'static_batch', None) or {}
        for target in (made['batch']['cell'], static.get('cell')):
            if target is not None:
                target.copy_(values.reshape(target.shape))
        if lr_kind(made['model']) == 'spme':
            set_cell(made['model'], cell)
        self._fast_cell = cell.copy()

    def close(self):
        """Release the compiled engine (it is also released when the calculator is garbage collected)."""
        if self._fast is not None:
            self._fast.close()
            self._fast = self._fast_key = self._fast_cell = None
