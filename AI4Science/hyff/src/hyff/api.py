"""Public Python API: models, engines, molecular dynamics and batched inference."""
from __future__ import annotations

from pathlib import Path

import numpy as np

from hyff.registry import resolve


def _structure(positions, numbers, cell=None, charge=0, multiplicity=1):
    """Checked single-structure inputs: positions (N, 3), numbers (N,), cell (3, 3) or None, charge, 2S+1."""
    if hasattr(positions, 'detach'):
        positions = positions.detach().cpu().numpy()
    if hasattr(numbers, 'detach'):
        numbers = numbers.detach().cpu().numpy()
    x, z = np.asarray(positions), np.asarray(numbers)
    if x.ndim != 2 or x.shape[1:] != (3,) or not len(x) or x.dtype.kind not in 'fiu' or not np.isfinite(x).all():
        raise ValueError(f'positions must be a finite (N, 3) array in Angstrom, got shape {x.shape}')
    if z.shape != (len(x),) or z.dtype.kind not in 'iu':
        raise ValueError(f'numbers must be N = {len(x)} integer atomic numbers, got shape {z.shape} '
                         f'and dtype {z.dtype}')
    if cell is not None:
        if hasattr(cell, 'detach'):
            cell = cell.detach().cpu().numpy()
        c = np.asarray(cell)
        if c.shape != (3, 3) or c.dtype.kind not in 'fiu' or not np.isfinite(c).all():
            raise ValueError(f'cell must be a finite (3, 3) array (rows are lattice vectors) or None, '
                             f'got shape {c.shape}')
        if abs(float(np.linalg.det(c.astype(np.float64)))) <= 0:
            raise ValueError('cell has zero volume; pass a nonsingular (3, 3) cell or None for an isolated system')
        cell = c.astype(np.float64)
    return x.astype(np.float64), z.astype(np.int64), cell, _charge(charge), _multiplicity(multiplicity)


def _charge(value):
    array = np.asarray(value)
    if array.shape != () or array.dtype.kind not in 'fiu' or not np.isfinite(array):
        raise ValueError(f'charge must be a finite number, got {array.tolist()!r}')
    return float(array)


def _multiplicity(value):
    """Spin multiplicity 2S+1 as an int; a non-integer value is an error, never truncated."""
    array = np.asarray(value)
    shown = array.tolist() if array.dtype.kind in 'biufU' else value
    if array.shape != () or array.dtype.kind not in 'fiu' or isinstance(value, bool):
        raise ValueError(f'multiplicity must be an integer 2S+1 >= 1, got {shown!r}')
    number = float(array)
    if not np.isfinite(number) or number != int(number) or number < 1:
        raise ValueError(f'multiplicity must be an integer 2S+1 >= 1, got {shown!r}')
    return int(number)


class Model:
    """A HyFF model with its weights, evaluated eagerly (CPU or CUDA).

    Use :func:`hyff.load` to create one. ``energy_forces`` is the simple
    single-structure call; :meth:`create_engine` builds the fast engine for
    repeated evaluations of one system (CUDA only).
    """

    def __init__(self, selection, device='cuda', skin=1.5, adapter=None):
        from hyff.engines.dispatch import Potential
        self.name = selection.name
        self.weights = selection.weights
        self.sha256 = selection.sha256
        self.engine = selection.engine
        self.options = dict(selection.options)
        self.device = str(device)
        self.adapter = None if adapter is None else str(adapter)
        self._potential = Potential(self.weights, device=self.device, skin=skin,
                                    long_range=self.options.get('long_range', 'auto'),
                                    adapter=adapter, base_sha256=self.sha256)

    @property
    def cutoff(self):
        return float(self._potential.model.cutoff)

    def energy_forces(self, positions, numbers, cell=None, charge=0, multiplicity=1):
        """Energy (eV) and forces (eV/A) of one structure.

        ``positions`` is (N, 3) in Angstrom, ``numbers`` the atomic numbers,
        ``cell`` an optional (3, 3) periodic box in Angstrom (rows are lattice
        vectors), ``charge`` the total charge and ``multiplicity`` 2S+1.
        """
        energy, forces = self._potential(*_structure(positions, numbers, cell, charge, multiplicity))
        return float(energy.sum()), forces.cpu().numpy()

    def energy_forces_stress(self, positions, numbers, cell, charge=0, multiplicity=1, *, voigt=True):
        """Energy (eV), forces (eV/A) and stress (eV/A^3) of one periodic structure.

        Convention: ``sigma = +(1/V) dE/depsilon`` (ASE sign convention; virial ``W = -V * sigma``).
        Returns ``(energy_eV, forces_eV_A, stress_eV_A3)`` where stress is Voigt ``(6,)``
        ``[xx, yy, zz, yz, xz, xy]`` when ``voigt=True`` (default) or symmetric ``(3, 3)``
        when ``voigt=False``.
        """
        if cell is None:
            raise ValueError('energy_forces_stress requires a periodic (3, 3) cell')
        energy, forces, stress = self._potential.energy_forces_stress(
            *_structure(positions, numbers, cell, charge, multiplicity),
            return_tensor_stress=not voigt,
        )
        return float(energy.sum()), forces.cpu().numpy(), stress[0].double().cpu().numpy()

    def create_engine(self, positions, numbers, cell=None, **options):
        """Fast fixed-topology engine for this model and one system; see :func:`hyff.create_engine`."""
        if self.adapter is not None:
            raise ValueError(
                'Cannot build a compiled engine directly from an unmerged LoRA adapter; '
                'merge it first with hyff.merge_lora(adapter, output) and load weights=output'
            )
        return create_engine(self.name or self.weights, positions, numbers, cell,
                             weights=self.weights, **options)

    def __repr__(self):
        return f'Model(name={self.name!r}, engine={self.engine!r}, device={self.device!r})'


def load(model=None, *, weights=None, adapter=None, device='cuda', skin=1.5, long_range=None):
    """Load a model by name (presto..largo, mat-flash, mat-pro, mol-flash, mol-pro) or from a checkpoint.

    A named model's weights are downloaded into the cache directory on first
    use (see ``hyff models``). ``weights`` selects an explicit checkpoint: a
    ``.safetensors`` file with its sibling ``.json``, a sharded
    ``.safetensors.index.json`` or a directory holding one. A path may also be
    given as ``model``. ``adapter`` optionally applies and merges a saved LoRA
    adapter directory in memory on load. Without a model name the model is
    identified from ``weights`` (or ``adapter``); with none, presto is loaded.
    ``long_range`` (largo only): 'auto' (default) evaluates the latent-charge
    term as the periodic SPME sum when a cell is given and as the isolated sum
    otherwise; 'native' always uses the isolated sum.
    """
    if model is None and weights is None:
        if adapter is not None:
            from hyff.lora import read_adapter_config
            _, cfg = read_adapter_config(adapter)
            model = cfg['base'].get('model')
            if model is None:
                raise ValueError(
                    'Adapter has no named base model in adapter.json; pass weights=... pointing to the base checkpoint'
                )
        else:
            model = 'presto'
    return Model(resolve(model, weights, long_range=long_range), device=device, skin=skin, adapter=adapter)


class Engine:
    """Energy/force/stress engine for one system with a fixed atom list (CUDA).

    ``engine(positions)`` returns ``(energy, forces)`` as CUDA tensors and
    reuses captured graphs and neighbour lists between calls; use
    ``energy_forces`` or ``energy_forces_stress`` for Python/NumPy outputs.
    Close it (or use it as a context manager) to release the captured graphs.
    """

    def __init__(self, made, selection):
        self._made = made
        self.model = selection.name
        self.engine = selection.engine
        self.options = dict(selection.options)
        self.sha256 = selection.sha256
        self.metadata = dict(model=self.model, engine=self.engine, checkpoint_sha256=self.sha256,
                             **self.options)

    @property
    def batch(self):
        return self._made['batch']

    def __call__(self, positions):
        import torch
        batch = self._made['batch']
        batch['positions'] = torch.as_tensor(positions, dtype=torch.float32, device=batch['positions'].device)
        return self._made['engine'](batch)

    def set_cell(self, cell):
        """Update the periodic cell in place when supported by the underlying fast engine."""
        eng = self._made['engine']
        if hasattr(eng, 'set_cell'):
            eng.set_cell(cell)
            if 'cell' in self._made['batch']:
                import torch
                values = torch.as_tensor(np.asarray(cell, dtype=np.float32), device=self._made['batch']['cell'].device)
                self._made['batch']['cell'].copy_(values.reshape(self._made['batch']['cell'].shape))
            return
        raise NotImplementedError(f'Engine {self.engine!r} does not implement in-place set_cell')

    def eval_gpu(self, positions, cell=None, *, strain=False):
        """Zero-CPU-roundtrip GPU evaluation returning (energy_1_f64, forces_N3_f32, stress_6_f64_or_None)."""
        eng = self._made['engine']
        if hasattr(eng, 'eval_gpu'):
            return eng.eval_gpu(positions, cell=cell, strain=strain)
        if strain:
            raise NotImplementedError(f'Engine {self.engine!r} does not implement GPU strain evaluation')
        if cell is not None:
            self.set_cell(cell)
        e, f = self(positions)
        return e.double().reshape(1), f, None

    def energy_forces(self, positions):
        energy, forces = self(positions)
        return float(energy.sum()), forces.detach().cpu().numpy()

    def energy_forces_stress(self, positions, cell=None, *, voigt=True):
        """Energy (eV), forces (eV/A) and stress (eV/A^3) for the bound periodic system."""
        from hyff.graph import energy_forces_stress as graph_efs, voigt_to_tensor
        batch = self._made['batch']
        if 'cell' not in batch:
            raise ValueError('energy_forces_stress requires a periodic cell')
        eng = self._made['engine']
        if hasattr(eng, 'energy_forces_stress'):
            e, f, s = eng.energy_forces_stress(positions, cell=cell)
            s_np = s.detach().double().cpu().numpy()
            if not voigt:
                s_np = voigt_to_tensor(s_np)
            return float(e.sum()), f.detach().cpu().numpy(), s_np
        import torch
        pos = torch.as_tensor(positions, dtype=torch.float32, device=batch['positions'].device)
        eval_batch = {**batch, 'positions': pos}
        if cell is not None:
            eval_batch['cell'] = torch.as_tensor(
                np.asarray(cell, dtype=np.float32).reshape(1, 3, 3), device=pos.device,
            )
        e, f, s = graph_efs(self._made['model'], eval_batch, return_tensor_stress=not voigt)
        return float(e.detach().sum()), f.detach().cpu().numpy(), s[0].detach().double().cpu().numpy()

    def stress(self, positions, *, voigt=True):
        """Stress (eV/A^3, ASE sign ``+(1/V) dE/depsilon``) for the bound periodic system."""
        return self.energy_forces_stress(positions, voigt=voigt)[2]

    def close(self):
        engine = self._made.get('engine')
        if engine is not None and hasattr(engine, 'close'):
            engine.close()

    def __enter__(self):
        return self

    def __exit__(self, *exc):
        self.close()


def create_engine(model, positions, numbers, cell=None, *, charge=0, multiplicity=1, weights=None,
                  engine=None, precision=None, statistics=None, skin=1.5, reserve=1.5,
                  edge_reserve=None, long_range=None, conservation=None, capacity_policy=None,
                  expert_storage_alias=None, capture_branch_policy='first', debug=False):
    """Create the fast energy/force engine of a model for one system.

    Without options every model uses its fastest validated settings: native
    engines for presto, vivace and moderato, captured engines for andante and
    largo (edge reserve 1.05; largo with tf32x3 products, fp64 statistics and
    long range: SPME with a cell, dense/tree without). ``engine='reference'``
    selects the plain PyTorch model. Positions are in Angstrom; ``cell`` is a
    (3, 3) box or None.
    """
    from hyff.engines.dispatch import create_engine as build
    positions, numbers, cell, charge, multiplicity = _structure(positions, numbers, cell, charge, multiplicity)
    selection = resolve(model, weights, engine=engine, precision=precision, statistics=statistics,
                        edge_reserve=edge_reserve, long_range=long_range, conservation=conservation,
                        capacity_policy=capacity_policy)
    options = selection.options
    made = build(selection.engine, selection.weights, positions.astype(np.float32), numbers, cell,
                 total_charge=charge, multiplicity=multiplicity, skin=skin, reserve=reserve,
                 precision=options['precision'], statistics=options['statistics'],
                 edge_reserve=options.get('edge_reserve'), expert_storage_alias=expert_storage_alias,
                 capacity_policy=options.get('capacity_policy'), long_range=options.get('long_range'),
                 conservation=options.get('conservation'), capture_branch_policy=capture_branch_policy)
    result = Engine(made, selection)
    if debug:
        result.metadata['debug'] = made.get('metadata', {})
    return result


class Simulation:
    """Constrained NVE/NVT/NPT molecular dynamics on a prepared system NPZ.

    ``tau_ps=0`` runs NVE; ``pressure_bar`` adds a Monte Carlo barostat
    (NPT). Output (``result.json``, ``final_state.npz``, trajectory frames)
    goes to ``output``. ``gpus>1`` enables experimental multi-GPU largo MD
    with the automatic card policy. Other keyword options are those of
    :class:`hyff.md.simulation.RunConfig`.
    """

    def __init__(self, system, model=None, *, steps=10000, timestep_fs=1.0, temperature_K=300.0,
                 tau_ps=0.5, output='hyff_md', weights=None, gpus=1, **options):
        import dataclasses
        from hyff.md.simulation import RunConfig
        if model is None and weights is None:
            model = 'presto'
        known = {f.name for f in dataclasses.fields(RunConfig)} - {'system', 'extra'}
        unknown = sorted(set(options) - known)
        if unknown:
            raise ValueError(f'Unknown Simulation option {unknown[0]!r}; options are: {", ".join(sorted(known))}')
        self.config = RunConfig(system=str(system), model=model, weights=None if weights is None else str(weights),
                                steps=steps, timestep_fs=timestep_fs, temperature_K=temperature_K,
                                tau_ps=tau_ps, output=str(output), gpus=gpus, **options)
        self._run = None
        self.result = None

    @property
    def output(self):
        return Path(self.config.output)

    def run(self):
        """Run the simulation and return the result dictionary (also written to result.json)."""
        cfg = self.config
        if cfg.route != 'native':
            self.result = self._run_multigpu()
            return self.result
        from hyff.md.simulation import MDRun
        self._run = run = MDRun(cfg)
        try:
            run.setup()
            self.result = run.run()
        except BaseException as error:
            try:
                run.result.update(status='failed', error_type=type(error).__name__)
                run.save()
            except BaseException:
                pass
            raise
        finally:
            run.close()
        return self.result

    def _run_multigpu(self):
        # The automatic card policy runs first in this process; when it selects
        # several GPUs, the run continues under torchrun in child processes.
        import json
        import subprocess
        from hyff.multigpu.launcher import run_md
        result = run_md(self.config)
        if result.get('status') != 'launch_required':
            return result
        subprocess.run(result['argv'], check=True)
        return json.loads((self.output / 'result.json').read_text())

    def close(self):
        if self._run is not None:
            self._run.close()

    def __enter__(self):
        return self

    def __exit__(self, *exc):
        self.close()


def _predict_batch_v15(selection, positions, numbers, offsets, charge, multiplicity, *,
                       device='cuda', mode='energy_forces', atom_capacity=0, graph_capacity=0, **ignored):
    import time
    import torch
    from hyff.graph import energy_forces, radius_edges
    from hyff.weights import load_model
    pos = np.asarray(positions, dtype=np.float32)
    z = np.asarray(numbers, dtype=np.int64)
    off = np.asarray(offsets, dtype=np.int64)
    q = np.asarray(charge, dtype=np.float32).reshape(-1)
    mult = np.asarray(multiplicity, dtype=np.int64).reshape(-1)
    m = len(off) - 1
    if m < 1 or off[0] != 0 or off[-1] != len(pos):
        raise ValueError('offsets must start at 0, have length M+1 >= 2, and end at len(positions)')
    sizes = np.diff(off)
    model, _ = load_model(selection.weights, device)
    model.eval()
    max_atoms = int(atom_capacity) if atom_capacity and atom_capacity > 0 else (2048 if selection.engine == 'v15_pro' else 8192)
    max_graphs = int(graph_capacity) if graph_capacity and graph_capacity > 0 else (64 if selection.engine == 'v15_pro' else 512)
    energies = np.empty(m, dtype=np.float64)
    forces = np.empty_like(pos, dtype=np.float32) if mode == 'energy_forces' else None
    t0 = time.perf_counter()
    start = 0
    while start < m:
        end = start
        atom_count = 0
        while end < m and (end - start) < max_graphs:
            next_atoms = int(sizes[end])
            if end > start and atom_count + next_atoms > max_atoms:
                break
            atom_count += next_atoms
            end += 1
        a0, a1 = int(off[start]), int(off[end])
        sub_sizes = sizes[start:end]
        ptr = np.concatenate(([0], np.cumsum(sub_sizes)))
        batch = dict(
            positions=torch.as_tensor(pos[a0:a1], dtype=torch.float32, device=device),
            atomic_numbers=torch.as_tensor(z[a0:a1], dtype=torch.int64, device=device),
            batch=torch.repeat_interleave(
                torch.arange(end - start, device=device, dtype=torch.int64),
                torch.as_tensor(sub_sizes, device=device, dtype=torch.int64),
            ),
            ptr=torch.as_tensor(ptr, dtype=torch.int64, device=device),
            n_atoms=torch.as_tensor(sub_sizes, dtype=torch.float32, device=device),
            total_charge=torch.as_tensor(q[start:end], dtype=torch.float32, device=device),
            multiplicity=torch.as_tensor(mult[start:end], dtype=torch.int64, device=device),
        )
        edges = radius_edges(batch, float(model.cutoff))
        if mode == 'energy_forces':
            e, f = energy_forces(model, batch, edges)
            energies[start:end] = e.detach().double().cpu().numpy()
            forces[a0:a1] = f.detach().float().cpu().numpy()
        else:
            with torch.no_grad():
                e = model.energy(batch, edges)
            energies[start:end] = e.detach().double().cpu().numpy()
        start = end
    if str(device).startswith('cuda') and torch.cuda.is_available():
        torch.cuda.synchronize()
    elapsed = time.perf_counter() - t0
    return dict(
        energies=energies,
        forces=forces,
        offsets=off,
        metadata=dict(
            model=selection.name,
            checkpoint_sha256=selection.sha256,
            route='v15_batched',
            mode=mode,
            molecules=int(m),
            atoms=int(len(pos)),
            prediction_host_seconds=float(elapsed),
        ),
    )


def predict_batch(model, positions, numbers, offsets, charge=None, multiplicity=None, *, weights=None,
                  device='cuda', **options):
    """Energies and forces of many nonperiodic molecules in one flat collection.

    ``positions`` (N, 3) and ``numbers`` (N,) concatenate all molecules;
    ``offsets`` (M+1,) marks their boundaries; ``charge`` and ``multiplicity``
    are per molecule (default 0 and 1). Returns a dict with ``energies`` (M,)
    in eV and ``forces`` (N, 3) in eV/A. Options: ``route`` (native, reference),
    ``mode`` (energy, energy_forces), capacities and ``precision``/``statistics``.
    """
    import inspect
    from hyff.batch.collection import CollectionPotential, predict_collection
    from hyff.registry import V15_ENGINES
    if 'cell' in options:
        raise ValueError('predict_batch evaluates isolated (nonperiodic) molecules; for a periodic system use '
                         'hyff.load(...).energy_forces or hyff.create_engine with cell=')
    allowed = set(inspect.signature(CollectionPotential.__init__).parameters) - {'self', 'model', 'tier', 'device'}
    unknown = sorted(set(options) - allowed)
    if unknown:
        raise ValueError(f'Unknown predict_batch option {unknown[0]!r}; options are: {", ".join(sorted(allowed))}')
    selection = resolve(model, weights)
    count = len(np.asarray(offsets)) - 1
    charge = np.zeros(count, np.float32) if charge is None else charge
    multiplicity = np.ones(count, np.int64) if multiplicity is None else multiplicity
    if selection.engine in V15_ENGINES or (selection.name is None and weights is not None):
        return _predict_batch_v15(selection, positions, numbers, offsets, charge, multiplicity,
                                  device=device, **options)
    if selection.name is None:
        raise ValueError('Batched inference needs one of the named model architectures')
    result = predict_collection(selection.weights, positions, numbers, offsets, charge, multiplicity,
                                tier=selection.name, device=device, **options)
    result['metadata'] = dict(result['metadata'], model=selection.name, checkpoint_sha256=selection.sha256)
    return result
