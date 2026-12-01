"""Shared velocity-Verlet state and per-step conservation ledger.

Positions are in Å, velocities in Å/fs, masses in amu and energies in eV.
"""
from contextlib import contextmanager
from pathlib import Path
from threading import RLock
import math
import time
import warnings

import numpy as np
import torch

from hyff.md.units import KB_EV_K

MASS_VELOCITY_TO_EV = 103.642696562


_MATMUL_POLICY_LOCK = RLock()


@contextmanager
def matmul_policy(precision):
    """Scope eager preparation and graph capture to the bound engine's cuBLAS arithmetic."""
    with _MATMUL_POLICY_LOCK:
        previous = torch.get_float32_matmul_precision()
        if previous != precision:
            torch.set_float32_matmul_precision(precision)
        try:
            yield
        finally:
            if previous != precision:
                torch.set_float32_matmul_precision(previous)


def initial_velocity(atoms, temperature_K, seed, initial_velocities=None):
    from ase import units
    n = len(atoms)
    masses = np.asarray(atoms.get_masses(), dtype=np.float64)[:, None]
    if not np.isfinite(masses).all() or (masses <= 0).any():
        raise ValueError("Each atom needs a finite positive mass")
    if initial_velocities is not None:
        v = np.asarray(initial_velocities, dtype=np.float64)
    elif temperature_K is None and atoms.has("momenta"):
        v = atoms.get_velocities() * units.fs
    else:
        temperature = 300. if temperature_K is None else float(temperature_K)
        if not math.isfinite(temperature) or temperature < 0:
            raise ValueError("Initial temperature must be finite and nonnegative")
        v = np.random.default_rng(seed).standard_normal((n, 3)) * np.sqrt(
            KB_EV_K * temperature / (masses * MASS_VELOCITY_TO_EV))
        if n > 1:
            v -= (masses*v).sum(0) / masses.sum()
        kinetic = .5 * MASS_VELOCITY_TO_EV * (masses*v*v).sum()
        if kinetic > 0:
            v *= math.sqrt(max(3, 3*n - 3) * KB_EV_K * temperature / (2.*kinetic))
    if v.shape != (n, 3) or not np.isfinite(v).all():
        raise ValueError("Velocities must be finite with shape (atoms, 3) in Å/fs")
    return np.ascontiguousarray(v)


def verlet_step(position, velocity, force, inverse_mass, timestep_fs, *, drift):
    velocity = velocity + (.5 * timestep_fs / MASS_VELOCITY_TO_EV) * force.double() * inverse_mass
    return (position + timestep_fs * velocity if drift else position), velocity


def observables(energy, force, velocity, mass):
    kinetic = .5 * MASS_VELOCITY_TO_EV * (mass * velocity.square()).sum()
    temperature = 2. * kinetic / (max(3, 3 * len(velocity) - 3) * KB_EV_K)
    return torch.stack((energy.double().reshape(()), kinetic, force.abs().max().double(), temperature))


def conservation(values, timestep_fs, atoms):
    energy, kinetic, forces, temperature = values.T
    total = ((energy-energy[0]) + (kinetic-kinetic[0])) * (1000. / atoms)
    t = np.arange(len(values), dtype=np.float64) * (timestep_fs / 1000.)
    centered = t - t.mean()
    slope = float(np.dot(centered, total-total.mean()) / np.dot(centered, centered)) if len(t) > 1 else 0.
    return dict(drift_meV_atom_ps=slope, max_excursion_meV_atom=float(abs(total).max()),
                detrended_std_meV_atom=float((total - slope*t).std()),
                temperature_range_K=[float(temperature.min()), float(temperature.max())],
                peak_force_eV_A=float(forces.max()), duration_ps=float(t[-1]),
                finite=bool(np.isfinite(values).all()),
                runaway=bool((temperature > 10.*max(1., temperature[0])).any()))


def write_trace(path, values, pos, vel, force):
    temp = path.with_suffix(path.suffix + ".tmp")
    with temp.open("wb") as out:
        np.savez(out, E_eV=values[:, 0], K_eV=values[:, 1], max_abs_F_eV_A=values[:, 2],
                 T_K=values[:, 3], p_final=pos, v_final=vel, f_final=force)
    temp.replace(path)


def _write_coordinate_frames(writer, atoms, frames, first, stop, fs):
    """Flush the sampled frame interval [first, stop) from a device ring in chronological order."""
    capacity = len(frames)
    while first < stop:
        slot = first % capacity
        count = min(stop - first, capacity - slot)
        for position, velocity in frames[slot:slot + count].cpu().numpy():
            atoms.set_positions(position)
            atoms.set_velocities(velocity / fs)
            writer.write(atoms)
        first += count


def integrate(engine, steps, timestep_fs, trajectory=None, temperature_K=None,
              initial_velocities=None, seed=20261121, sample_every=0, *, fence_steps=False, progress=None):
    """Advance a fixed composition and cell using device-controlled neighbor rebuilding."""
    from ase import units
    from ase.io.trajectory import Trajectory
    from .fast_phases import VerletPhases
    if type(steps) is not int or steps < 1 or not math.isfinite(timestep_fs) or timestep_fs <= 0:
        raise ValueError("Positive step count and finite positive timestep required")
    if type(sample_every) is not int or sample_every < 0:
        raise ValueError("sample_every must be a nonnegative integer")
    if engine.closed:
        raise RuntimeError("Engine is closed")
    atoms = engine.atoms
    if atoms.constraints:
        raise ValueError("The fixed-cell velocity-Verlet engine requires unconstrained atoms")
    device = engine.device
    v = initial_velocity(atoms, temperature_K, seed, initial_velocities)
    pos = torch.as_tensor(atoms.positions, device=device, dtype=torch.float64).clone()
    vel = torch.as_tensor(v, device=device, dtype=torch.float64)
    mass = torch.as_tensor(atoms.get_masses(), device=device, dtype=torch.float64)[:, None]
    e, f = engine.energy_forces(pos)
    path = Path(trajectory) if trajectory is not None else None
    if path is not None:
        path.parent.mkdir(parents=True, exist_ok=True)
    frame_every = (sample_every or 1) if path is not None and path.suffix != ".npz" else 0
    chunk_size = 1 if fence_steps else min(512, steps)
    state = VerletPhases(engine, pos, vel, torch.as_tensor(e, device=device, dtype=torch.float64),
                         f, mass, timestep_fs, steps, frame_every=frame_every, chunk_size=chunk_size)
    writer = None
    completed = rebuilds = recaptures = 0
    wall = 0.
    status = None
    fenced = []
    try:
        state.prepare()
        if path is not None and path.suffix != ".npz":
            writer = Trajectory(str(path), "w", atoms)
            atoms.set_velocities(v / units.fs)
            writer.write(atoms)
        torch.cuda.reset_peak_memory_stats(device)
        while completed < steps:
            chunk = min(steps - completed, chunk_size)
            start = time.perf_counter()
            ledger = state.advance(chunk)
            elapsed = time.perf_counter() - start
            wall += elapsed
            if fence_steps:
                fenced.append((ledger[11], elapsed * 1000.))
            previous = completed
            completed += ledger[1]
            rebuilds += ledger[11]
            if writer is not None and ledger[1]:
                _write_coordinate_frames(writer, atoms, state.frames, previous // frame_every,
                                         completed // frame_every, units.fs)
            if progress is not None and ledger[1]:
                progress(completed, state.history[completed].cpu().tolist(), rebuilds)
            if ledger[4] or ledger[1] != chunk:
                recover = getattr(engine.neighbors, "recover_capacity", None)
                if recover is not None and ledger[4] in (2,4):
                    start = time.perf_counter()
                    if recover(state.coordinates):
                        state.close()
                        state.prepare()
                        wall += time.perf_counter()-start
                        recaptures += 1
                        continue
                status = ledger
                break
        history = state.history[:completed+1].cpu().numpy()
        final_p, final_v, final_f = (t.detach().cpu().numpy().copy() for t in (pos, vel, state.force))
        atoms.set_positions(final_p)
        atoms.set_velocities(final_v / units.fs)
        if writer is not None and completed % frame_every:
            writer.write(atoms)
        if path is not None and writer is None:
            write_trace(path, history, final_p, final_v, final_f)
        metrics = conservation(history, timestep_fs, len(atoms))
        ordinary = [ms for count, ms in fenced if count == 0]
        rebuild = [ms for count, ms in fenced if count]
        return dict(status="ok" if status is None else "rejected", steps_done=completed,
                    requested_steps=steps, stop_ledger=status, rebuilds=rebuilds, capacity_recaptures=recaptures,
                    wall_ms_step=1000.*wall/completed if completed else None,
                    ordinary_median_ms=float(np.median(ordinary)) if ordinary else None,
                    rebuild_median_ms=float(np.median(rebuild)) if rebuild else None,
                    fenced_steps_ms=fenced,
                    peak_reserved_bytes=torch.cuda.max_memory_reserved(device),
                    terminal_E_eV=float(history[-1, 0]), weights_sha256=engine.weights_sha256,
                    **metrics)
    finally:
        state.close()
        if writer is not None:
            writer.close()
        # A rejected trial can have rebuilt the neighbor reference. Rebind at the committed position.
        if status is not None:
            with torch.no_grad():
                engine.neighbors.rebuild(pos.float())
                engine.neighbors.select(pos.float())
                engine.neighbors.check()


class FixedCellEngine:
    """Shared E/F/S interface, strain convention, CUDA-graphed single-step runner and MD entry point."""
    def _positions(self, positions):
        if self.closed:
            raise RuntimeError('The fixed-cell engine is closed')
        pos = torch.as_tensor(positions, dtype=torch.float32, device=self.device).detach().contiguous()
        n = getattr(self, 'n_atoms', None)
        if n is None:
            n = len(self.atoms)
        if pos.shape != (n, 3) or not bool(torch.isfinite(pos).all()):
            raise ValueError('Expected finite Cartesian positions with the bound (N, 3) shape')
        return pos

    def _positions_unchecked(self, positions):
        if self.closed:
            raise RuntimeError('The fixed-cell engine is closed')
        pos = torch.as_tensor(positions, dtype=torch.float32, device=self.device).detach().contiguous()
        n = getattr(self, 'n_atoms', None)
        if n is None:
            n = len(self.atoms)
        if pos.shape != (n, 3):
            raise ValueError('Expected finite Cartesian positions with the bound (N, 3) shape')
        return pos

    def _reset_single_graphs(self):
        sg = getattr(self, '_sg', None)
        if sg is not None:
            for g in sg['graphs'].values():
                if g is not None:
                    g.reset()
            sg['graphs'].clear()
            sg['warmups'].clear()
            self._sg = None

    def _ensure_sg_state(self, n):
        sg = getattr(self, '_sg', None)
        if sg is None:
            sg = dict(
                pool=torch.cuda.graph_pool_handle(),
                pos=torch.empty((n, 3), dtype=torch.float32, device=self.device),
                e=torch.empty((), dtype=torch.float64, device=self.device),
                f=torch.empty((n, 3), dtype=torch.float32, device=self.device),
                s=torch.empty((6,), dtype=torch.float64, device=self.device) if self.cell is not None else None,
                bad=torch.zeros((), dtype=torch.int32, device=self.device),
                graphs={},
                warmups={},
            )
            self._sg = sg
        return sg

    @torch.enable_grad()
    def _evaluate(self, positions, *, strain=False):
        pos = positions.detach().requires_grad_(True)
        coord, cell = pos, self.cell
        if strain:
            eps = pos.new_zeros((3, 3), requires_grad=True)
            deformation = .5 * (eps + eps.T)
            coord = pos + (pos[:, :, None] * deformation).sum(1)
            cell = cell + (cell[:, :, None] * deformation).sum(1)
        with matmul_policy(self.matmul_precision):
            energy = self._energy(coord, cell)
            derivatives = torch.autograd.grad(energy, (pos, eps) if strain else (pos,))
        stress = None
        if strain:
            d = derivatives[1]
            c = self.cell.double()
            volume = (
                c[0, 0] * (c[1, 1] * c[2, 2] - c[1, 2] * c[2, 1])
                - c[0, 1] * (c[1, 0] * c[2, 2] - c[1, 2] * c[2, 0])
                + c[0, 2] * (c[1, 0] * c[2, 1] - c[1, 1] * c[2, 0])
            ).abs()
            stress = torch.stack((d[0, 0], d[1, 1], d[2, 2], d[1, 2], d[0, 2], d[0, 1])).double() / volume
        return energy.detach().clone(), -derivatives[0].detach(), stress

    def _eval_eager_gpu(self, pos, strain):
        if not bool(torch.isfinite(pos).all()):
            raise ValueError('Expected finite Cartesian positions with the bound (N, 3) shape')
        nl = self.neighbors
        if bool(nl.needs_rebuild(pos)):
            nl.rebuild(pos)
        nl.select(pos)
        if bool(nl.status[0]):
            recover = getattr(nl, "recover_capacity", None)
            if recover is not None and recover(pos):
                if self.cell is not None:
                    self.cell = nl.cell
                self._reset_single_graphs()
            else:
                nl.check()
        torch.compiler.cudagraph_mark_step_begin()
        energy, forces, stress = self._evaluate(pos, strain=strain)
        tensors = (energy, forces, stress) if stress is not None else (energy, forces)
        if not all(bool(torch.isfinite(t).all()) for t in tensors):
            raise FloatingPointError('Nonfinite H20 energy, force or stress')
        return energy.double().reshape(()), forces, stress

    def _capture_single_graph(self, sg, pos, strain):
        nl = self.neighbors
        cg_pos, cg_e, cg_f, cg_s, cg_bad = sg['pos'], sg['e'], sg['f'], sg['s'], sg['bad']
        cg_pos.copy_(pos)
        stream = torch.cuda.Stream(device=self.device)
        stream.wait_stream(torch.cuda.current_stream(self.device))
        with torch.cuda.stream(stream):
            # One warmup on the capture stream settles stream-local allocator blocks and cuBLAS workspaces.
            nl.select(cg_pos)
            self._evaluate(cg_pos, strain=strain)
        torch.cuda.current_stream(self.device).wait_stream(stream)
        torch.cuda.synchronize(self.device)
        graph = torch.cuda.CUDAGraph()
        with warnings.catch_warnings():
            warnings.filterwarnings('ignore', message='DEBUG: TORCH_CUDAGRAPHS_DEBUG_PATH')
            with torch.cuda.graph(graph, pool=sg['pool'], stream=stream):
                nl.select(cg_pos)
                energy, forces, stress = self._evaluate(cg_pos, strain=strain)
                cg_e.copy_(energy.double().reshape(()))
                cg_f.copy_(forces)
                bad = (nl.status[0] != 0) | (~torch.isfinite(energy)) | (~torch.isfinite(forces).all())
                if strain:
                    cg_s.copy_(stress)
                    bad = bad | (~torch.isfinite(stress).all())
                cg_bad.copy_(bad.to(torch.int32))
        torch.cuda.current_stream(self.device).wait_stream(stream)
        return graph

    def _maybe_update_cell(self, cell):
        if cell is None:
            return
        if self.cell is None:
            raise ValueError('Cannot supply a periodic cell to a non-periodic engine')
        if isinstance(cell, torch.Tensor) and cell.device == self.device:
            gpu_setter = getattr(self, 'set_cell_gpu', None)
            if gpu_setter is not None:
                gpu_setter(cell)
                return
            cell_np = cell.detach().double().cpu().numpy().reshape(3, 3)
        elif isinstance(cell, torch.Tensor):
            cell_np = cell.detach().double().cpu().numpy().reshape(3, 3)
        else:
            cell_np = np.asarray(cell, dtype=np.float64).reshape(3, 3)
        if self.cell_host is None or not np.array_equal(cell_np, self.cell_host):
            setter = getattr(self, 'set_cell', None)
            if setter is None:
                raise ValueError('Rebind the engine to change its fixed periodic cell')
            setter(cell_np)

    def _validate_deferred_cell(self):
        nl = self.neighbors
        if getattr(nl, '_updater_cell_stale', False) and getattr(nl, '_pending_cell_np', None) is None:
            cell_np = self.cell.detach().double().cpu().numpy().reshape(3, 3)
            self.set_cell(cell_np)

    def eval_gpu(self, positions, cell=None, *, strain=False):
        """Evaluate (energy_f64_scalar, forces_f32, stress_voigt_f64_or_None) on GPU using captured graphs."""
        if strain and self.cell is None:
            raise ValueError('Stress requires a periodic cell')
        self._maybe_update_cell(cell)
        pos = self._positions_unchecked(positions)
        key = bool(strain)
        sg = self._ensure_sg_state(len(pos))
        graph = sg['graphs'].get(key)
        nl = self.neighbors
        if graph is not None:
            cg_pos = sg['pos']
            cg_pos.copy_(pos)
            step_ok = getattr(nl, 'step_ok', None)
            if step_ok is not None:
                ok = step_ok(cg_pos)
                tol_fn = getattr(self, '_cell_tolerance_ok_gpu', None)
                if tol_fn is not None and getattr(nl, '_cell_dirty', False):
                    tol_ok = tol_fn()
                    if tol_ok is not None:
                        ok = ok & tol_ok
                if not bool(ok):
                    if not bool(torch.isfinite(cg_pos).all()):
                        raise ValueError('Expected finite Cartesian positions with the bound (N, 3) shape')
                    self._validate_deferred_cell()
                    if bool(nl.needs_rebuild(cg_pos)):
                        nl.rebuild(cg_pos)
            else:
                self._validate_deferred_cell()
                if not bool(torch.isfinite(cg_pos).all()):
                    raise ValueError('Expected finite Cartesian positions with the bound (N, 3) shape')
                if bool(nl.needs_rebuild(cg_pos)):
                    nl.rebuild(cg_pos)
            graph.replay()
            if bool(sg['bad'].item()):
                if bool(nl.status[0]):
                    recover = getattr(nl, 'recover_capacity', None)
                    if recover is not None and recover(cg_pos):
                        pos_saved = cg_pos.clone()
                        if self.cell is not None:
                            self.cell = nl.cell
                        self._reset_single_graphs()
                        return self._eval_eager_gpu(pos_saved, key)
                    nl.check()
                raise FloatingPointError('Nonfinite H20 energy, force or stress')
            return sg['e'].clone(), sg['f'].clone(), (sg['s'].clone() if key else None)
        self._validate_deferred_cell()
        energy, forces, stress = self._eval_eager_gpu(pos, key)
        sg = self._ensure_sg_state(len(pos))
        warmups = sg['warmups'].get(key, 0) + 1
        sg['warmups'][key] = warmups
        if warmups >= 2 and self.device.type == 'cuda' and not torch.cuda.is_current_stream_capturing():
            sg['graphs'][key] = self._capture_single_graph(sg, pos, key)
        return energy, forces, stress

    def _single(self, positions, strain):
        energy, forces, stress = self.eval_gpu(positions, strain=strain)
        return energy.item(), forces, stress

    def energy_forces(self, positions):
        energy, force, _ = self._single(positions, False)
        return energy, force

    def energy_forces_stress(self, positions, cell=None):
        energy, forces, stress = self.eval_gpu(positions, cell=cell, strain=self.cell is not None)
        return energy.item(), forces, stress

    def stress(self, positions):
        if self.cell is None:
            raise ValueError('Stress requires a periodic cell')
        return self._single(positions, True)[2]

    def run(self, *, steps, timestep_fs=0.5, trajectory=None, temperature_K=None,
            initial_velocities=None, seed=20261121, sample_every=0):
        return integrate(self, steps, timestep_fs, trajectory, temperature_K, initial_velocities, seed, sample_every)

