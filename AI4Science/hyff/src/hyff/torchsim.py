"""TorchSim ModelInterface adapter for HyFF v1.5 and Gen-1 models.

Implements the ``torch_sim.models.interface.ModelInterface`` contract for high-speed GPU
molecular dynamics, variable-cell relaxation, and batched screening with TorchSim::

    import torch_sim as ts
    from hyff.torchsim import HyFFTorchSimModel

    model = HyFFTorchSimModel("mat-pro", device="cuda")
    results = model(sim_state)
    # results["energy"]: (n_systems,) eV
    # results["forces"]: (n_atoms, 3) eV/A
    # results["stress"]: (n_systems, 3, 3) eV/A^3 (ASE sign +(1/V) dE/depsilon)

On CUDA with ``engine="auto"`` (default):
  - Single-system MD and relaxation (``n_systems == 1``, including NPT and ``FrechetCellFilter``)
    automatically promote to the compiled CUDA-graphed HyFF engine with zero CPU-GPU round-trips
    and in-place dynamic cell updates.
  - Multi-system batches (``n_systems > 1``) and one-shot calls use fused Triton/Tensor-Core
    batched kernels (for Pro models) and Verlet-cached GPU neighbor lists without compile overhead.

``torch_sim`` is an optional dependency: if ``torch-sim-atomistic`` is installed,
``HyFFTorchSimModel`` subclasses ``torch_sim.models.interface.ModelInterface`` directly;
otherwise it subclasses ``torch.nn.Module`` and accepts any duck-typed ``SimState``.
"""
from __future__ import annotations

import math

import numpy as np
import torch
from torch import nn

from hyff._device import is_nvidia_cuda
from hyff.graph import PeriodicEdges, energy_forces, energy_forces_stress, radius_edges, voigt_to_tensor
from hyff.registry import V15_ENGINES, resolve
from hyff.weights import add_energy_reference, load_model

try:
    from torch_sim.models.interface import ModelInterface as _TorchSimBase
except ImportError:
    _TorchSimBase = nn.Module


def _normalize_pbc(pbc, n_systems: int, device: torch.device) -> torch.Tensor:
    if pbc is None:
        return torch.zeros((n_systems, 3), dtype=torch.bool, device=device)
    t = torch.as_tensor(pbc, dtype=torch.bool, device=device)
    if t.ndim == 0:
        return t.reshape(1, 1).expand(n_systems, 3).contiguous()
    if t.ndim == 1:
        if t.numel() == 3:
            return t.reshape(1, 3).expand(n_systems, 3).contiguous()
        if t.numel() == n_systems:
            return t.reshape(n_systems, 1).expand(n_systems, 3).contiguous()
    if t.shape == (n_systems, 3):
        return t.contiguous()
    raise ValueError(f'Unsupported pbc shape {tuple(t.shape)} for {n_systems} systems')


def _extract_row_cell(state, n_systems: int, device: torch.device) -> torch.Tensor | None:
    """Convert TorchSim column-vector cell (``state.cell``) into HyFF row-vector cell ``(B, 3, 3)``."""
    row_cell = getattr(state, 'row_vector_cell', None)
    if row_cell is not None:
        c = torch.as_tensor(row_cell, dtype=torch.float32, device=device)
    else:
        col_cell = getattr(state, 'cell', None)
        if col_cell is None:
            return None
        c = torch.as_tensor(col_cell, dtype=torch.float32, device=device).mT
    if c.ndim == 2:
        c = c.unsqueeze(0)
    if c.shape == (1, 3, 3) and n_systems > 1:
        c = c.expand(n_systems, 3, 3)
    if c.shape != (n_systems, 3, 3):
        raise ValueError(f'Expected cell shape ({n_systems}, 3, 3), got {tuple(c.shape)}')
    return c.contiguous()


def _extract_system_idx(state, n_atoms: int, device: torch.device) -> tuple[torch.Tensor, int]:
    idx = getattr(state, 'system_idx', None)
    if idx is None:
        idx = getattr(state, 'batch', None)
    if idx is None:
        return torch.zeros(n_atoms, dtype=torch.long, device=device), 1
    sys_idx = torch.as_tensor(idx, dtype=torch.long, device=device).reshape(-1)
    if len(sys_idx) != n_atoms:
        raise ValueError(f'system_idx length {len(sys_idx)} does not match n_atoms {n_atoms}')
    n_systems = getattr(state, 'n_systems', None)
    if n_systems is None:
        n_systems = int(sys_idx.max().item()) + 1 if n_atoms else 0
    return sys_idx, int(n_systems)


class _BatchedFlagshipFused(nn.Module):
    """Fused Triton/Tensor-Core batched Flagship evaluator for arbitrary B >= 1 systems on CUDA."""

    def __init__(self, model, *, fast: bool = True):
        super().__init__()
        from hyff.models import edge_kernels
        from hyff.models.flagship.fixed import FixedInteraction
        from hyff.models.flagship.wigner import tangent_tables

        self.model = model
        self.fast = bool(fast)
        self.matmul_precision = 'high' if self.fast else 'highest'
        device = next(model.parameters()).device
        self.harmonic_index, self.harmonic_coefficients, self.harmonic_normalization = tangent_tables(
            model.lmax, device,
        )
        table = edge_kernels.tables(model.lmax, model.layout.mmax)
        # first_inputs=None keeps every interaction block composition- and batch-agnostic.
        self.interactions = nn.ModuleList(
            FixedInteraction(b, table, first_inputs=None, fast=self.fast) for b in model.blocks
        )
        self.register_buffer('cartesian', torch.tensor([3, 1, 2], dtype=torch.long, device=device), persistent=False)

    def energy(self, batch: dict, edges) -> torch.Tensor:
        from hyff.md.device.verlet import matmul_policy
        from hyff.models import so3
        from hyff.models.flagship.model import exact_lattice_translation, graph_sum
        from hyff.models.flagship.wigner import TangentWigner

        model = self.model
        pos, z = batch['positions'], batch['atomic_numbers']
        ids = batch['batch']
        n_graphs = batch['ptr'].numel() - 1
        n_atoms = pos.shape[0]
        if isinstance(edges, PeriodicEdges):
            src, dst = edges.edge_index
            if src.numel() == 0:
                return model.energy(batch, edges)
            shifts = exact_lattice_translation(batch, edges.unit_shifts, dst, pos.dtype)
            valid = (src != dst) | edges.unit_shifts.ne(0).any(-1)
        else:
            src, dst = edges
            if src.numel() == 0:
                return model.energy(batch, edges)
            shifts = None
            valid = src != dst

        with matmul_policy(self.matmul_precision):
            delta = pos.index_select(0, src) - pos.index_select(0, dst)
            if shifts is not None:
                delta = delta + shifts
            delta = torch.where(valid[:, None], delta, model.padding_displacement.to(delta))
            distance = torch.linalg.vector_norm(delta, dim=-1)
            active = valid & (distance < model.cutoff)
            rot = so3.edge_frame(delta / distance[:, None])
            compact = TangentWigner.apply(
                rot, self.harmonic_index, self.harmonic_coefficients,
                self.harmonic_normalization, model.lmax, False,
            )
            radial = model.rbf(distance)
            envelope = {
                rc: model.shell_switch(distance, rc, model.switch_width) * active
                for rc in set(model.layer_cutoffs)
            }
            degree = {rc: pos.new_zeros(n_atoms).index_add_(0, dst, e) for rc, e in envelope.items()}

            cnt = (batch['ptr'][1:] - batch['ptr'][:-1]).to(pos.dtype).clamp_min(1)
            charge = batch.get('total_charge', pos.new_zeros(n_graphs)).to(pos.dtype).reshape(n_graphs)
            spin = batch.get('multiplicity', pos.new_ones(n_graphs)).to(pos.dtype).reshape(n_graphs) - 1
            state = torch.stack((charge / cnt, spin / cnt, 0.25 * charge, 0.25 * spin), -1)[ids]
            chem = model.chem(z)
            s = model.init_scalar(chem) + model.state_proj(state)
            x = s.new_zeros(n_atoms, (model.lmax + 1) ** 2, model.channels)
            atom = s.new_zeros(n_atoms)
            scale = 1.0 / math.sqrt(len(self.interactions))
            for rc, interaction, norm, readout in zip(
                model.layer_cutoffs, self.interactions, model.readout_norms, model.readouts
            ):
                s, x = interaction(
                    s, x, src, dst, radial, compact, envelope[rc], degree[rc],
                    state, chem, z, None, None, distance, None,
                )
                features = torch.cat((norm(s), chem), -1) if model.chem_condition else norm(s)
                atom = atom + scale * readout(features).squeeze(-1)
            energy = graph_sum(atom, ids, n_graphs)
            outer = envelope[max(model.layer_cutoffs)]
            if model.pair:
                pu, pv = model.pair_proj(chem).chunk(2, -1)
                pair = 0.25 * (
                    (pu.index_select(0, src) * pv.index_select(0, dst)
                     + pv.index_select(0, src) * pu.index_select(0, dst)) * radial
                ).sum(-1) * outer
                energy = energy + graph_sum(pair, ids[dst], n_graphs)
            if model.zbl is not None:
                e_zbl = torch.where(active, model.zbl(z[src], z[dst], distance, active), pos.new_zeros(1))
                energy = energy + graph_sum(e_zbl, ids[dst], n_graphs)
            if model.physical_lr is not None:
                energy = energy + model.long_range(
                    batch, s, x, chem, z, src, dst, distance, outer, ids, charge, n_graphs,
                )
            if model.element_offset is not None:
                energy = energy + graph_sum(model.element_offset(z).squeeze(-1), ids, n_graphs).to(energy.dtype)
            out = add_energy_reference(model, energy, z, ids)
            if not bool(torch.isfinite(out).all()):
                # High-energy out-of-domain geometries can exceed FP16 limb range (65504); retry in strict FP32.
                return model.energy(batch, edges)
            return out


class _BatchedVerletCache:
    """Lightweight Verlet neighbor-list cache for repeated batched GPU calls (n_systems >= 1)."""

    def __init__(self, cutoff: float, skin: float = 0.8):
        self.cutoff = float(cutoff)
        self.skin = float(skin)
        self._ref_pos: torch.Tensor | None = None
        self._ref_cell: torch.Tensor | None = None
        self._ptr: torch.Tensor | None = None
        self._pbc: torch.Tensor | None = None
        self._edges = None

    @torch.no_grad()
    def get(self, batch: dict):
        pos = batch['positions']
        ptr = batch['ptr']
        cell = batch.get('cell')
        pbc = batch.get('pbc')
        same_layout = (
            self._edges is not None
            and self._ref_pos is not None
            and self._ref_pos.shape == pos.shape
            and self._ref_pos.device == pos.device
            and self._ptr is not None
            and self._ptr.shape == ptr.shape
            and bool(torch.equal(self._ptr, ptr))
            and ((cell is None) == (self._ref_cell is None))
            and ((pbc is None) == (self._pbc is None))
            and (pbc is None or bool(torch.equal(self._pbc, pbc)))
        )
        need_rebuild = not same_layout
        if not need_rebuild:
            if cell is not None and not bool(torch.equal(cell, self._ref_cell)):
                need_rebuild = True
            else:
                max_d2 = (pos - self._ref_pos).square().sum(-1).amax()
                need_rebuild = bool(max_d2 >= (self.skin * 0.5) ** 2)
        if need_rebuild:
            self._edges = radius_edges(batch, self.cutoff + self.skin)
            self._ref_pos = pos.detach().clone()
            self._ref_cell = None if cell is None else cell.detach().clone()
            self._ptr = ptr.detach().clone()
            self._pbc = None if pbc is None else pbc.detach().clone()
        return self._edges


class HyFFTorchSimModel(_TorchSimBase):
    """Batched TorchSim ``ModelInterface`` wrapper for any HyFF model or fine-tuned checkpoint.

    Args:
        model: Model name (``mat-pro``, ``mat-flash``, ``mol-pro``, ``mol-flash``,
            ``presto``, ``vivace``, ``moderato``, ``andante``, ``largo``) or checkpoint path.
        weights: Explicit checkpoint path (overrides bundled weights when given).
        device: Target PyTorch device (default ``"cuda"`` if available else ``"cpu"``).
        dtype: Output tensor dtype (default ``torch.float32``; energies are accumulated in FP64
            internally and cast to ``dtype`` on output to match TorchSim conventions).
        compute_forces: Whether to include ``"forces"`` ``(n_atoms, 3)`` in output dict.
        compute_stress: Whether to include ``"stress"`` ``(n_systems, 3, 3)`` in output dict.
        charge: Default per-system total charge when absent on ``SimState``.
        multiplicity: Default per-system spin multiplicity ``2S+1`` when absent on ``SimState``.
        long_range: Optional long-range policy for ``largo`` (``"auto"``, ``"spme"``, ``"native"``).
        engine: ``"auto"`` (default), ``"fast"``, or ``"eager"``. ``"auto"`` uses fused GPU
            batched kernels and automatically promotes repeated single-system trajectories
            (MD / relaxation, including NPT and ``FrechetCellFilter``) to CUDA-graphed engines.
            ``"fast"`` promotes single-system CUDA calls immediately on the first call.
        precision: Optional engine precision override (e.g. ``"fp16"`` or ``"fp32"`` for Pro,
            ``"tf32x3"`` or ``"fp32"`` for Flash).
    """

    def __init__(
        self,
        model: str | None = 'mat-pro',
        *,
        weights: str | None = None,
        device: torch.device | str | None = None,
        dtype: torch.dtype = torch.float32,
        compute_forces: bool = True,
        compute_stress: bool = True,
        charge: float = 0.0,
        multiplicity: int = 1,
        long_range: str | None = None,
        engine: str = 'auto',
        precision: str | None = None,
    ):
        super().__init__()
        if engine not in ('auto', 'fast', 'eager'):
            raise ValueError(f'engine must be auto, fast, or eager, got {engine!r}')
        if device is None:
            device = 'cuda' if torch.cuda.is_available() else 'cpu'
        self._device = torch.device(device)
        self._dtype = dtype
        self._compute_forces = bool(compute_forces)
        self._compute_stress = bool(compute_stress)
        self._memory_scales_with = 'n_atoms_x_density'
        self.default_charge = float(charge)
        self.default_multiplicity = int(multiplicity)
        nvidia_cuda = is_nvidia_cuda(self._device)
        if engine == 'fast' and not nvidia_cuda:
            raise ValueError(
                "engine='fast' needs an NVIDIA CUDA device; use engine='eager' on AMD GPUs and the CPU"
            )
        self.engine_mode = engine if nvidia_cuda else 'eager'
        self.precision = precision
        self.selection = resolve(model, weights, precision=precision, long_range=long_range)
        self.model_name = self.selection.name
        self.model, self.config = load_model(self.selection.weights, self._device)
        self.model.eval().requires_grad_(False)
        self.cutoff = float(self.model.cutoff)

        # Fast single-system CUDA-graphed engine cache
        self._fast = None
        self._fast_z_gpu: torch.Tensor | None = None
        self._fast_periodic: bool = False
        self._fast_q: float = 0.0
        self._fast_mult: int = 1
        self._fast_rebinds: int = 0
        self._last_z_obj = None
        self._last_z_ver: int = -1
        self._last_pbc_obj = None
        self._last_pbc_ver: int = -1
        self._last_cell_obj = None
        self._last_cell_ver: int = -1
        self._pending_sig = None
        self._failed_sig = None

        # Fused batched Pro evaluator & batched Verlet edge cache
        self._batched_eval = None
        self._edge_cache: _BatchedVerletCache | None = None
        if self.engine_mode != 'eager' and is_nvidia_cuda(self._device):
            self._edge_cache = _BatchedVerletCache(self.cutoff, skin=0.8)
            from hyff.models.flagship.model import FlagshipPotential
            if isinstance(self.model, FlagshipPotential):
                try:
                    # Use fused FP32-parity Triton kernels (fast=False) for batched & one-shot evals:
                    # ~2x faster than eager with <1e-6 parity against strict FP32 (passes validate_model_outputs).
                    self._batched_eval = _BatchedFlagshipFused(self.model, fast=False).eval()
                except ValueError:
                    self._batched_eval = None

    @property
    def device(self) -> torch.device:
        return self._device

    @property
    def dtype(self) -> torch.dtype:
        return self._dtype

    @property
    def compute_forces(self) -> bool:
        return self._compute_forces

    @compute_forces.setter
    def compute_forces(self, value: bool) -> None:
        self._compute_forces = bool(value)

    @property
    def compute_stress(self) -> bool:
        return self._compute_stress

    @compute_stress.setter
    def compute_stress(self, value: bool) -> None:
        self._compute_stress = bool(value)

    @property
    def memory_scales_with(self) -> str:
        return self._memory_scales_with

    def close(self) -> None:
        """Release any bound CUDA-graphed single-system engine."""
        if self._fast is not None:
            self._fast.close()
            self._fast = None
        self._fast_z_gpu = None
        self._last_z_obj = self._last_pbc_obj = self._last_cell_obj = None
        self._last_z_ver = self._last_pbc_ver = self._last_cell_ver = -1
        self._pending_sig = None
        self._failed_sig = None
        self._fast_rebinds = 0

    def _can_use_fast_single(self, periodic: bool) -> bool:
        if self.engine_mode == 'eager' or not is_nvidia_cuda(self._device):
            return False
        if self.selection.engine in V15_ENGINES:
            return True
        # Gen-1 compiled engines do not differentiate the cell for periodic stress.
        return not (self._compute_stress and periodic)

    def _build_fast_single(
        self,
        pos: torch.Tensor,
        z: torch.Tensor,
        cell_row_0: torch.Tensor | None,
        periodic: bool,
        q_val: float,
        mult_val: int,
    ) -> bool:
        import hyff
        cell_np = None
        if periodic:
            if cell_row_0 is None:
                return False
            cell_np = cell_row_0.detach().double().cpu().numpy().reshape(3, 3)
            if not np.isfinite(cell_np).all() or float(np.linalg.det(cell_np)) <= 0:
                return False
        pos_np = pos.detach().double().cpu().numpy()
        z_np = z.detach().cpu().numpy()
        if self._fast is not None:
            self._fast.close()
            self._fast = None
        try:
            opts = {}
            if self.precision is not None:
                opts['precision'] = self.precision
            if self.selection.options.get('long_range') is not None:
                opts['long_range'] = self.selection.options['long_range']
            self._fast = hyff.create_engine(
                self.model_name or self.selection.weights,
                pos_np,
                z_np,
                cell_np,
                charge=q_val,
                multiplicity=mult_val,
                weights=self.selection.weights,
                **opts,
            )
        except Exception:
            self._fast = None
            return False
        self._fast_z_gpu = z.detach().clone()
        self._fast_periodic = periodic
        self._fast_q = q_val
        self._fast_mult = mult_val
        self._fast_rebinds = 0
        return True

    def _try_fast_single(self, state, pos_in: torch.Tensor, z_in: torch.Tensor) -> dict[str, torch.Tensor] | None:
        raw_q = getattr(state, 'charge', None)
        raw_spin = getattr(state, 'multiplicity', None)
        if raw_spin is None:
            raw_spin = getattr(state, 'spin', None)
        raw_pbc = getattr(state, 'pbc', None)
        raw_cell = getattr(state, 'row_vector_cell', None)
        cell_is_row = raw_cell is not None
        if not cell_is_row:
            raw_cell = getattr(state, 'cell', None)

        # Ultra-fast zero-sync hot path when already bound to this exact system
        if (
            self._fast is not None
            and raw_q is None
            and raw_spin is None
            and self._fast_q == self.default_charge
            and self._fast_mult == self.default_multiplicity
            and z_in is self._last_z_obj
            and z_in._version == self._last_z_ver
            and raw_pbc is self._last_pbc_obj
            and (not isinstance(raw_pbc, torch.Tensor) or raw_pbc._version == self._last_pbc_ver)
        ):
            periodic = self._fast_periodic
            if not self._can_use_fast_single(periodic):
                return None
            cell_arg = None
            if periodic:
                if raw_cell is None:
                    return None
                same_cell = (
                    raw_cell is self._last_cell_obj
                    and (not isinstance(raw_cell, torch.Tensor) or raw_cell._version == self._last_cell_ver)
                )
                if not same_cell:
                    c = torch.as_tensor(raw_cell, dtype=torch.float32, device=self._device)
                    if not cell_is_row:
                        c = c.mT
                    cell_arg = (c[0] if c.ndim == 3 else c).contiguous()
            return self._run_bound_fast(pos_in, cell_arg, periodic, raw_cell)

        # General single-system check (handles cloned tensors, charge/spin, first/second call)
        q_val = self.default_charge if raw_q is None else float(torch.as_tensor(raw_q).reshape(-1)[0].item())
        mult_val = self.default_multiplicity if raw_spin is None else int(torch.as_tensor(raw_spin).reshape(-1)[0].item())
        pbc = _normalize_pbc(raw_pbc, 1, self._device)
        if bool((pbc.any(-1) & ~pbc.all(-1)).any()):
            raise ValueError('HyFFTorchSimModel requires each system to be fully periodic (pbc=True) or isolated (pbc=False)')
        cell = _extract_row_cell(state, 1, self._device)
        periodic = cell is not None and bool(pbc.any())
        if not self._can_use_fast_single(periodic):
            return None

        cell_row_0 = cell[0] if periodic else None
        matches_bound = (
            self._fast is not None
            and self._fast_z_gpu is not None
            and len(z_in) == len(self._fast_z_gpu)
            and self._fast_periodic == periodic
            and self._fast_q == q_val
            and self._fast_mult == mult_val
            and bool(torch.equal(z_in, self._fast_z_gpu))
        )
        if matches_bound:
            self._cache_refs(z_in, raw_pbc, None)
            return self._run_bound_fast(pos_in, cell_row_0, periodic, raw_cell)

        # Not bound yet (or different system): promote on call 1 if engine=='fast', or call 2 if engine=='auto'
        sig = (len(z_in), z_in.detach().cpu().numpy().tobytes(), periodic, q_val, mult_val)
        if sig == self._failed_sig:
            return None
        promote = self.engine_mode == 'fast' or (self._pending_sig == sig)
        self._pending_sig = sig
        if not promote:
            return None

        if not self._build_fast_single(pos_in, z_in, cell_row_0, periodic, q_val, mult_val):
            self._failed_sig = sig
            return None
        self._cache_refs(z_in, raw_pbc, raw_cell)
        return self._run_bound_fast(pos_in, None, periodic, raw_cell)

    def _cache_refs(self, z_in, raw_pbc, raw_cell) -> None:
        self._last_z_obj = z_in
        self._last_z_ver = z_in._version
        self._last_pbc_obj = raw_pbc
        self._last_pbc_ver = raw_pbc._version if isinstance(raw_pbc, torch.Tensor) else -1
        if raw_cell is not None:
            self._last_cell_obj = raw_cell
            self._last_cell_ver = raw_cell._version if isinstance(raw_cell, torch.Tensor) else -1

    def _run_bound_fast(
        self,
        pos_in: torch.Tensor,
        cell_arg: torch.Tensor | None,
        periodic: bool,
        raw_cell,
    ) -> dict[str, torch.Tensor] | None:
        need_stress = bool(self._compute_stress and periodic)
        pos = pos_in.contiguous()
        try:
            e, f, s = self._fast.eval_gpu(pos, cell=cell_arg, strain=need_stress)
        except ValueError:
            # Cell deformed beyond in-place tolerance (e.g. >10% Ewald/SPME or search_radius): rebind once.
            if cell_arg is not None and self._fast_rebinds < 4:
                rebinds = self._fast_rebinds + 1
                if self._build_fast_single(pos, self._fast_z_gpu, cell_arg, periodic, self._fast_q, self._fast_mult):
                    self._fast_rebinds = rebinds
                    e, f, s = self._fast.eval_gpu(pos, cell=None, strain=need_stress)
                else:
                    return None
            else:
                return None
        except NotImplementedError:
            return None
        if raw_cell is not None:
            self._last_cell_obj = raw_cell
            self._last_cell_ver = raw_cell._version if isinstance(raw_cell, torch.Tensor) else -1

        results: dict[str, torch.Tensor] = {
            'energy': e.detach().reshape(1).to(device=self._device, dtype=self._dtype),
        }
        if self._compute_forces:
            results['forces'] = f.detach().to(device=self._device, dtype=self._dtype)
        if self._compute_stress:
            if periodic and s is not None:
                results['stress'] = voigt_to_tensor(s.detach()).unsqueeze(0).to(device=self._device, dtype=self._dtype)
            else:
                results['stress'] = torch.zeros((1, 3, 3), dtype=self._dtype, device=self._device)
        return results

    def forward(self, state, **_kwargs) -> dict[str, torch.Tensor]:
        raw_pos = state.positions
        pos_in = (
            raw_pos
            if isinstance(raw_pos, torch.Tensor) and raw_pos.dtype == torch.float32 and raw_pos.device == self._device
            else torch.as_tensor(raw_pos, dtype=torch.float32, device=self._device)
        )
        raw_z = state.atomic_numbers
        z_in = (
            raw_z
            if isinstance(raw_z, torch.Tensor) and raw_z.ndim == 1 and raw_z.dtype == torch.int64 and raw_z.device == self._device
            else torch.as_tensor(raw_z, dtype=torch.int64, device=self._device).reshape(-1)
        )
        n_atoms = len(z_in)
        raw_idx = getattr(state, 'system_idx', None)
        if raw_idx is None:
            raw_idx = getattr(state, 'batch', None)
        n_systems_attr = getattr(state, 'n_systems', None)

        if n_atoms == 0 or n_systems_attr == 0:
            n_sys = int(n_systems_attr or 0)
            out = {'energy': torch.zeros((n_sys,), dtype=self._dtype, device=self._device)}
            if self._compute_forces:
                out['forces'] = torch.zeros((n_atoms, 3), dtype=self._dtype, device=self._device)
            if self._compute_stress:
                out['stress'] = torch.zeros((n_sys, 3, 3), dtype=self._dtype, device=self._device)
            return out

        # Single-system fast CUDA-graphed route (avoids system_idx syncs & eager overhead)
        is_single = (raw_idx is None) or (n_systems_attr == 1)
        if is_single and self.engine_mode != 'eager' and is_nvidia_cuda(self._device):
            fast_res = self._try_fast_single(state, pos_in, z_in)
            if fast_res is not None:
                return fast_res

        sys_idx, n_systems = _extract_system_idx(state, n_atoms, self._device)
        if n_systems == 1 and not is_single and self.engine_mode != 'eager' and is_nvidia_cuda(self._device):
            fast_res = self._try_fast_single(state, pos_in, z_in)
            if fast_res is not None:
                return fast_res

        # Handle non-monotonic system_idx cleanly by sorting into contiguous blocks and unsorting forces.
        is_monotonic = (n_systems <= 1) or bool(n_atoms <= 1 or (sys_idx[1:] >= sys_idx[:-1]).all())
        if is_monotonic:
            pos = pos_in.contiguous()
            z = z_in.contiguous()
            sorted_idx = sys_idx
            inv_order = None
        else:
            order = torch.argsort(sys_idx, stable=True)
            inv_order = torch.empty_like(order)
            inv_order[order] = torch.arange(n_atoms, device=self._device, dtype=torch.long)
            pos = pos_in.index_select(0, order).contiguous()
            z = z_in.index_select(0, order).contiguous()
            sorted_idx = sys_idx.index_select(0, order)

        counts = torch.bincount(sorted_idx, minlength=n_systems)
        ptr = torch.cat((counts.new_zeros(1), counts.cumsum(0)))

        raw_q = getattr(state, 'charge', None)
        if raw_q is None:
            q = torch.full((n_systems,), self.default_charge, dtype=torch.float32, device=self._device)
        else:
            q = torch.as_tensor(raw_q, dtype=torch.float32, device=self._device).reshape(-1)
            if q.numel() == 1 and n_systems > 1:
                q = q.expand(n_systems).contiguous()

        raw_spin = getattr(state, 'multiplicity', None)
        if raw_spin is None:
            raw_spin = getattr(state, 'spin', None)
        if raw_spin is None:
            mult = torch.full((n_systems,), self.default_multiplicity, dtype=torch.int64, device=self._device)
        else:
            mult = torch.as_tensor(raw_spin, dtype=torch.int64, device=self._device).reshape(-1)
            if mult.numel() == 1 and n_systems > 1:
                mult = mult.expand(n_systems).contiguous()

        pbc = _normalize_pbc(getattr(state, 'pbc', None), n_systems, self._device)
        if bool((pbc.any(-1) & ~pbc.all(-1)).any()):
            raise ValueError('HyFFTorchSimModel requires each system to be fully periodic (pbc=True) or isolated (pbc=False)')
        cell = _extract_row_cell(state, n_systems, self._device)
        any_periodic = cell is not None and bool(pbc.any())

        batch = dict(
            positions=pos,
            atomic_numbers=z,
            batch=sorted_idx,
            ptr=ptr,
            n_atoms=counts.to(torch.float32),
            total_charge=q,
            multiplicity=mult,
        )
        if any_periodic:
            # Ensure non-periodic systems inside a mixed batch have a benign nonsingular placeholder cell.
            if not bool(pbc.all()):
                eye = torch.eye(3, dtype=torch.float32, device=self._device).unsqueeze(0).expand_as(cell)
                cell = torch.where(pbc.all(-1)[:, None, None], cell, eye * (4.0 * self.cutoff))
            batch['cell'] = cell
            batch['pbc'] = pbc

        if self._edge_cache is not None and n_systems > 1:
            edges = self._edge_cache.get(batch)
        else:
            edges = radius_edges(batch, self.cutoff)

        evaluator = self._batched_eval if self._batched_eval is not None else self.model
        if self._compute_stress:
            energy, forces, stress = energy_forces_stress(
                evaluator, batch, edges, create_graph=False, return_tensor_stress=True,
            )
        elif self._compute_forces:
            energy, forces = energy_forces(evaluator, batch, edges, create_graph=False)
            stress = None
        else:
            with torch.no_grad():
                energy = evaluator.energy(batch, edges)
            forces = stress = None

        results: dict[str, torch.Tensor] = {
            'energy': energy.detach().to(device=self._device, dtype=self._dtype),
        }
        if self._compute_forces:
            f_out = forces.detach()
            if inv_order is not None:
                f_out = f_out.index_select(0, inv_order)
            results['forces'] = f_out.to(device=self._device, dtype=self._dtype)
        if self._compute_stress:
            s_out = stress.detach() if stress is not None else torch.zeros(
                (n_systems, 3, 3), dtype=self._dtype, device=self._device,
            )
            results['stress'] = s_out.to(device=self._device, dtype=self._dtype)
        return results


__all__ = ['HyFFTorchSimModel']
