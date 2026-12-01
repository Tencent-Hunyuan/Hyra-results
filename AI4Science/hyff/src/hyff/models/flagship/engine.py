"""Fixed-cell CUDA simulation engine for the HyFF v1.5 Pro SO(3) force fields."""
import numpy as np
import torch

from hyff.engines.reference import system_batch
from hyff.md.device.verlet import FixedCellEngine, matmul_policy
from .fixed import FixedFlagship
from .model import FlagshipPotential
from .verlet import ActiveVerletList


def _extract_system(atoms=None, *, positions=None, numbers=None, cell=None, charge=0.0, multiplicity=1):
    if atoms is not None:
        from hyff._ase import system_state
        q, mult, periodic = system_state(atoms)
        cell_host = atoms.cell.array.copy() if periodic else None
        return atoms.copy(), atoms.positions, atoms.numbers, cell_host, q, mult
    pos = np.asarray(positions, dtype=np.float64)
    z = np.asarray(numbers, dtype=np.int64)
    cell_host = None if cell is None else np.asarray(cell, dtype=np.float64).reshape(3, 3).copy()
    return None, pos, z, cell_host, float(charge), int(multiplicity)


class FlagshipEngine(FixedCellEngine):
    matmul_precision = "high"
    precision = "L2-swizzled FP16 Tensor Core projections (FP32 accum), analytic Wigner rotations and prepacked FP16 Lebedev quadrature"

    def __init__(self, model, atoms=None, energy_reference=None, *, weights_sha256=None,
                 positions=None, numbers=None, cell=None, charge=0.0, multiplicity=1,
                 precision="fp16"):
        if not isinstance(model, FlagshipPotential):
            raise TypeError('FlagshipEngine requires a FlagshipPotential')
        parameter = next(model.parameters())
        if parameter.device.type != 'cuda' or parameter.dtype != torch.float32 or any(p.requires_grad for p in model.parameters()):
            raise RuntimeError('The Pro CUDA engine requires frozen CUDA FP32 weights')
        if precision not in ('fp16', 'fp32'):
            raise ValueError(f'Unsupported FlagshipEngine precision {precision!r}; choose fp16 or fp32')
        self.precision_mode = precision
        self.fast = precision == 'fp16'
        self.matmul_precision = 'high' if self.fast else 'highest'
        self.precision = (
            'L2-swizzled FP16 Tensor Core projections (FP32 accum), analytic Wigner rotations and prepacked FP16 Lebedev quadrature'
            if self.fast else
            'L2-swizzled fused-split FP16x3 projections (FP32 parity), analytic Wigner rotations and prepacked FP16x3 Lebedev quadrature'
        )
        self.device = parameter.device
        self.atoms, pos_host, z_host, self.cell_host, q_val, mult_val = _extract_system(
            atoms, positions=positions, numbers=numbers, cell=cell, charge=charge, multiplicity=multiplicity)
        self.n_atoms = len(z_host)
        self.closed = False
        self.weights_sha256 = weights_sha256
        batch = system_batch(pos_host, z_host, self.cell_host, q_val, mult_val, self.device)
        self.volume = abs(float(np.linalg.det(self.cell_host))) if self.cell_host is not None else None
        self._bind_cell = None if self.cell_host is None else self.cell_host.copy()
        self._bind_volume = self.volume
        with matmul_policy(self.matmul_precision):
            with torch.no_grad():
                self.neighbors = ActiveVerletList(model, batch)
                self.cell = self.neighbors.cell if self.cell_host is not None else None
                self._bind_cell_gpu = None if self.cell is None else self.cell.detach().clone()
                self._bind_norm2 = 0.0 if self._bind_cell_gpu is None else max(float(self._bind_cell_gpu.square().sum().item()), 1e-12)
                self.fixed = FixedFlagship(model, batch, energy_reference, fast=self.fast).eval()
            # The outer conditional graph captures the compiled forward and force adjoint together.
            # Avoid specializing N=1 as a broadcastable singleton in Inductor backward.
            self.forward = (
                self.fixed if self.n_atoms <= 1
                else torch.compile(self.fixed, options={'triton.cudagraphs': False}, fullgraph=True, dynamic=False)
            )

    def _energy(self, positions, cell):
        nl = self.neighbors
        return self.forward(positions, cell, nl.src, nl.dst, nl.images, nl.counts, nl.offsets)

    def set_cell(self, cell):
        """Update the periodic cell in place without recompiling or recapturing CUDA graphs.

        When periodic Ewald/SPME long-range modes or meshes are bound, allows modest cell
        deformations (<= 10% relative Frobenius change and <= 25% volume change) and raises
        ValueError outside that range so the caller can rebind cleanly.
        """
        if self.closed:
            raise RuntimeError('The fixed-cell engine is closed')
        if self.cell is None:
            raise ValueError('Cannot update cell on a non-periodic engine')
        cell_np = np.asarray(cell, dtype=np.float64).reshape(3, 3)
        if not np.isfinite(cell_np).all() or float(np.linalg.det(cell_np)) <= 0:
            raise ValueError('The periodic cell must be finite with positive determinant')
        vol = abs(float(np.linalg.det(cell_np)))
        if self.fixed.modes is not None or self.fixed.mesh is not None:
            rel = float(np.linalg.norm(cell_np - self._bind_cell) / max(np.linalg.norm(self._bind_cell), 1e-12))
            vol_rel = abs(vol / max(self._bind_volume, 1e-12) - 1.0)
            if rel > 0.10 or vol_rel > 0.25:
                raise ValueError(
                    f'Cell deformation (rel={rel:.3f}, vol_rel={vol_rel:.3f}) exceeded in-place '
                    f'Ewald/SPME tolerance; rebind engine'
                )
        self.neighbors.set_cell(cell_np)
        self.cell = self.neighbors.cell
        self.cell_host = cell_np.copy()
        self.volume = vol

    def set_cell_gpu(self, cell_tensor):
        """Zero-sync GPU cell update for TorchSim NPT and variable-cell relaxation."""
        if self.closed:
            raise RuntimeError('The fixed-cell engine is closed')
        if self.cell is None:
            raise ValueError('Cannot update cell on a non-periodic engine')
        self.neighbors.set_cell_gpu(cell_tensor)
        self.cell = self.neighbors.cell
        self.cell_host = None

    def _cell_tolerance_ok_gpu(self):
        if self.cell is None or (self.fixed.modes is None and self.fixed.mesh is None):
            return None
        c = self.cell
        rel_ok = (c - self._bind_cell_gpu).square().sum() <= (0.10 ** 2) * self._bind_norm2
        vol = (
            c[0, 0] * (c[1, 1] * c[2, 2] - c[1, 2] * c[2, 1])
            - c[0, 1] * (c[1, 0] * c[2, 2] - c[1, 2] * c[2, 0])
            + c[0, 2] * (c[1, 0] * c[2, 1] - c[1, 1] * c[2, 0])
        ).abs()
        vol_ok = ((vol / max(self._bind_volume, 1e-12)) - 1.0).abs() <= 0.25
        return rel_ok & vol_ok

    def close(self):
        if not self.closed:
            self._reset_single_graphs()
            self.forward = self.fixed = self.neighbors = None
            self.closed = True


def open_flagship_engine(model, atoms=None, energy_reference=None, *, weights_sha256=None, **kwargs):
    return FlagshipEngine(model, atoms, energy_reference, weights_sha256=weights_sha256, **kwargs)
