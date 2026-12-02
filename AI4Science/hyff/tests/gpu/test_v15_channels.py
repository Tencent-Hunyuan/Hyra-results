"""GPU regression tests for v1.5 CUDA-graphed single-step engines, dynamic cell updates,
TorchSim, LAMMPS, and ASE calculator channels.
"""
from __future__ import annotations

from types import SimpleNamespace
import numpy as np
import pytest
import torch

import hyff
from hyff.lammps import HyFFLAMMPSDriver
from hyff.registry import installed
from hyff.torchsim import HyFFTorchSimModel

pytestmark = pytest.mark.skipif(not torch.cuda.is_available(), reason='CUDA is required')


def _si64():
    from ase.build import bulk
    atoms = bulk('Si', 'diamond', a=5.43, cubic=True).repeat((2, 2, 2))
    rng = np.random.default_rng(7)
    atoms.positions += rng.normal(scale=0.04, size=atoms.positions.shape)
    return atoms


@pytest.mark.parametrize('model_name,tol_e,tol_f,tol_s', [
    ('mat-flash', 1e-5, 2e-5, 2e-6),
    ('mat-pro', 2e-3, 2e-3, 1e-4),
    ('mat-flash-omat', 1e-5, 2e-5, 2e-6),
    ('mat-pro-omat', 2e-3, 2e-3, 1e-4),
])
def test_cuda_graphed_eval_gpu_and_dynamic_set_cell(model_name, tol_e, tol_f, tol_s):
    if installed(model_name) is None:
        pytest.skip(f'{model_name} weights not installed')
    pytest.importorskip('ase')
    atoms = _si64()
    pos = atoms.positions.astype(np.float64)
    z = atoms.numbers.astype(np.int64)
    cell = atoms.cell.array.astype(np.float64)

    deform = np.array([[1.02, 0.015, 0.0], [0.0, 1.015, -0.01], [0.0, 0.0, 1.025]], dtype=np.float64)
    cell_def = cell @ deform
    pos_def = pos @ deform

    eager = hyff.load(model_name, device='cuda')
    e_ref0, f_ref0, s_ref0 = eager.energy_forces_stress(pos, z, cell)
    e_ref1, f_ref1, s_ref1 = eager.energy_forces_stress(pos_def, z, cell_def)

    with hyff.create_engine(model_name, pos, z, cell) as eng:
        pos_t = torch.as_tensor(pos, dtype=torch.float32, device='cuda').contiguous()
        for _ in range(3):
            e0, f0, s0 = eng.eval_gpu(pos_t, strain=True)
        inner = eng._made['engine']._inner
        assert inner._sg['graphs'].get(True) is not None, 'Single-step CUDA graph did not capture'
        assert abs(float(e0.item()) - e_ref0) / len(z) < tol_e
        assert np.abs(f0.cpu().numpy() - f_ref0).max() < tol_f
        assert np.abs(s0.cpu().numpy() - s_ref0).max() < tol_s

        # In-place dynamic GPU cell update inside captured graph (zero recapture)
        pos_def_t = torch.as_tensor(pos_def, dtype=torch.float32, device='cuda').contiguous()
        cell_def_t = torch.as_tensor(cell_def, dtype=torch.float32, device='cuda').contiguous()
        e1, f1, s1 = eng.eval_gpu(pos_def_t, cell=cell_def_t, strain=True)
        assert inner._sg['graphs'].get(True) is not None, 'Dynamic set_cell invalidated CUDA graph'
        assert abs(float(e1.item()) - e_ref1) / len(z) < tol_e
        assert np.abs(f1.cpu().numpy() - f_ref1).max() < tol_f
        assert np.abs(s1.cpu().numpy() - s_ref1).max() < tol_s


def test_flagship_single_atom_periodic_stress_exact():
    if installed('mat-pro') is None:
        pytest.skip('mat-pro weights not installed')
    from ase.build import bulk
    fe = bulk('Fe', 'bcc', a=2.87)
    eager = hyff.load('mat-pro', device='cuda')
    e_ref, f_ref, s_ref = eager.energy_forces_stress(fe.positions, fe.numbers, fe.cell.array)
    with hyff.create_engine('mat-pro', fe.positions, fe.numbers, fe.cell.array, precision='fp32') as eng:
        e, f, s = eng.energy_forces_stress(fe.positions)
    assert abs(e - e_ref) < 1e-5
    assert np.allclose(f, f_ref, atol=1e-5)
    assert np.allclose(s, s_ref, atol=1e-5)


@pytest.mark.parametrize('model_name,tol_f', [('mat-flash', 2e-5), ('mat-pro', 2e-3)])
def test_torchsim_fast_promotion_and_dynamic_cell_gpu(model_name, tol_f):
    if installed(model_name) is None:
        pytest.skip(f'{model_name} weights not installed')
    pytest.importorskip('ase')
    atoms = _si64()
    pos = torch.tensor(atoms.positions, dtype=torch.float32, device='cuda')
    z = torch.tensor(atoms.numbers, dtype=torch.int64, device='cuda')
    cell_row = torch.tensor(atoms.cell.array, dtype=torch.float32, device='cuda')
    pbc = torch.tensor([True, True, True], dtype=torch.bool, device='cuda')
    sys_idx = torch.zeros(len(z), dtype=torch.long, device='cuda')

    ts_model = HyFFTorchSimModel(model_name, device='cuda', dtype=torch.float32, compute_stress=True)
    try:
        state = SimpleNamespace(
            positions=pos, atomic_numbers=z, cell=cell_row.T.unsqueeze(0).contiguous(),
            pbc=pbc, system_idx=sys_idx, n_systems=1,
        )
        out1 = ts_model(state)
        assert ts_model._fast is None  # 1st call stays instant (no compile overhead on one-shot)
        out2 = ts_model(state)
        assert ts_model._fast is not None  # 2nd consecutive call promotes to compiled CUDA engine
        out3 = ts_model(state)
        assert torch.allclose(out2['energy'], out3['energy'], atol=1e-3)
        assert (out1['forces'] - out3['forces']).abs().max().item() < tol_f

        # Variable-cell step inside bound CUDA engine
        state_def = SimpleNamespace(
            positions=(pos * 1.02).contiguous(), atomic_numbers=z,
            cell=(cell_row * 1.02).T.unsqueeze(0).contiguous(),
            pbc=pbc, system_idx=sys_idx, n_systems=1,
        )
        out_def = ts_model(state_def)
        e_ref, f_ref, s_ref = hyff.load(model_name, device='cuda').energy_forces_stress(
            atoms.positions * 1.02, atoms.numbers, atoms.cell.array * 1.02, voigt=False,
        )
        assert abs(float(out_def['energy'][0]) - e_ref) / len(z) < 2e-3
        assert np.abs(out_def['forces'].cpu().numpy() - f_ref).max() < tol_f
        assert np.abs(out_def['stress'][0].cpu().numpy() - s_ref).max() < 2e-4
    finally:
        ts_model.close()


def test_lammps_driver_fast_dynamic_cell_and_sort_gpu():
    if installed('mat-flash') is None:
        pytest.skip('mat-flash weights not installed')
    pytest.importorskip('ase')
    atoms = _si64()
    pos = atoms.positions.astype(np.float64)
    cell = atoms.cell.array.astype(np.float64)
    types = np.ones(len(pos), dtype=np.int64)
    eager = hyff.load('mat-flash', device='cuda')
    with HyFFLAMMPSDriver('mat-flash', {1: 14}, device='cuda', engine='auto') as drv:
        for _ in range(3):
            out0 = drv.compute(pos, types, cell, compute_virial=True)
        # Deformed cell stays in-place without rebinding
        cell2 = cell * 1.02
        pos2 = pos * 1.02
        out1 = drv.compute(pos2, types, cell2, compute_virial=True)
        assert drv._fast_rebinds == 0
        e_ref, f_ref, s_ref = eager.energy_forces_stress(pos2, atoms.numbers, cell2)
        assert abs(out1['energy_eV'] - e_ref) < 1e-4
        assert np.abs(out1['forces_eV_A'] - f_ref).max() < 1e-4
        assert np.abs(out1['stress_voigt_eV_A3'] - s_ref).max() < 1e-5


def test_flagship_frozen_projection_strict_and_fast_gpu():
    from hyff.models.flagship import kernels as flagship_kernels

    gen = torch.Generator(device='cuda').manual_seed(0)
    for shape_x, shape_w in (
        ((4096, 192), (192, 64)),
        ((65536, 192), (192, 64)),
        ((6, 2048, 160), (6, 160, 320)),
    ):
        x = torch.randn(*shape_x, device='cuda', dtype=torch.float32, generator=gen)
        w = torch.randn(*shape_w, device='cuda', dtype=torch.float32, generator=gen)
        ref = torch.matmul(x, w)

        strict_proj = flagship_kernels.FrozenProjection(w, fast=False).cuda()
        y_strict = strict_proj(x)
        assert torch.isfinite(y_strict).all()
        assert torch.allclose(y_strict, ref, atol=1e-5, rtol=1e-5)

        fast_proj = flagship_kernels.FrozenProjection(w, fast=True).cuda()
        y_fast = fast_proj(x)
        assert torch.isfinite(y_fast).all()
        assert (y_fast - ref).abs().max().item() < 0.1
