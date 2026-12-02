"""Tests for HyFF v1.5 features: Flash/Pro models, stress/virial, TorchSim, LAMMPS, and joint E+F+S fine-tuning."""
from __future__ import annotations

from types import SimpleNamespace
import numpy as np
import pytest
import torch

import hyff
from hyff import graph, registry
from hyff.calculator import HyFFCalculator
from hyff.lammps import HyFFLAMMPSDriver, hyff_virial_to_lammps_6, lammps_box_to_cell
from hyff.torchsim import HyFFTorchSimModel


def _si_cell():
    a = 5.431
    cell = np.array([[a, 0.0, 0.0], [0.0, a, 0.0], [0.0, 0.0, a]], dtype=np.float64)
    frac = np.array([
        [0.0, 0.0, 0.0], [0.0, 0.5, 0.5], [0.5, 0.0, 0.5], [0.5, 0.5, 0.0],
        [0.25, 0.25, 0.25], [0.25, 0.75, 0.75], [0.75, 0.25, 0.75], [0.75, 0.75, 0.25],
    ], dtype=np.float64)
    # Perturb slightly so forces & shear stresses are nonzero
    pos = frac @ cell
    pos[0] += np.array([0.05, -0.03, 0.02])
    pos[4] += np.array([-0.04, 0.02, -0.01])
    cell_sheared = cell.copy()
    cell_sheared[0, 1] = 0.08
    cell_sheared[2, 2] *= 1.01
    numbers = np.full(8, 14, dtype=np.int64)
    return pos, numbers, cell_sheared


def _water():
    pos = np.array([[0.0, 0.0, 0.0], [0.9572, 0.0, 0.0], [-0.24, 0.927, 0.0]], dtype=np.float64)
    numbers = np.array([8, 1, 1], dtype=np.int64)
    return pos, numbers


def test_voigt_and_virial_conversions():
    v = np.array([1.0, 2.0, 3.0, 0.4, 0.5, 0.6])
    t = graph.voigt_to_tensor(v)
    assert t.shape == (3, 3)
    assert np.allclose(t, t.T)
    assert np.allclose(graph.tensor_to_voigt(t), v)

    # Torch round-trip
    vt = torch.tensor(v, dtype=torch.float64)
    assert torch.allclose(graph.tensor_to_voigt(graph.voigt_to_tensor(vt)), vt)

    # Virial W = -V * sigma
    cell = np.diag([2.0, 3.0, 5.0])  # V = 30
    vir = graph.stress_to_virial(v, cell)
    assert np.allclose(vir, -30.0 * v)
    assert np.allclose(graph.virial_to_stress(vir, cell), v)
    assert np.allclose(hyff_virial_to_lammps_6(vir), [vir[0], vir[1], vir[2], vir[5], vir[4], vir[3]])


def test_v15_registry_and_aliases():
    for alias, target in (
        ('om4', 'mat-flash'), ('c160', 'mat-pro'), ('w6a', 'mol-flash'), ('omol25', 'mol-pro'),
        ('materials_fast', 'mat-flash'), ('materials_flagship', 'mat-pro'),
        ('omol25_fast', 'mol-flash'), ('omol25_flagship', 'mol-pro'),
        ('om4-omat', 'mat-flash-omat'), ('c160-omat', 'mat-pro-omat'),
        ('mat_flash_omat', 'mat-flash-omat'), ('mat_pro_omat', 'mat-pro-omat'),
    ):
        assert registry.model_name(alias) == target
    assert registry.DEFAULT_OPTIONS['mat-pro']['engine'] == 'v15_pro'
    assert registry.DEFAULT_OPTIONS['mat-pro']['precision'] == 'fp16'
    assert registry.DEFAULT_OPTIONS['mat-pro-omat']['engine'] == 'v15_pro'
    assert registry.DEFAULT_OPTIONS['mat-pro-omat']['precision'] == 'fp16'
    assert registry.DEFAULT_OPTIONS['mol-pro']['precision'] == 'fp16'
    assert registry.DEFAULT_OPTIONS['mat-flash']['engine'] == 'v15_flash'
    assert registry.DEFAULT_OPTIONS['mat-flash-omat']['engine'] == 'v15_flash'
    for prec in ('fp16', 'fp32'):
        sel = registry.resolve('mat-pro', precision=prec)
        assert sel.options['precision'] == prec
    for bad_prec in ('tf32x3', 'fast', 'strict'):
        with pytest.raises(ValueError):
            registry.resolve('mat-pro', precision=bad_prec)
    # identify() distinguishes C3 mat-flash/mat-pro from C2 mat-flash-omat/mat-pro-omat
    for name in ('mat-flash', 'mat-pro', 'mat-flash-omat', 'mat-pro-omat'):
        path = registry.bundled_weights(name)
        if path is not None:
            assert registry.identify(path) == name


def test_example_md_npz_compatibility():
    from pathlib import Path
    from hyff.io import check_md_system, load_system

    ex_dir = Path(__file__).resolve().parents[1] / 'examples'
    files = sorted(ex_dir.glob('*.npz'))
    assert len(files) >= 3
    for path in files:
        sys_data = load_system(path)
        checked = check_md_system(sys_data, path.name)
        assert checked['velocities_A_ps'].shape == checked['positions_A'].shape
        assert checked['constraint_pairs'].shape == (0, 2)
        assert checked['constraint_distances_A'].shape == (0,)


@pytest.mark.parametrize('model_name', ['mat-flash', 'mat-flash-omat', 'mol-flash', 'presto'])
def test_analytic_vs_fd_stress_cpu(model_name):
    if registry.installed(model_name) is None:
        pytest.skip(f'{model_name} not installed')
    pos, z, cell = _si_cell()
    model = hyff.load(model_name, device='cpu')
    e0, f0, s0 = model.energy_forces_stress(pos, z, cell)
    assert s0.shape == (6,)
    assert np.isfinite(e0) and np.isfinite(f0).all() and np.isfinite(s0).all()

    # Central finite difference against symmetric strain (eps=5e-4 keeps FP32 position rounding tiny)
    eps = 5e-4
    vol = abs(float(np.linalg.det(cell)))
    s_fd = np.zeros((3, 3), dtype=np.float64)
    for a in range(3):
        for b in range(a, 3):
            d = np.zeros((3, 3), dtype=np.float64)
            d[a, b] = d[b, a] = 0.5 * eps if a != b else eps
            e_plus, _ = model.energy_forces(pos + pos @ d, z, cell + cell @ d)
            e_minus, _ = model.energy_forces(pos - pos @ d, z, cell - cell @ d)
            val = (e_plus - e_minus) / (2.0 * eps * vol)
            s_fd[a, b] = s_fd[b, a] = val
    s_fd_voigt = graph.tensor_to_voigt(s_fd)
    assert np.allclose(s0, s_fd_voigt, atol=1e-4, rtol=2e-3), f'{model_name}: {s0} vs {s_fd_voigt}'


@pytest.mark.parametrize('model_name', ['mat-pro', 'mat-pro-omat'])
def test_mat_pro_and_mol_pro_load_and_stress_cpu(model_name):
    if registry.installed(model_name) is None:
        pytest.skip(f'{model_name} not installed')
    pos, z, cell = _si_cell()
    model = hyff.load(model_name, device='cpu')
    e, f, s = model.energy_forces_stress(pos, z, cell)
    assert np.isfinite(e) and f.shape == (8, 3) and s.shape == (6,)
    # Check 50 A vacuum diatomic cell does NOT hit Ewald max_modes crash!
    dimer_pos = np.array([[25.0, 25.0, 25.0], [27.3, 25.0, 25.0]], dtype=np.float64)
    dimer_z = np.array([14, 14], dtype=np.int64)
    e_d, f_d = model.energy_forces(dimer_pos, dimer_z, cell=np.eye(3) * 50.0)
    assert np.isfinite(e_d) and np.isfinite(f_d).all()


def test_ase_calculator_stress_and_frechet_cpu():
    ase = pytest.importorskip('ase')
    from ase import Atoms
    if registry.installed('mat-flash') is None:
        pytest.skip('mat-flash not installed')
    pos, z, cell = _si_cell()
    atoms = Atoms(numbers=z, positions=pos, cell=cell, pbc=True)
    atoms.calc = HyFFCalculator('mat-flash', engine='eager', device='cpu')
    e = atoms.get_potential_energy()
    f = atoms.get_forces()
    s = atoms.get_stress()
    assert np.isfinite(e) and f.shape == (8, 3) and s.shape == (6,)
    # Matches Model.energy_forces_stress
    e_m, f_m, s_m = hyff.load('mat-flash', device='cpu').energy_forces_stress(pos, z, cell)
    assert abs(e - e_m) < 1e-6
    assert np.allclose(f, f_m, atol=1e-6)
    assert np.allclose(s, s_m, atol=1e-6)


def test_torchsim_interface_contract_cpu():
    if registry.installed('mat-flash') is None:
        pytest.skip('mat-flash not installed')
    pos, z, cell = _si_cell()
    w_pos, w_z = _water()
    ts_model = HyFFTorchSimModel('mat-flash', device='cpu', dtype=torch.float64)
    assert ts_model.device == torch.device('cpu')
    assert ts_model.dtype == torch.float64
    assert ts_model.compute_forces is True
    assert ts_model.compute_stress is True
    assert ts_model.memory_scales_with == 'n_atoms_x_density'

    # 1. Single crystal with TorchSim column-vector cell (cell.T)
    state_single = SimpleNamespace(
        positions=torch.tensor(pos, dtype=torch.float64),
        atomic_numbers=torch.tensor(z, dtype=torch.int64),
        cell=torch.tensor(cell.T[None], dtype=torch.float64),  # column-vector convention!
        pbc=torch.tensor([True, True, True]),
        system_idx=torch.zeros(len(z), dtype=torch.long),
        n_systems=1,
    )
    res = ts_model(state_single)
    assert res['energy'].shape == (1,) and not res['energy'].requires_grad
    assert res['forces'].shape == (len(z), 3) and not res['forces'].requires_grad
    assert res['stress'].shape == (1, 3, 3) and not res['stress'].requires_grad
    assert res['energy'].dtype == torch.float64

    ref_model = hyff.load('mat-flash', device='cpu')
    e_ref, f_ref, s_ref = ref_model.energy_forces_stress(pos, z, cell, voigt=False)
    assert abs(float(res['energy'][0]) - e_ref) < 1e-5
    assert np.allclose(res['forces'].numpy(), f_ref, atol=1e-5)
    assert np.allclose(res['stress'][0].numpy(), s_ref, atol=1e-5)

    # 2. Mixed periodic + isolated batch with NON-MONOTONIC system_idx!
    comb_pos = np.vstack([pos[:4], w_pos, pos[4:]])
    comb_z = np.concatenate([z[:4], w_z, z[4:]])
    comb_sys = np.array([0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0], dtype=np.int64)
    cells_col = np.stack([cell.T, np.zeros((3, 3))], axis=0)
    state_mixed = SimpleNamespace(
        positions=torch.tensor(comb_pos, dtype=torch.float64),
        atomic_numbers=torch.tensor(comb_z, dtype=torch.int64),
        cell=torch.tensor(cells_col, dtype=torch.float64),
        pbc=torch.tensor([[True, True, True], [False, False, False]]),
        system_idx=torch.tensor(comb_sys, dtype=torch.long),
        n_systems=2,
    )
    res_m = ts_model(state_mixed)
    e_w, f_w = ref_model.energy_forces(w_pos, w_z)
    assert res_m['energy'].shape == (2,)
    assert abs(float(res_m['energy'][0]) - e_ref) < 1e-5
    assert abs(float(res_m['energy'][1]) - e_w) < 1e-5
    assert np.allclose(res_m['forces'][4:7].numpy(), f_w, atol=1e-5)
    assert np.allclose(res_m['stress'][0].numpy(), s_ref, atol=1e-5)
    assert np.allclose(res_m['stress'][1].numpy(), np.zeros((3, 3)), atol=1e-12)
    ts_model.close()
    with pytest.raises(ValueError):
        HyFFTorchSimModel('mat-flash', device='cpu', engine='invalid')


def test_lammps_driver_cpu():
    if registry.installed('mat-flash') is None:
        pytest.skip('mat-flash not installed')
    pos, z, cell = _si_cell()
    # Orthogonal/triclinic cell via lammps_box_to_cell
    c_lmp = lammps_box_to_cell([0.0, 0.0, 0.0], [5.43, 5.43, 5.43], xy=0.1, yz=0.0, xz=0.0)
    assert c_lmp.shape == (3, 3) and abs(c_lmp[1, 0] - 0.1) < 1e-12
    with HyFFLAMMPSDriver('mat-flash', [14], device='cpu', engine='eager', fix_id='custom_hyff') as drv:
        assert drv.fix_id == 'custom_hyff'
        assert np.array_equal(drv.atomic_numbers([1, 1, 1]), np.array([14, 14, 14]))
        with pytest.raises(ValueError):
            drv.atomic_numbers([1, 99])
        out = drv.compute(pos, np.ones(len(z), dtype=np.int64), cell)
    assert np.isfinite(out['energy_eV'])
    assert out['forces_eV_A'].shape == (8, 3)
    assert out['virial_lammps_eV'].shape == (6,)
    # Check LAMMPS virial sign and ordering vs ASE stress
    vol = abs(float(np.linalg.det(cell)))
    s = out['stress_voigt_eV_A3']
    expected_lmp = -vol * np.array([s[0], s[1], s[2], s[5], s[4], s[3]])
    assert np.allclose(out['virial_lammps_eV'], expected_lmp, atol=1e-10)


def test_predict_batch_v15_cpu():
    if registry.installed('mol-flash') is None:
        pytest.skip('mol-flash not installed')
    w1, z1 = _water()
    w2 = w1 + np.array([[0.0, 0.0, 0.0], [0.05, 0.0, 0.0], [0.0, -0.04, 0.0]])
    pos = np.vstack([w1, w2])
    z = np.concatenate([z1, z1])
    off = np.array([0, 3, 6], dtype=np.int64)
    res = hyff.predict_batch('mol-flash', pos, z, off, device='cpu')
    assert res['energies'].shape == (2,)
    assert res['forces'].shape == (6, 3)
    model = hyff.load('mol-flash', device='cpu')
    e1, f1 = model.energy_forces(w1, z1)
    e2, f2 = model.energy_forces(w2, z1)
    assert abs(res['energies'][0] - e1) < 1e-5
    assert abs(res['energies'][1] - e2) < 1e-5
    assert np.allclose(res['forces'][:3], f1, atol=1e-5)
    assert np.allclose(res['forces'][3:], f2, atol=1e-5)


def test_finetune_joint_efs_mat_flash_cpu(tmp_path):
    if registry.installed('mat-flash') is None:
        pytest.skip('mat-flash not installed')
    pos, z, cell = _si_cell()
    model = hyff.load('mat-flash', device='cpu')
    frames_pos, frames_z, frames_e, frames_f, frames_c, frames_s = [], [], [], [], [], []
    rng = np.random.default_rng(7)
    for k in range(4):
        p = pos + rng.normal(0.0, 0.02, size=pos.shape)
        c = cell * (1.0 + 0.005 * (k - 1.5))
        e, f, s = model.energy_forces_stress(p, z, c)
        frames_pos.append(p)
        frames_z.append(z)
        frames_e.append(e + 0.05 * len(z))  # synthetic shifted reference energy
        frames_f.append(f * 1.02)
        frames_c.append(c)
        frames_s.append(s * 1.02)
    npz = tmp_path / 'si_efs.npz'
    np.savez(
        npz,
        positions=np.concatenate(frames_pos),
        numbers=np.concatenate(frames_z),
        offsets=np.array([0, 8, 16, 24, 32], dtype=np.int64),
        energies=np.array(frames_e),
        forces=np.concatenate(frames_f),
        cells=np.stack(frames_c),
        stresses=np.stack(frames_s),
    )
    out_dir = tmp_path / 'ft_mat_flash'
    summary = hyff.finetune(
        'mat-flash', train=npz, output=out_dir, epochs=2, valid_fraction=0.25,
        stress_weight=5.0, device='cpu', seed=0, verbose=False,
    )
    assert summary['history'][-1]['valid']['stress_mae_GPa'] >= 0.0
    # Exported weights reload cleanly and keep energy_reference!
    ft_model = hyff.load(weights=summary['best'], device='cpu')
    assert ft_model.name == 'mat-flash'
    assert ft_model._potential.model.energy_reference is not None
    e_ft, f_ft, s_ft = ft_model.energy_forces_stress(pos, z, cell)
    assert np.isfinite(e_ft) and np.isfinite(f_ft).all() and np.isfinite(s_ft).all()


def test_flagship_zero_edge_dimer_cpu():
    from hyff.models import edge_kernels
    from hyff.models.flagship.model import FlagshipPotential

    dense = torch.empty(0, 9, 9)
    comp = edge_kernels.compact(dense, lmax=2, mmax=1)
    assert comp.shape == (0, len(edge_kernels.tables(2, 1)['dense_index']))

    model = FlagshipPotential(
        lmax=2, mmax=1, hidden=16, channels=8, edge_channels=8, mlp_hidden=32,
        layers=2, cutoff=4.0, switch_width=0.5, n_rbf=8, radial_hidden=16,
        chem_dim=8, grid_ffn=False, long_range_mode='none',
    ).eval()
    pos = torch.tensor([[0.0, 0.0, 0.0], [10.0, 0.0, 0.0]], dtype=torch.float32, requires_grad=True)
    batch = {
        'positions': pos,
        'atomic_numbers': torch.tensor([1, 1], dtype=torch.long),
        'batch': torch.zeros(2, dtype=torch.long),
        'ptr': torch.tensor([0, 2], dtype=torch.long),
    }
    energy = model.energy(batch)
    grad = torch.autograd.grad(energy.sum(), pos, allow_unused=True)[0]
    forces = torch.zeros_like(pos) if grad is None else -grad
    assert torch.isfinite(energy).all()
    assert torch.isfinite(forces).all()
    assert torch.allclose(forces, torch.zeros_like(forces), atol=1e-7)


def test_calculator_preserves_compiled_engine_process_limit_error(monkeypatch):
    from hyff.engines.compiler_budget import CompiledEngineProcessLimitError

    def _refuse(*_args, **_kwargs):
        raise CompiledEngineProcessLimitError(reason='attempt_limit', route='v15_flash', used=2, limit=2)

    monkeypatch.setattr(hyff, 'create_engine', _refuse)
    calc = HyFFCalculator.__new__(HyFFCalculator)
    calc.model_name = 'mat-flash'
    calc.weights = None
    calc.options = {}
    calc._fast = calc._fast_key = calc._fast_cell = None

    with pytest.raises(CompiledEngineProcessLimitError) as caught:
        calc._build_fast(np.zeros((2, 3)), np.array([14, 14]), None, 0, 1)
    assert caught.value.reason == 'attempt_limit'
    assert isinstance(caught.value, RuntimeError)
    assert any("engine='eager'" in note for note in getattr(caught.value, '__notes__', ()))
