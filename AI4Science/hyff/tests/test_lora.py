"""CPU tests for native LoRA fine-tuning and lossless checkpoint merging (Issue #17).

Covers Gen-1 (presto), v1.5 Flash (RankedElementSwiGLU), and v1.5 Pro (EqLinear + SO2Linear + Linear):
- zero-init identity before training
- strict base-weight freezing & target pattern filtering
- element-offset refit delta persistence inside lightweight adapters
- exact lossless merge (energy, forces, periodic stress)
- exact O(3)/SE(3) rotation and translation equivariance of LoRA-adapted models
- resume (bit-for-bit) and EMA
- hyff.load(..., adapter=...), HyFFCalculator(..., adapter=...), and CLI hyff finetune / hyff merge-lora
"""
from __future__ import annotations

import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

import numpy as np
import torch
from safetensors.torch import load_file, save_file

from helpers.checkpoints import random_checkpoint, random_molecules
from hyff import finetuning as ft
from hyff import lora
from hyff.models.factory import build_model
from hyff.weights import _model_spec, load_model

ROOT = Path(__file__).resolve().parents[1]
PACKAGE_CKPTS = ROOT / 'src' / 'hyff' / 'checkpoints'

try:
    from ase import Atoms
    from hyff.calculator import HyFFCalculator
    HAS_ASE = True
except ImportError:
    HAS_ASE = False


def _tiny_v15_checkpoint(directory: Path, kind: str, seed: int = 0) -> Path:
    """Write a fast, small randomly initialized v1.5 Flash or Pro checkpoint for CPU unit tests."""
    directory = Path(directory)
    directory.mkdir(parents=True, exist_ok=True)
    if kind == 'flash':
        spec = json.loads((PACKAGE_CKPTS / 'mat-flash' / 'weights.json').read_text())
        spec.pop('weights_sha256', None)
        spec.pop('energy_reference', None)
        cfg = dict(spec['model_config'])
        cfg.update(
            hidden=32, tensor_hidden=8, mlp_hidden=32, chem_dim=16, n_rbf=8,
            radial_hidden=16, radial_depth=1, radial_species=0,
            block_kinds=['rich', 'rich'], layer_cutoffs=[5.0, 5.0], block_switch=[1.0, 1.0],
            block_edge_hidden=[8, 8], readout_blocks=[0, 1],
            efm_blocks=[], angular_blocks=[], gram_blocks=[],
            expert_rank=8, use_long_range=False, max_z=16,
        )
        spec['model_config'] = cfg
    elif kind == 'pro':
        spec = json.loads((PACKAGE_CKPTS / 'mat-pro' / 'weights.json').read_text())
        spec.pop('weights_sha256', None)
        spec.pop('energy_reference', None)
        cfg = dict(spec['model_config'])
        cfg.update(
            lmax=2, mmax=1, hidden=32, channels=8, edge_channels=8, mlp_hidden=32,
            layers=2, layer_cutoffs=[5.0, 5.0], cutoff=5.0, n_rbf=8, radial_hidden=16,
            chem_dim=16, attention=True, attn_heads=2, attn_dim=8,
            grid_ffn=True, ffn_channels=8, long_range_mode='none', max_z=16,
        )
        spec['model_config'] = cfg
    else:
        raise ValueError(kind)

    torch.manual_seed(seed)
    model = build_model(_model_spec(spec))
    save_file({k: v.contiguous().clone() for k, v in model.state_dict().items()},
              str(directory / 'weights.safetensors'))
    (directory / 'weights.json').write_text(json.dumps(spec))
    return directory / 'weights.safetensors'


def _labelled_npz(path: Path, weights: Path, molecules, *, shifts=None, periodic=False, extra_spring=False, seed=0):
    import hyff
    model = hyff.load(weights=weights, device='cpu')
    rng = np.random.default_rng(seed)
    positions, numbers, energies, forces, cells, stresses = [], [], [], [], [], []
    for x, z in molecules:
        cell = np.eye(3) * 7.5 if periodic else None
        pos = x + 2.0 if periodic else x
        if periodic:
            e, f, s = model.energy_forces_stress(pos, z, cell)
        else:
            e, f = model.energy_forces(pos, z, None)
            s = np.zeros(6, dtype=np.float64)
        if extra_spring:
            d = pos[None] - pos[:, None]
            r = np.linalg.norm(d, axis=-1)
            i, j = np.triu_indices(len(pos), 1)
            keep = r[i, j] < 2.2
            i, j = i[keep], j[keep]
            e += float(0.5 * 2.0 * np.sum((r[i, j] - 1.3) ** 2))
            g = (2.0 * (r[i, j] - 1.3) / r[i, j])[:, None] * d[i, j]
            df = np.zeros_like(pos)
            np.add.at(df, j, -g)
            np.add.at(df, i, g)
            f = f + df
        e += sum((shifts or {}).get(int(a), 0.0) for a in z) + rng.normal(scale=0.005)
        positions.append(pos)
        numbers.append(z)
        energies.append(e)
        forces.append(f + rng.normal(scale=0.002, size=f.shape))
        cells.append(cell if cell is not None else np.zeros((3, 3)))
        stresses.append(s)
    arrays = dict(
        positions=np.concatenate(positions),
        numbers=np.concatenate(numbers),
        offsets=np.concatenate([[0], np.cumsum([len(z) for z in numbers])]),
        energies=np.array(energies),
        forces=np.concatenate(forces),
    )
    if periodic:
        arrays['cells'] = np.array(cells)
        arrays['stresses'] = np.array(stresses)
    np.savez(path, **arrays)
    return path


def _random_rotation(seed=42) -> np.ndarray:
    rng = np.random.default_rng(seed)
    q, r = np.linalg.qr(rng.normal(size=(3, 3)))
    q *= np.sign(np.diag(r))
    if np.linalg.det(q) < 0:
        q[:, 0] *= -1
    return q


def _cli(*args, cwd=None):
    env = dict(os.environ)
    if env.get('HYFF_TEST_INSTALLED') != '1':
        env['PYTHONPATH'] = os.pathsep.join([str(ROOT / 'src'), env.get('PYTHONPATH', '')])
    return subprocess.run([sys.executable, '-m', 'hyff', *args], capture_output=True, text=True,
                          env=env, cwd=cwd)


class LoRATests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name)
        self.presto_weights = random_checkpoint(self.root / 'presto_base', seed=0)
        self.molecules = random_molecules(18, seed=7)

    def tearDown(self):
        self.tmp.cleanup()

    def test_zero_init_identity_and_equivariance_all_families(self):
        """Fresh LoRA wrappers match the base model to FP32 tolerance and preserve exact SE(3) equivariance."""
        flash_w = _tiny_v15_checkpoint(self.root / 'flash_base', 'flash', seed=1)
        pro_w = _tiny_v15_checkpoint(self.root / 'pro_base', 'pro', seed=2)
        rot = _random_rotation(seed=9)
        x, z = self.molecules[0]
        cell = np.eye(3) * 7.5

        for label, ckpt, expected_kinds in (
            ('presto', self.presto_weights, {'linear'}),
            ('flash', flash_w, {'linear', 'element_swiglu'}),
            ('pro', pro_w, {'linear', 'eq_linear', 'so2_linear'}),
        ):
            with self.subTest(family=label):
                base_m, _ = load_model(ckpt, 'cpu')
                lora_m, _ = load_model(ckpt, 'cpu')
                info = lora.apply_lora(lora_m, rank=4, alpha=8.0, seed=0)
                self.assertTrue(expected_kinds.issubset(set(info['modules'].values())))

                from hyff.engines.reference import system_batch
                from hyff.graph import energy_forces_stress

                b = system_batch(x + 2.0, z, cell, 0.0, 1, 'cpu')
                e0, f0, s0 = energy_forces_stress(base_m, b)
                e1, f1, s1 = energy_forces_stress(lora_m, b)
                self.assertAlmostEqual(float(e0.item()), float(e1.item()), delta=1e-6)
                np.testing.assert_allclose(f0.detach().numpy(), f1.detach().numpy(), atol=1e-6)
                np.testing.assert_allclose(s0.detach().numpy(), s1.detach().numpy(), atol=1e-6)

                # Populate non-zero LoRA B weights and verify exact SE(3) rotation/translation equivariance
                # AND exact lossless in-place merge parity.
                gen = torch.Generator().manual_seed(123)
                with torch.no_grad():
                    for pn, p in lora_m.named_parameters():
                        if p.requires_grad and 'lora_B' in pn:
                            p.normal_(mean=0.0, std=0.05, generator=gen)

                b_iso = system_batch(x, z, None, 0.0, 1, 'cpu')
                b_rot = system_batch(x @ rot.T + np.array([1.7, -2.3, 0.9]), z, None, 0.0, 1, 'cpu')
                from hyff.graph import energy_forces
                ea, fa = energy_forces(lora_m, b_iso)
                eb, fb = energy_forces(lora_m, b_rot)
                self.assertAlmostEqual(float(ea.item()), float(eb.item()), delta=1e-4)
                np.testing.assert_allclose(fb.detach().numpy(), fa.detach().numpy() @ rot.T, atol=2e-4)

                # Periodic E+F+S before vs after lossless merge
                ep, fp, sp = energy_forces_stress(lora_m, b)
                n_merged = lora.merge_lora_in_place(lora_m)
                self.assertEqual(n_merged, len(info['modules']))
                self.assertEqual(len(lora.lora_modules(lora_m)), 0)
                self.assertEqual(set(lora_m.state_dict()), set(base_m.state_dict()))
                em, fm, sm = energy_forces_stress(lora_m, b)
                self.assertAlmostEqual(float(ep.item()), float(em.item()), delta=1e-5)
                np.testing.assert_allclose(fp.detach().numpy(), fm.detach().numpy(), atol=1e-5)
                np.testing.assert_allclose(sp.detach().numpy(), sm.detach().numpy(), atol=1e-5)

    def test_finetune_lora_freezes_base_saves_lightweight_adapter_and_merges_losslessly(self):
        import hyff
        shifts = {1: -12.5, 6: -840.2, 7: -1120.7, 8: -1650.1}
        data = _labelled_npz(
            self.root / 'train.npz', self.presto_weights, random_molecules(32, seed=4),
            shifts=shifts, periodic=True, extra_spring=True,
        )
        base_before = load_file(str(self.presto_weights))

        summary = ft.finetune(
            train=data,
            weights=self.presto_weights,
            output=self.root / 'ft_lora',
            device='cpu',
            batch_atoms=48,
            epochs=5,
            lr=1e-3,
            valid_fraction=0.25,
            lora_rank=4,
            lora_alpha=4.0,
            lora_targets=['readouts.*', 'blocks.0.*'],
            stress_weight=1.0,
            merge_lora=True,
            verbose=False,
        )
        self.assertEqual(summary['mode'], 'lora')
        self.assertEqual(summary['lora']['rank'], 4)
        self.assertEqual(summary['lora']['alpha'], 4.0)
        self.assertLess(summary['trainable_parameters'], summary['total_parameters'])
        self.assertLess(summary['history'][summary['best_epoch']]['valid']['loss'],
                        summary['history'][0]['valid']['loss'])

        best_dir = Path(summary['best'])
        self.assertTrue((best_dir / 'adapter.safetensors').is_file())
        self.assertTrue((best_dir / 'adapter.json').is_file())
        self.assertFalse((best_dir / 'weights.safetensors').exists())
        # Adapter file must be strictly smaller than the full base checkpoint.
        self.assertLess((best_dir / 'adapter.safetensors').stat().st_size,
                        self.presto_weights.stat().st_size)

        # Passing an adapter directory to weights= raises a clear actionable error.
        with self.assertRaisesRegex(ValueError, 'LoRA adapter'):
            hyff.load(weights=best_dir, device='cpu')

        # Standalone merge_lora reproduces best_merged/ and matches adapter-loaded model identically.
        merged_dir = hyff.merge_lora(best_dir, self.root / 'merged_standalone', weights=self.presto_weights)
        self.assertTrue((merged_dir / 'weights.safetensors').is_file())
        self.assertTrue((merged_dir / 'weights.json').is_file())

        # Base weights on disk are untouched, and ONLY adapted layers + element_offset changed in merged weights.
        base_now = load_file(str(self.presto_weights))
        self.assertTrue(all(torch.equal(base_before[k], base_now[k]) for k in base_before))
        merged_tensors = load_file(str(merged_dir / 'weights.safetensors'))
        changed = [k for k in base_before if not torch.equal(base_before[k], merged_tensors[k])]
        self.assertTrue(changed)
        self.assertIn('element_offset.weight', changed)
        for k in changed:
            self.assertTrue(
                k == 'element_offset.weight' or k.startswith('readouts.') or k.startswith('blocks.0.'),
                f'Unexpected modified weight: {k}',
            )

        # Verify exact parity between:
        #   (a) hyff.load(weights=base, adapter=best_dir)
        #   (b) hyff.load(weights=merged_dir)
        #   (c) hyff.load(weights=summary['best_merged'])
        m_adapter = hyff.load(weights=self.presto_weights, adapter=best_dir, device='cpu')
        m_merged = hyff.load(weights=merged_dir, device='cpu')
        m_auto = hyff.load(weights=summary['best_merged'], device='cpu')
        x, z = self.molecules[0]
        cell = np.eye(3) * 7.5
        e_a, f_a, s_a = m_adapter.energy_forces_stress(x + 2.0, z, cell)
        e_m, f_m, s_m = m_merged.energy_forces_stress(x + 2.0, z, cell)
        e_u, f_u, s_u = m_auto.energy_forces_stress(x + 2.0, z, cell)
        self.assertAlmostEqual(e_a, e_m, places=10)
        self.assertAlmostEqual(e_a, e_u, places=10)
        np.testing.assert_allclose(f_a, f_m, atol=1e-7)
        np.testing.assert_allclose(s_a, s_m, atol=1e-7)

        # Merging onto a mismatched base checkpoint is rejected when check_base=True.
        other_base = random_checkpoint(self.root / 'other_base', seed=99)
        with self.assertRaisesRegex(ValueError, 'base checkpoint'):
            hyff.merge_lora(best_dir, self.root / 'bad_merge', weights=other_base)

        # Model loaded with unmerged adapter rejects create_engine with a clear message.
        with self.assertRaisesRegex(ValueError, 'merge_lora'):
            m_adapter.create_engine(x, z)

        if HAS_ASE:
            atoms = Atoms(numbers=z, positions=x + 2.0, cell=cell, pbc=True)
            atoms.calc = HyFFCalculator(weights=self.presto_weights, adapter=best_dir, device='cpu')
            self.assertAlmostEqual(atoms.get_potential_energy(), e_m, places=9)
            np.testing.assert_allclose(atoms.get_forces(), f_m, atol=1e-6)
            np.testing.assert_allclose(atoms.get_stress(), s_m, atol=1e-6)
            with self.assertRaisesRegex(ValueError, 'merge_lora'):
                HyFFCalculator(weights=self.presto_weights, adapter=best_dir, engine='fast', device='cuda')

    def test_finetune_lora_flash_and_pro_end_to_end(self):
        import hyff
        for kind in ('flash', 'pro'):
            with self.subTest(kind=kind):
                ckpt = _tiny_v15_checkpoint(self.root / f'{kind}_base', kind, seed=5)
                data = _labelled_npz(
                    self.root / f'{kind}_train.npz', ckpt, self.molecules[:10],
                    shifts={1: -5.0, 6: -20.0}, periodic=True, extra_spring=True,
                )
                summary = ft.finetune(
                    train=data,
                    weights=ckpt,
                    output=self.root / f'ft_{kind}',
                    device='cpu',
                    batch_atoms=48,
                    epochs=2,
                    lr=2e-3,
                    valid_fraction=0.2,
                    lora_rank=4,
                    lora_dropout=0.05,
                    stress_weight=1.0,
                    verbose=False,
                )
                merged = hyff.merge_lora(summary['best'], self.root / f'merged_{kind}', weights=ckpt)
                m_adp = hyff.load(weights=ckpt, adapter=summary['best'], device='cpu')
                m_mrg = hyff.load(weights=merged, device='cpu')
                x, z = self.molecules[0]
                cell = np.eye(3) * 7.5
                e1, f1, s1 = m_adp.energy_forces_stress(x + 2.0, z, cell)
                e2, f2, s2 = m_mrg.energy_forces_stress(x + 2.0, z, cell)
                self.assertAlmostEqual(e1, e2, delta=1e-5)
                np.testing.assert_allclose(f1, f2, atol=1e-5)
                np.testing.assert_allclose(s1, s2, atol=1e-5)

    def test_lora_resume_bit_for_bit_and_ema(self):
        data = _labelled_npz(self.root / 'train.npz', self.presto_weights, self.molecules)
        common = dict(
            train=str(data), weights=str(self.presto_weights), device='cpu',
            batch_atoms=48, epochs=3, valid_fraction=0.25, lora_rank=4, lr=1e-3,
        )
        straight = ft.finetune(output=str(self.root / 'straight'), verbose=False, **common)

        class Interrupted(ft.FineTune):
            def save_checkpoint(self):
                super().save_checkpoint()
                if self.epoch == 1:
                    raise KeyboardInterrupt

        cfg = ft.FineTuneConfig(output=str(self.root / 'resumed'), **common)
        with self.assertRaises(KeyboardInterrupt):
            Interrupted(cfg, verbose=False).run()
        # Resuming with mismatched lora_rank must fail loudly.
        bad_cfg = ft.FineTuneConfig(output=str(self.root / 'resumed'), **{**common, 'lora_rank': 8, 'resume': True})
        with self.assertRaisesRegex(ValueError, 'LoRA settings'):
            ft.FineTune(bad_cfg, verbose=False).run()
        cfg.resume = True
        resumed = ft.FineTune(cfg, verbose=False).run()
        a = load_file(str(Path(straight['final']) / 'adapter.safetensors'))
        b = load_file(str(Path(resumed['final']) / 'adapter.safetensors'))
        self.assertEqual(set(a), set(b))
        self.assertTrue(all(torch.equal(a[k], b[k]) for k in a))

        # EMA with LoRA exports averaged adapter tensors distinct from non-EMA.
        ema_run = ft.finetune(output=str(self.root / 'ema'), ema_decay=0.8, verbose=False, **common)
        c = load_file(str(Path(ema_run['final']) / 'adapter.safetensors'))
        self.assertTrue(any(not torch.equal(a[k], c[k]) for k in a if 'lora_B' in k))

    def test_lora_config_validation_and_cli(self):
        for opts, msg in (
            (dict(lora_rank=0), 'lora_rank'),
            (dict(lora_rank=True), 'lora_rank'),
            (dict(lora_rank=4, lora_alpha=0.0), 'lora_alpha'),
            (dict(lora_rank=4, lora_dropout=1.0), 'lora_dropout'),
            (dict(lora_rank=4, train_only=['readouts.*']), 'lora_targets'),
            (dict(lora_alpha=8.0), 'lora_rank'),
            (dict(lora_targets=['readouts.*']), 'lora_rank'),
            (dict(merge_lora=True), 'lora_rank'),
        ):
            with self.subTest(opts=opts), self.assertRaisesRegex(ValueError, msg):
                ft.FineTuneConfig(train='x.npz', **opts)

        # CLI --help and end-to-end hyff finetune --lora-rank + hyff merge-lora + --list-parameters
        self.assertEqual(_cli('merge-lora', '--help').returncode, 0)
        lp = _cli('finetune', '--weights', str(self.presto_weights), '--lora-rank', '4', '--list-parameters')
        self.assertEqual(lp.returncode, 0, lp.stderr)
        self.assertIn('LoRA params', lp.stdout)

        data = _labelled_npz(self.root / 'cli.npz', self.presto_weights, self.molecules[:10])
        ft_out = self.root / 'cli_ft'
        run_ft = _cli(
            'finetune', '--weights', str(self.presto_weights), '--train', str(data),
            '--output', str(ft_out), '--device', 'cpu', '--epochs', '2', '--batch-atoms', '48',
            '--lora-rank', '4', '--lora-targets', 'readouts.*',
        )
        self.assertEqual(run_ft.returncode, 0, run_ft.stderr)
        merged_out = self.root / 'cli_merged'
        run_mg = _cli(
            'merge-lora', '--adapter', str(ft_out / 'best'),
            '--weights', str(self.presto_weights), '--output', str(merged_out),
        )
        self.assertEqual(run_mg.returncode, 0, run_mg.stderr)
        info = json.loads(run_mg.stdout.strip().splitlines()[-1])
        self.assertEqual(Path(info['output']), merged_out)
        self.assertTrue((merged_out / 'weights.safetensors').is_file())


if __name__ == '__main__':
    unittest.main()
