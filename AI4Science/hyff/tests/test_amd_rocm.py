"""Unit tests for AMD GPU / ROCm (HIP) device handling (Issue #19).

Mocks ``torch.version.hip`` so every ROCm code path can be verified deterministically
without requiring AMD hardware.
"""
from __future__ import annotations

import tempfile
import unittest
from pathlib import Path
from unittest import mock

import numpy as np
import torch

from helpers.checkpoints import random_checkpoint, random_molecules
from hyff._device import is_nvidia_cuda, is_rocm
from hyff.batch.collection import CollectionPotential
from hyff.engines import dispatch
from hyff.engines.force_engine import ForceEngine
from hyff.graph import PeriodicEdges, cell_list_edges
from hyff.lammps import HyFFLAMMPSDriver
from hyff.models import edge_kernels
from hyff.torchsim import HyFFTorchSimModel

try:
    from hyff.calculator import HyFFCalculator
    HAS_ASE = True
except ImportError:
    HAS_ASE = False


class AMDROCmTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        cls.weights = random_checkpoint(Path(cls.tmp.name) / 'start')
        cls.positions, cls.numbers = random_molecules(1, seed=11)[0]

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    def test_device_helpers_distinguish_nvidia_from_rocm(self):
        with mock.patch.object(torch.version, 'hip', None):
            self.assertFalse(is_rocm())
            self.assertFalse(is_nvidia_cuda('cpu'))
            self.assertFalse(is_nvidia_cuda(torch.device('cpu')))
            self.assertTrue(is_nvidia_cuda('cuda'))
            self.assertTrue(is_nvidia_cuda('cuda:0'))
            self.assertTrue(is_nvidia_cuda(torch.device('cuda:0')))

        with mock.patch.object(torch.version, 'hip', '7.2.0'):
            self.assertTrue(is_rocm())
            self.assertFalse(is_nvidia_cuda('cpu'))
            self.assertFalse(is_nvidia_cuda('cuda'))
            self.assertFalse(is_nvidia_cuda('cuda:0'))
            self.assertFalse(is_nvidia_cuda(torch.device('cuda:0')))

    def test_cell_list_edges_uses_cpu_fallback_on_rocm(self):
        pos = torch.as_tensor(self.positions, dtype=torch.float32)
        n = len(pos)
        batch_iso = dict(
            positions=pos,
            batch=torch.zeros(n, dtype=torch.long),
            ptr=torch.tensor([0, n], dtype=torch.long),
        )
        batch_per = dict(
            **batch_iso,
            cell=torch.eye(3, dtype=torch.float32).unsqueeze(0) * 6.0,
            pbc=torch.ones((1, 3), dtype=torch.bool),
        )

        # Simulate a CUDA-typed device under ROCm (torch.version.hip set) and verify
        # nvalchemiops is never imported/invoked.
        with mock.patch.object(torch.version, 'hip', '7.2.0'), \
             mock.patch('hyff.graph._cpu_cell_list_edges', wraps=__import__('hyff.graph', fromlist=['_cpu_cell_list_edges'])._cpu_cell_list_edges) as spy:
            edges_iso = cell_list_edges(batch_iso, 3.0)
            edges_per = cell_list_edges(batch_per, 3.0)
            self.assertEqual(spy.call_count, 2)
            self.assertEqual(edges_iso.ndim, 2)
            self.assertIsInstance(edges_per, PeriodicEdges)

        # Even if positions report device.type == 'cuda', is_nvidia_cuda returns False under HIP.
        with mock.patch.object(torch.version, 'hip', '7.2.0'):
            self.assertFalse(is_nvidia_cuda(torch.device('cuda:0')))
            self.assertFalse(edge_kernels._use_triton(pos))

    @unittest.skipUnless(HAS_ASE, 'ase is not installed')
    def test_calculator_auto_and_fast_on_rocm(self):
        with mock.patch.object(torch.version, 'hip', '7.2.0'):
            with self.assertRaisesRegex(ValueError, 'NVIDIA CUDA'):
                HyFFCalculator(weights=self.weights, engine='fast', device='cuda')
            with self.assertRaisesRegex(ValueError, 'AMD GPUs'):
                HyFFCalculator(weights=self.weights, engine='fast', device='cuda:0')
            # Auto selects eager on ROCm instead of attempting compiled CUDA engines.
            with mock.patch.object(HyFFCalculator, '_ensure_eager', return_value=None) as spy:
                calc = HyFFCalculator(weights=self.weights, engine='auto', device='cuda:0')
                self.assertEqual(calc.engine, 'eager')
                spy.assert_called_once()

    def test_torchsim_and_lammps_on_rocm(self):
        with mock.patch.object(torch.version, 'hip', '7.2.0'):
            with self.assertRaisesRegex(ValueError, 'NVIDIA CUDA'):
                HyFFTorchSimModel(weights=self.weights, device='cpu', engine='fast')
            with self.assertRaisesRegex(ValueError, 'NVIDIA CUDA'):
                HyFFTorchSimModel(weights=self.weights, device='cuda:0', engine='fast')
            with self.assertRaisesRegex(ValueError, 'NVIDIA CUDA'):
                HyFFLAMMPSDriver(weights=self.weights, type_to_atomic_number=[1, 6, 7, 8],
                                 device='cuda:0', engine='fast')
            drv = HyFFLAMMPSDriver(weights=self.weights, type_to_atomic_number=[1, 6, 7, 8],
                                   device='cuda:0', engine='auto')
            self.assertEqual(drv.engine_mode, 'eager')
            drv.close()

            # TorchSim auto on ROCm falls back to eager and disables fused Triton/CUDA-graph paths.
            with mock.patch('hyff.torchsim.load_model',
                            side_effect=lambda w, dev: __import__('hyff.weights', fromlist=['load_model']).load_model(w, 'cpu')):
                ts_mod = HyFFTorchSimModel(None, weights=self.weights, device='cuda:0', engine='auto')
                self.assertEqual(ts_mod.engine_mode, 'eager')
                self.assertIsNone(ts_mod._batched_eval)
                self.assertIsNone(ts_mod._edge_cache)
                self.assertFalse(ts_mod._can_use_fast_single(False))

    def test_dispatch_force_engine_and_batch_guards_on_rocm(self):
        with mock.patch.object(torch.version, 'hip', '7.2.0'):
            for kind in ('presto', 'v15_flash', 'v15_pro', 'reference_cuda_graph'):
                with self.assertRaisesRegex(ValueError, 'NVIDIA CUDA'):
                    dispatch.create_engine(kind, str(self.weights), self.positions.astype(np.float32), self.numbers)

            with self.assertRaisesRegex(ValueError, 'NVIDIA CUDA'):
                CollectionPotential(None, tier='presto', device='cuda:0', route='native')
            with self.assertRaisesRegex(ValueError, 'NVIDIA CUDA'):
                CollectionPotential(None, tier='presto', device='cuda:0', route='reference', backend='cuda_graph')
            # Eager reference collection is permitted on ROCm.
            cp = CollectionPotential(None, tier='presto', device='cuda:0', route='reference', backend='eager')
            self.assertEqual((cp.route, cp.backend), ('reference', 'eager'))

            # ForceEngine rejects cuda_graph/compiled on ROCm.
            from hyff.weights import load_model
            model, _ = load_model(self.weights, 'cpu')
            batch = dict(
                positions=torch.as_tensor(self.positions, dtype=torch.float32),
                atomic_numbers=torch.as_tensor(self.numbers, dtype=torch.long),
                batch=torch.zeros(len(self.numbers), dtype=torch.long),
                ptr=torch.tensor([0, len(self.numbers)], dtype=torch.long),
            )
            with self.assertRaisesRegex(ValueError, 'NVIDIA CUDA'):
                ForceEngine(model, batch, backend='cuda_graph')


if __name__ == '__main__':
    unittest.main()
