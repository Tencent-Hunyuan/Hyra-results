# TorchSim Integration

`hyff.torchsim.HyFFTorchSimModel` implements the `torch_sim.models.interface.ModelInterface`
contract for batched GPU relaxation, molecular dynamics, and high-throughput materials screening
with [TorchSim](https://github.com/TorchSim/torch-sim).

## Installation

```bash
pip install "hyff[torchsim]"
# or install torch-sim-atomistic alongside hyff
```

`torch-sim-atomistic` is an optional dependency. When installed, `HyFFTorchSimModel` subclasses
`torch_sim.models.interface.ModelInterface` directly; otherwise it falls back cleanly to
`torch.nn.Module` and accepts any duck-typed `SimState`.

## Batched GPU usage

```python
import torch
import torch_sim as ts
from ase.build import bulk
from hyff.torchsim import HyFFTorchSimModel

model = HyFFTorchSimModel(
    "mat-pro",               # or "mat-flash", "mol-pro", "mol-flash", "presto".."largo"
    device="cuda",
    dtype=torch.float32,
    compute_forces=True,
    compute_stress=True,
)

# Batch multiple crystals into one TorchSim SimState
structures = [bulk("Si", "diamond", a=5.47, cubic=True), bulk("MgO", "rocksalt", a=4.25, cubic=True)]
state = ts.io.atoms_to_state(structures, device=model.device, dtype=model.dtype)

# Single forward evaluation
results = model(state)
# results["energy"]: (n_systems,)    eV (with per-element reference energies e0)
# results["forces"]: (n_atoms, 3)    eV/A
# results["stress"]: (n_systems, 3, 3) eV/A^3 (ASE sign +(1/V) dE/depsilon)

# Batched variable-cell relaxation with TorchSim autobatcher
relaxed = ts.optimize(
    system=structures,
    model=model,
    optimizer=ts.Optimizer.fire,
    init_kwargs=dict(cell_filter=ts.CellFilter.frechet),
    autobatcher=True,
)
```

## Execution modes and GPU performance

`HyFFTorchSimModel` accepts `engine="auto"` (default), `"fast"`, or `"eager"`, plus an optional
`precision` override (`"fp16"` / `"fp32"` for Pro, `"tf32x3"` / `"fp32"` for Flash):

- **Single-system MD and relaxation (`n_systems == 1`, CUDA)**: Under `engine="auto"`, the first
  evaluation of a new system runs immediately without compilation overhead (keeping one-shot calls
  and `validate_model_outputs` fast), and the second consecutive evaluation of the same topology
  automatically promotes to the compiled CUDA-graphed HyFF engine with zero CPU-GPU round trips and
  in-place dynamic cell updates (`NVE`, `NVT`, `NPT`, and `FrechetCellFilter`). Pass
  `engine="fast"` to promote on the first call.
- **Batched multi-system evaluation (`n_systems > 1`, CUDA)**: Uses fused Triton/Tensor-Core
  interaction kernels (for Pro models, with FP32 parity) and Verlet-cached GPU neighbor lists,
  with zero recompilation when batch sizes change.

Measured end-to-end on one NVIDIA H20 (Si-2048, 2,048 atoms, `torch-sim-atomistic 0.6.2`):

| Workload | `mat-flash` | `mat-pro` |
|---|---:|---:|
| Native `hyff.Simulation` (GPU NVE, reference) | 0.38 ms/step | 41.9 ms/step |
| TorchSim NVE (`ts.integrate`, `stress=False`) | 1.16 ms/step | 45.1 ms/step |
| TorchSim NPT (`npt_langevin_isotropic`, variable cell) | 3.17 ms/step | 49.0 ms/step |
| TorchSim FIRE + `FrechetCellFilter` | 7.90 ms/step | 53.6 ms/step |
| TorchSim Batched `64 × Si-8` (`stress=True`) | 38.6 ms/batch (0.60 ms/crystal) | 53.5 ms/batch (0.84 ms/crystal) |

For sub-millisecond `mat-flash` runs, the HyFF model itself takes `0.53 ms/step` (NVE) / `0.64 ms/step`
(with stress); the remaining wall time in NPT and `FrechetCellFilter` is TorchSim's Python/PyTorch
integrator and matrix-exponential filter overhead. Call `model.close()` when finished to release
captured CUDA graphs.

## Contract guarantees

- **Cell convention**: TorchSim stores lattice vectors as **columns** in `state.cell`. `HyFFTorchSimModel`
  reads `state.row_vector_cell.contiguous()` (or `state.cell.mT.contiguous()`) so row-vector HyFF
  geometry and stress tensors match TorchSim's convention exactly.
- **Non-monotonic `system_idx`**: Atoms belonging to interleaved systems are stably sorted for
  graph construction and forces are restored to the original atom ordering.
- **Mixed periodic / isolated batches**: Systems with `pbc=False` receive exact zero `(3, 3)` stress
  tensors while periodic systems receive analytical symmetric strain derivatives.
- **Autobatcher scaling**: Exposes `memory_scales_with = "n_atoms_x_density"` for TorchSim's
  `BinningAutoBatcher`.
- **Detached outputs**: All returned tensors are detached on `model.device` with `model.dtype`.
- **Fine-tuned checkpoints**: Pass `weights="path/to/ft/best"` to run fine-tuned models directly in TorchSim.
