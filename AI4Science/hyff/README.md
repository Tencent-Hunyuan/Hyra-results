# HyFF

This directory contains Hyra's HyFF force fields and the `hyff` Python package for
single-structure inference, stress calculation, molecular dynamics, batched prediction and
fine-tuning. The family consists of five molecular models introduced in HyFF V1 (`presto`, `vivace`,
`moderato`, `andante`, `largo`; 2.3 M to 1.2 B parameters, 83 elements H to Bi, trained on OMol25)
and four primary models added in HyFF V1.5: `mol-flash` and `mol-pro` for molecules (OMol25), and
`mat-flash` and `mat-pro` for inorganic materials (OMat24, MPtrj, sAlex and MDR Phonon PBE;
elements H to Pu). Two OMat24-only Stage-1 pretrained materials checkpoints (`mat-flash-omat` and
`mat-pro-omat`) are released alongside them. The technical report calls the primary V1.5 models
Mol-Flash-V1.5, Mol-Pro-V1.5, Mat-Flash-V1.5 and Mat-Pro-V1.5. All eleven models are selectable by
name through the same Python API and CLI.

Technical report: [paper/HyFF_Technical_Report.pdf](paper/HyFF_Technical_Report.pdf).

## Recorded results

### Molecules (OMol25)

| Model | Version | Parameters | Active per atom | ms/step | ns/day | Force MAE (meV/Å) | Energy MAE (meV/atom) | Download |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| `presto` | V1 | 2.31 M | 0.05 M | 0.71 | 121 | 47.7 | 5.78 | 9.3 MB |
| `vivace` | V1 | 6.66 M | 0.16 M | 1.27 | 68 | 33.5 | 4.36 | 26.7 MB |
| `moderato` | V1 | 34.8 M | 0.83 M | 4.04 | 21 | 16.5 | 1.36 | 139 MB |
| `andante` | V1 | 175 M | 5.0 M | 29.5 | 2.9 | 7.65 | 0.620 | 700 MB |
| `largo` | V1 | 1.20 B | 34 M | 123 | 0.70 | 5.79 | 0.364 | 4.81 GB |
| `mol-flash` | V1.5 | 3.69 M | 0.19 M | 0.518 | 83.4 | 39.5 | 3.86 | 14.8 MB |
| `mol-pro` | V1.5 | 24.4 M | 24.4 M | 77.0 | 0.56 | 4.57 | 0.357 | 97.5 MB |

Speed: molecular dynamics of a 2,586-atom solvated system on one NVIDIA H20, including
neighbour-list rebuilds (`presto`–`largo`: chorismate in water, 1 fs NVE with bond constraints;
`mol-flash` and `mol-pro`: the same composition without constraints, 0.5 fs NVE,
`examples/relaxed-water2586.npz`; on this unconstrained system `presto` takes 0.562 ms/step and
`largo` 120.2 ms/step). Accuracy: the full OMol25
validation set (2,762,021 structures) in FP32, using atom-weighted energy MAE
($\sum|\Delta E_i|/\sum N_i$; under the frame-weighted OMol25 Table 18 convention, `mol-pro`
reaches 0.588, `largo` 0.633, and `mol-flash` 5.19 meV/atom). Compared with external baselines
in the same setting, `andante` matches UMA-S-1.2 force error (7.65 vs. 7.55 meV/Å) at 29× its
speed, and `mol-pro` reaches 4.57 meV/Å force MAE and 0.357 meV/atom energy MAE (vs. 4.96 and
0.380 for DPA4-Pro) at 15.5× its speed.

### Materials (Matbench Discovery)

| Model | Version | Parameters | WBM F1 (unique) | WBM MAE (meV/atom) | $\kappa_{103}$ SRME | CPS (full / card) | Si-2048 (ms/step) | Quat-2160 (ms/step) | Download |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `mat-flash` | V1.5 | 2.97 M | 0.843 | 28 | 0.5135 | 0.79172 / 0.79190 | 0.398 (`108 ns/d`) | 0.516 (`84 ns/d`) | 11.9 MB |
| `mat-pro` | V1.5 | 24.4 M | 0.941 | 16 | 0.0800 | 0.93760 / 0.93778 | 42.0 (`1.03 ns/d`) | 50.1 (`0.86 ns/d`) | 97.5 MB |

These are our own evaluations with the Matbench Discovery protocol, in FP32, across all 256,963
WBM crystal relaxations (215,488 unique prototypes) and 103 PhononDB thermal-conductivity
calculations ($\kappa_{103}$); the models have not yet been submitted to the leaderboard. The
geometry term is scored with the `pymatgen` `StructureMatcher`; scored the same way, the best
published model, `DPA-4.1-Max-OAM-PFT`, reaches 0.93747 full / 0.93766 card (published 0.93757 /
0.93776), so `mat-pro` is on par with it. WBM and PhononDB results informed the selection of the
released materials checkpoints. See [docs/matbench.md](docs/matbench.md). Speed is unconstrained
0.5 fs NVE on one NVIDIA H20: `DPA-4.1-Max` runs Si-2048 in 3,183 ms/step in its fastest (TF32)
configuration, 76× slower than `mat-pro`; with FP32-accurate arithmetic on both, 3,538 vs.
52.2 ms/step (68×). `DPA-4.1C-Air` runs in 0.859 ms/step at 0.75071 CPS, 2.2× slower than
`mat-flash`.

The two OMat24-pretrained materials checkpoints (`mat-flash-omat`, `mat-pro-omat`; same
architectures and MD speeds as `mat-flash` and `mat-pro`, with $C^2$ cutoff switching and OMat24
atomic energy references) are evaluated in FP32 on the full OMat24 validation set (1,025,361
structures, 19.23 M atoms; see Appendix B of the technical report):

| Model | Parameters | Energy MAE (meV/atom) | Force MAE (meV/Å) | Force cosine | Stress MAE (meV/Å³, 9-comp / 6-comp) | Download |
|---|---:|---:|---:|---:|---:|---:|
| `mat-flash-omat` | 2.97 M | 20.55 | 97.05 | 0.9628 | 3.62 / 4.68 (0.580 / 0.749 GPa) | 11.9 MB |
| `mat-pro-omat` | 24.4 M | 12.26 | 46.06 | 0.9859 | 2.53 / 3.39 (0.405 / 0.543 GPa) | 97.5 MB |

Hardware and software: all results were recorded on NVIDIA H20 GPUs (sm_90) with Python 3.12,
torch 2.7.1 (CUDA 12.x) and triton 3.3.1 (`constraints.txt`). Other GPUs are untested.

## Method

All models are smooth, conservative message-passing potentials whose forces and periodic stresses
are exact negative gradients of the energy. In HyFF V1 (`presto`–`largo`), atoms carry
scalar, vector and rank-2 Cartesian tensor features ($\ell \le 2$), messages are switched off
smoothly at per-layer cutoffs, and per-element expert networks update atom features. `presto`,
`vivace` and `moderato` scale this base model across 2 to 4 blocks (4.5 to 8 Å cutoff); `andante`
and `largo` add edge-frame-mixing (EFM) blocks, and `largo` adds global charge/spin attention and
a latent-charge electrostatic term ([docs/largo.md](docs/largo.md)).

HyFF V1.5 adds two tiers. `mat-flash` and `mol-flash` use four tabulated-spline
Cartesian blocks (with $C^3$-continuous switching and ZBL short-range repulsion for materials)
for sub-millisecond MD. `mat-pro` and `mol-pro` use a compact 24.4 M-parameter six-layer
$l_{\max}=5, m_{\max}=2$ SO(3)/SO(2) architecture with antipodal spherical-grid FFNs and physical
long-range interactions (Ewald/SPME for periodic crystals; charge equilibration, dipoles and
dispersion for molecules).

The package evaluates all models with fused Triton kernels captured in CUDA graphs and integrates
MD on the GPU in FP64. Every model uses one default configuration for MD (`tf32x3` for
`presto`/`vivace`/`moderato`/`largo`/`mat-flash`/`mol-flash`, `fp32` for `andante`, and `fp16`
Tensor Core inputs with FP32 accumulation for `mat-pro`/`mol-pro`), while `hyff.load` and eager
evaluators run in native FP32 for single-point, relaxation and anharmonic phonon calculations.
See [docs/performance.md](docs/performance.md).

## Run

Linux with an NVIDIA GPU and CUDA for fast engines and MD; AMD GPUs (ROCm) and CPU run eager inference, ASE/TorchSim/LAMMPS, and fine-tuning.
Python 3.11 or newer.

```bash
pip install "git+https://github.com/Tencent-Hunyuan/Hyra-results.git#subdirectory=AI4Science/hyff" \
    -c https://raw.githubusercontent.com/Tencent-Hunyuan/Hyra-results/main/AI4Science/hyff/constraints.txt
hyff models                           # sizes, domains, and install status for all eleven models
hyff download presto                  # optional: fetch weights ahead of time (or: hyff download all)
```

Model weights are assets of the `hyff-v0.2.0` release of this repository, which holds the weights
of all eleven models, and are not part of the package. On first use of a model (`hyff.load`, `hyff.Simulation`, `hyff.predict_batch`, the CLI)
HyFF downloads its weights into `$HYFF_HOME/checkpoints` (default `~/.cache/hyff/checkpoints`),
resuming interrupted downloads and checking every file against the sha256 in the package's
checkpoint index. Installed weights are used without network access. `HYFF_MIRROR=<URL or directory>`
downloads the same file names from another location. Any model can also be loaded from an explicit
`weights=` checkpoint: a `.safetensors` file with its sibling `.json`, a sharded
`.safetensors.index.json` with its shards, or a directory holding one. The first MD step on a new
system compiles kernels; this takes from seconds (`presto`, `mat-flash`) to minutes (`largo`).

## Inference

```python
import numpy as np
import hyff

model = hyff.load("presto", device="cpu")          # or "mat-pro", "mol-pro", "mat-flash", ...
positions = np.array([[0., 0., 0.], [0.9572, 0., 0.], [-0.24, 0.927, 0.]])   # Å
energy, forces = model.energy_forces(positions, [8, 1, 1], cell=None, charge=0, multiplicity=1)
```

Energies are in eV and forces in eV/Å. For periodic structures, `energy_forces_stress` also
returns the analytical Cauchy stress tensor in eV/Å³ (ASE Voigt convention; see
[docs/stress.md](docs/stress.md)):

```python
model = hyff.load("mat-pro", device="cuda")
energy, forces, stress = model.energy_forces_stress(positions, numbers, cell)
```

For repeated evaluations of one fixed-cell system on a GPU, use an engine:

```python
with hyff.create_engine("andante", positions, numbers, cell) as engine:
    energy, forces = engine.energy_forces(new_positions)
```

Command line: `hyff infer --model presto --system input.npz --output out.npz` (add `--stress` for
periodic stress and virial output).

## Molecular dynamics

```python
sim = hyff.Simulation("system.npz", model="presto", steps=10000, timestep_fs=1.0,
                      temperature_K=300, tau_ps=0.5, output="run/")
result = sim.run()             # also usable as a context manager
print(result["ms_per_step"], result["ns_per_day"])
```

```bash
hyff md --model presto --system system.npz --output run/ --steps 10000 --tau-ps 0.5
```

`tau_ps=0` runs NVE. The output directory receives `result.json` (timings, energy trace),
`final_state.npz` (restart) and trajectory frames.
MD runs NVE, NVT (Bussi thermostat) or NPT (Monte Carlo barostat, `pressure_bar=1.0`) in a periodic
cell, with bond constraints or flexible (no constraints, 0.5 fs). Ready-to-run crystal and water
fixtures are included under `examples/`. See [docs/md.md](docs/md.md) for thermostat, barostat,
constraints, hydrogen mass repartitioning, restarts and periodic recentering.

## Batched inference

```python
result = hyff.predict_batch("vivace", positions, numbers, offsets, charge, multiplicity)
result["energies"], result["forces"]
```

`positions` and `numbers` concatenate all molecules and `offsets` (M+1) marks their boundaries.
CLI: `hyff predict --model vivace --system collection.npz --output predictions.npz`.
See [docs/batch.md](docs/batch.md).

## ASE calculator, TorchSim and LAMMPS

```python
from ase.filters import FrechetCellFilter
from ase.optimize import BFGS
from hyff.calculator import HyFFCalculator      # needs ase

atoms.calc = HyFFCalculator("mat-pro")          # charge and multiplicity from atoms.info
atoms.get_potential_energy(), atoms.get_forces(), atoms.get_stress()
BFGS(FrechetCellFilter(atoms)).run(fmax=1e-4)
```

`HyFFCalculator` supports isolated or periodic systems, analytical stress, and variable-cell filters
backed by CUDA-graphed single-step engines with in-place cell updates (`engine="auto"`), or
`engine="eager"` for sweeping many distinct structures and phonon finite differences. For production
MD use `hyff.Simulation`, which keeps the integration loop on the GPU; ASE-driven MD moves positions
and forces between GPU and CPU each step (~0.5–0.7 ms/step on ~2,000 atoms). See [docs/ase.md](docs/ase.md).

- **TorchSim**: `hyff.torchsim.HyFFTorchSimModel` implements `ModelInterface` with automatic
  CUDA-graph promotion for single-system MD/NPT/relaxation and fused GPU batched evaluation
  ([docs/torchsim.md](docs/torchsim.md)).
- **LAMMPS**: `hyff.lammps.HyFFLAMMPSDriver` provides a CUDA-graphed `fix external pf/callback`
  bridge in `units metal` with energy, forces, virials, and in-place NPT cell updates
  ([docs/lammps.md](docs/lammps.md)).

## Fine-tuning

```python
summary = hyff.finetune("presto", train="train.extxyz", output="ft/", epochs=20)
model = hyff.load(weights=summary["best"])      # also hyff.Simulation(..., weights=...)
```

CLI: `hyff finetune --model presto --train train.extxyz --output ft/`. Trains any of the eleven
models on reference energies, forces and optional stresses/virials (`--stress-weight`,
`--stress-key`, `--virial-key`), with per-element energy offsets refitted first, optional
parameter freezing, native LoRA adapters (`--lora-rank`, merged via `hyff merge-lora`), checkpoints and resume, on one GPU or data-parallel on several (`--gpus 8`).
Exported (or merged) weights load directly into the fast engines. See [docs/finetune.md](docs/finetune.md).

## Input format

| Key | Shape | Meaning |
|---|---|---|
| `positions_A` | (N, 3) | Cartesian positions in Å |
| `atomic_numbers` | (N,) | atomic numbers |
| `box_A` | (3, 3) | periodic cell in Å (rows are lattice vectors); optional for inference |
| `total_charge`, `multiplicity` | scalars | defaults 0 and 1 |

MD additionally needs velocities (`velocities_A_ps` or `velocities_A_fs`), masses, a box and
optional bond constraints; see [docs/inputs.md](docs/inputs.md). Inputs are checked before any
kernel is compiled. `docs/examples/make_tiny_system.py` writes a small example of each file type.

## Documentation

[inputs](docs/inputs.md) · [molecular dynamics](docs/md.md) · [stress & virials](docs/stress.md) ·
[batched inference](docs/batch.md) · [ASE calculator](docs/ase.md) · [TorchSim](docs/torchsim.md) ·
[LAMMPS](docs/lammps.md) · [fine-tuning](docs/finetune.md) · [Matbench Discovery](docs/matbench.md) ·
[largo](docs/largo.md) · [performance](docs/performance.md)

## Citation

See [CITATION.cff](CITATION.cff): Hyra Team, "HyFF: Atomic Foundation Models on the Speed–Accuracy
Frontier", technical report, 2026 ([PDF](paper/HyFF_Technical_Report.pdf)).

## License

Apache-2.0, see the repository LICENSE.
