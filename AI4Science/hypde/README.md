# HyPDE

This directory contains Hyra's HyPDE, a 323-million-parameter 2D foundation model for
partial-differential-equation simulations, and the `hypde` Python package that runs it. Given the last six frames
of a simulated field (velocity, pressure, density, concentration, stress components, ...) on a regular 2D grid,
HyPDE predicts the next four frames; applied to its own output it forecasts trajectories of any length. One set of
weights covers thirteen physical systems, from acoustics and compressible flow to active matter, reaction-diffusion 
and shallow water on the sphere.

## Recorded result

The following results reproduce Table 1 of the [HyPDE technical report](HyPDE_Technical_Report.pdf): per-dataset fine-tuned HyPDE (355.9M parameters, default Offset Avg M=4) compared with published Walrus results. Lower VRMSE is better. Short and late denote rollout frames t=1-20 and t=21-60, respectively.

| Dataset | Walrus one-step | HyPDE one-step | Walrus short | HyPDE short | Walrus late | HyPDE late |
|---|---:|---:|---:|---:|---:|---:|
| Gray-Scott | 1.00e-4 | 4.51e-5 | 0.0278 | 0.0081 | 0.1268 | 0.0344 |
| Staircase | 5.00e-4 | 1.53e-4 | 0.0040 | 0.0017 | 0.0074 | 0.0037 |
| Shear Flow | 0.0012 | 2.00e-4 | 0.0146 | 0.0027 | 0.0810 | 0.0090 |
| PlanetSWE | 4.00e-4 | 2.77e-4 | 0.0046 | 0.0037 | 0.0207 | 0.0180 |
| FBHarmonics | 5.00e-4 | 8.38e-4 | 0.0189 | 0.0084 | 0.0603 | 0.0261 |
| Rayleigh-Benard | 0.0059 | 0.0051 | 0.0992 | 0.0052 | 0.6441 | 0.2551 |
| Discontinuous | 0.0021 | 0.0021 | 0.0093 | 0.0065 | 0.0385 | 0.0176 |
| Inclusions | 0.0089 | 0.0072 | 0.0430 | 0.0249 | 0.1427 | 0.0424 |
| Maze | 0.0099 | 0.0074 | 0.0345 | 0.0274 | 0.0560 | 0.0335 |
| MultiQuadrantsO | 0.0112 | 0.0110 | 0.0587 | 0.0398 | 0.2823 | 0.1596 |
| MultiQuadrantsP | 0.0194 | 0.0181 | 0.0720 | 0.0483 | 0.3408 | 0.1429 |
| Active Matter | 0.0057 | 0.0213 | 0.1262 | 0.3958 | 1.245 | 1.388 |
| TRL (2D) | 0.0831 | 0.1466 | 0.3393 | 0.4887 | 0.8648 | 0.7795 |
| Viscoelastics | 0.0295 | 0.0279 | 0.0373 | 0.0661 | N/A | N/A |

The geometric mean HyPDE/Walrus ratios are 0.83x for one-step (lower on 11/14 datasets), 0.58x for short (11/14), and 0.46x for late rollouts (12/13).  For Viscoelastics, short covers only t=1-3 and late is unavailable. Fine-tuning studies for Gray-Scott, Discontinuous, and Maze use benchmark trajectories, so these are not independent holdout estimates. See the report's Table 1 caption and Section 3.2.

## Method

A call takes the last six frames, normalises each field of the window by its root mean square over the window
(not centred), and predicts the next four frames as increments over the last input frame, in units of the
window's root-mean-square frame-to-frame change. 

Each frame is embedded by a per-field-type convolution (kernel 8, stride 4; every field and constant input has its
own weights, so datasets with different fields share one model), merged into patches of 4, 8 or 16 cells per axis
so that a frame has 1,024 to 2,048 tokens, and the six frames of each patch are concatenated and projected to one
token. A 24-layer transformer (width 1,024, 16 heads, SwiGLU, a depthwise 3x3 convolution on the token grid before
each MLP) attends over all tokens together with conditioning tokens for the dataset, the boundary conditions, the
fields and the grid. Positions enter through axial rotary embeddings that are exactly periodic on periodic axes,
and boundaries through learned embeddings near non-periodic edges; there is no absolute position. A head maps each
token back to four frames at full resolution, and a small convolutional refiner, which also sees the last input
frame, adds sub-patch detail. Inputs are not centred, so the operations that see them at full precision (patch
embedding and refiner) run with TF32 disabled.

The model was trained from scratch for 27,280 steps (9.15 × 10^10 tokens) on the training splits of the datasets, 
predicting the next four frames from true history windows, on 32 NVIDIA H20 GPUs.

## Install

Python 3.10 or newer, torch 2.4 or newer. A CUDA GPU is recommended; CPU inference works and is much slower.
The weights (1.3 GB, FP32) are released as an asset of this repository's GitHub Releases:

```bash
git clone https://github.com/Tencent-Hunyuan/Hyra-results.git && cd Hyra-results/AI4Science/hypde
bash weights/download.sh      # downloads weights/model.safetensors and checks its sha256
pip install -e .
```

`hypde.load()` reads `weights/` next to the package; `hypde.load(weights=...)` loads a directory holding
`model.safetensors` and `config.json` from any path, and `hypde info --verify` checks the file's sha256.

## Forecast

```python
import hypde

model = hypde.load()                                   # CUDA when available, otherwise CPU
traj = hypde.load_trajectory("shear_flow_Reynolds_5e4_Schmidt_1e0.hdf5", index=0)   # a file of The Well

next4 = model.predict(traj.fields[11:17], traj.info, traj.constants)      # (4, C, X, Y): frames 17-20
future = model.rollout(traj.fields[11:17], traj.info, steps=60,
                       constants=traj.constants)                           # (60, C, X, Y): frames 17-76
```

`traj.fields` is a (T, C, X, Y) float32 tensor in physical units, channels in the order of `traj.info.fields`;
`traj.info` describes the dataset (fields, constant inputs, boundary conditions). Arrays from elsewhere can be
passed directly with `hypde.dataset("<name>")` as the description. Prediction cells inside an obstacle mask are
set to zero.

Command line:

```bash
hypde forecast shear_flow_Reynolds_5e4_Schmidt_1e0.hdf5 --index 0 --t0 17 --steps 60 -o forecast.npz
```

## Evaluate

```bash
hypde evaluate --data-root /path/to/the_well/datasets -o results.json           # all 13 datasets
hypde evaluate --data-root ... --datasets shear_flow --max-traj 10 -o shear.json  # a subset
```

`--data-root` holds The Well's `<dataset>/data/test/*.hdf5`; the trajectories scored are listed in
`src/hypde/assets/test_panel.json`. The one-step reading costs one forward pass per frame of every trajectory;
`--no-onestep` skips it. The FlowBench set was converted to The Well's format with our own split (test: ten held-out
geometries), and the converted files are not part of this release.

The package reproduces the original evaluation: on one test trajectory of each of six datasets (acoustic
scattering, Helmholtz staircase, shear flow, PlanetSWE, FlowBench, active matter), its
data loading matches Walrus's loader exactly, a forecast call is bitwise identical to the training code's, and the
VRMSE of an 8-frame forecast and of 12 one-step forecasts matches the recorded GPU evaluation to a relative 3e-5.

## Datasets

| Dataset | Grid | Fields | Boundaries (x / y) |
|---|---|---|---|
| `acoustic_scattering_discontinuous`, `_inclusions`, `_maze` | 256 × 256 | pressure, velocity | wall-open / wall-open |
| `active_matter` | 256 × 256 | concentration, velocity, D, E tensors | periodic / periodic |
| `euler_multi_quadrants_openBC` | 512 × 512 | energy, density, pressure, momentum | open / open |
| `euler_multi_quadrants_periodicBC` | 512 × 512 | energy, density, pressure, momentum | periodic / periodic |
| `flowbench_FPO_NS_2D_512x128_harmonics` | 512 × 128 | pressure, velocity (+ obstacle mask) | open / open |
| `gray_scott_reaction_diffusion` | 128 × 128 | A, B | periodic / periodic |
| `helmholtz_staircase` | 1024 × 256 | real and imaginary pressure (+ mask) | open / open |
| `planetswe` | 256 × 512 | height, velocity | open / periodic |
| `rayleigh_benard` | 512 × 128 | buoyancy, pressure, velocity | periodic / wall |
| `shear_flow` | 256 × 512 | tracer, pressure, velocity | periodic / periodic |
| `turbulent_radiative_layer_2D` | 128 × 384 | density, pressure, velocity | periodic / open |

The model has been trained and evaluated on these datasets; other systems on a regular 2D grid can be passed
with a `DatasetInfo` whose fields are in the model's vocabulary (`hypde.layers.NAMES`), but this has not been tested.

## Layout

- `src/hypde/`: model and field vocabulary (`model.py`, `layers.py`), dataset descriptions and HDF5 reader
  (`data.py`, `assets/datasets.json`), forecasting API with the normalisation (`api.py`), evaluation
  (`evaluate.py`, `assets/test_panel.json`), command line (`cli.py`)
- `weights/`: `config.json`; `download.sh` fetches `model.safetensors`
- `tools/convert_checkpoint.py`: conversion of the training checkpoint into the released weights
- `tests/`

## Citation

See [CITATION.cff](CITATION.cff): Hyra Team, "HyPDE: a 2D Foundation Model for Partial Differential Equations",
2026.

## License

Apache-2.0, see the repository [LICENSE](../../LICENSE).
