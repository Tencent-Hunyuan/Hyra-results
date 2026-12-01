# Performance and Numerical Precision

## Default MD settings

Each model uses one default configuration for molecular dynamics:

| Model | MD engine | Default MD arithmetic |
|---|---|---|
| `presto`, `vivace`, `moderato` | native fused kernels | `tf32x3` |
| `andante` | captured CUDA graphs | `fp32` |
| `largo` | captured CUDA graphs | `tf32x3` |
| `mat-flash`, `mat-flash-omat`, `mol-flash` | `v15_flash` (tabulated quintic splines + CUDA graphs) | `tf32x3` node maps, FP32 accum, FP64 readout |
| `mat-pro`, `mat-pro-omat`, `mol-pro` | `v15_pro` (L2-swizzled FP16 Tensor Core GEMM + Lebedev grid) | `fp16` inputs, FP32 accum, FP64 energy sum |

- Single-structure evaluation, batched inference, variable-cell relaxation and phonon workflows
  (`hyff.load`, `HyFFCalculator(engine="eager")`, `HyFFTorchSimModel`, `hyff.predict_batch`) run
  in native PyTorch FP32.
- Compiled MD (`hyff.Simulation`, `hyff.create_engine`, `HyFFLAMMPSDriver`) runs the default
  engine above. For `mat-pro` and `mol-pro`, passing `precision="fp32"` selects fused-split
  `FP16×3` kernels (`52.2 / 61.7 / 93.7 ms/step`, static error `≤ 0.26 µeV/atom`) when strict
  fixed-cell FP32 parity is needed.

## Accuracy check of FP16 Tensor Core MD on `mat-pro` and `mol-pro`

On NVIDIA H20, dense Tensor Core throughput is 132 TFLOPS in FP16/BF16, 70.4 TFLOPS in TF32 and
30.4 TFLOPS in IEEE FP32. Running the six-layer $l_{\max}=5$ projections and antipodal Lebedev
quadrature with FP16 inputs and FP32 accumulation reduces step time by 1.46×–1.55× while keeping
MD observables, relaxation, elasticity and harmonic phonons unchanged:

| Benchmark (`mat-pro` / `mol-pro`) | Native FP32 | Default MD (`fp16`) | Difference |
|---|---:|---:|---|
| Liquid water MD $g_{\text{OO}}$ peak (2,586 atoms) | `3.319 @ 2.825 Å` | `3.321 @ 2.825 Å` | RMS diff `0.0016` |
| Liquid water MD $g_{\text{OH}}$ peak (2,586 atoms) | `43.067 @ 0.963 Å` | `43.049 @ 0.963 Å` | RMS diff `0.0040` |
| 6-crystal EOS and elasticity (Si, Al, Cu, MgO, NaCl, GaAs) | reference | `max |Δa0| = 0.00020 Å` | Modulus MAE `0.197 GPa` |
| Harmonic phonon frequencies (Si, MgO, NaCl) | reference | `0.0010–0.0038 THz` MAE | `0.013%–0.036%` |
| OMol25 subset (400 frames, 41,800 atoms) | `2.670 meV/Å` / `0.202 meV/atom` | `2.681 meV/Å` / `0.206 meV/atom` | `+0.011 meV/Å` / `+0.005 meV/atom` |
| Anharmonic FC3 finite diff (±0.03 Å, 10 PhononDB crystals) | reference | `8.88%` relative RMS | Run in native FP32 (`hyff.load` / `engine="eager"`) |

Second finite differences at $\delta = 0.03\,\text{\AA}$ divide force quantization noise by
$\delta^2 = 9\times 10^{-4}\,\text{\AA}^2$; anharmonic $\kappa_{103}$ workflows therefore use
`hyff.load()` or `HyFFCalculator(engine="eager")` in native FP32.

## Measured NVIDIA H20 MD throughput and NVE conservation

### HyFF V1.5 models (0.5 fs unconstrained FP64 velocity Verlet, live GPU neighbour rebuilds)

| Model | System | Atoms | ms/step | ns/day (0.5 fs) | NVE drift (meV/atom/ps) |
|---|---|---:|---:|---:|---:|
| `mat-flash` | Si-2048 | 2,048 | 0.398 | 108.5 | `+0.00002` (10 ps) |
| `mat-flash` | Quat-2160 | 2,160 | 0.516 | 83.6 | `-0.00200` (10 ps) |
| `mat-pro` | Si-2048 | 2,048 | 42.0 | 1.03 | `-0.00035` (3 ps) |
| `mat-pro` | Quat-2160 | 2,160 | 50.1 | 0.86 | `-0.00230` (3 ps) |
| `mol-flash` | Relaxed-Water-2586 | 2,586 | 0.518 | 83.4 | `-0.00208` (10 ps) |
| `mol-pro` | Relaxed-Water-2586 | 2,586 | 77.0 | 0.56 | `-0.00119` (3 ps) |

### HyFF V1 models (2,586-atom solvated chorismate, 1 fs constrained NVE, one H20)

`presto` 0.71 ms/step (121 ns/d), `vivace` 1.27 (68 ns/d), `moderato` 4.04 (21 ns/d),
`andante` 29.5 (2.9 ns/d), `largo` 123 (0.70 ns/d; 120.2 ms unconstrained on Relaxed-Water-2586).
On the 19,366-atom 1STP complex over 100 ps NVE, `presto`, `vivace` and `moderato` drift by less
than `0.035 meV/atom/ns`.
