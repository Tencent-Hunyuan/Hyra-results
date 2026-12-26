# AI4Science

Hyra's results in mathematics and the natural sciences, together with the
models and tools it built. The folder names are stable, so links and
`pip install …#subdirectory=AI4Science/<name>` keep working.

## Mathematics

| Folder | Result | Artifacts |
|---|---|---|
| [`petty_dimension_five/`](petty_dimension_five/) | Petty's equilateral-set conjecture holds in dimension 5 | paper |
| [`yau_circle_action_conjecture/`](yau_circle_action_conjecture/) | Counterexample to the unrestricted circle-action conjecture (dim 7) | paper |
| [`beurling_ahlfors_bellman/`](beurling_ahlfors_bellman/) | Beurling–Ahlfors uniform coefficient 1.575 → 1.523958 | paper |
| [`partial_hadamard_counting/`](partial_hadamard_counting/) | Partial Hadamard counting exponent 3 → 2 | paper |
| [`commutator_log_cubed/`](commutator_log_cubed/) | Commutators close to the identity: `O(log⁴)` → `O(log³)` | paper |
| [`3d_blaschke_lebesgue/`](3d_blaschke_lebesgue/) | 3D Blaschke–Lebesgue lower bound 0.380799 → 0.411040 | paper |

## Benchmark records

| Folder | Result |
|---|---|
| [`autocorrelation_first/`](autocorrelation_first/) | C₁ 1.502870 → **1.502850** |
| [`autocorrelation_second/`](autocorrelation_second/) | R 0.962694 → **0.962901** |
| [`erdos_min_overlap/`](erdos_min_overlap/) | C₅ 0.380868 → **0.380859** |
| [`sums_diffs/`](sums_diffs/) | C(A) 1.14489 → **1.21079** |
| [`packing_records/`](packing_records/) | **100** new Packing Center records |
| [`smallest_adder/`](smallest_adder/) | 10-digit adder, 36 → **15** parameters |
| [`parp1_docking/`](parp1_docking/) | PARP1 objective −9.77 → **−10.60** |
| [`qubit_routing/`](qubit_routing/) | CNOTs added 269,037 → **258,369** |
| [`sunspot_symbolic/`](sunspot_symbolic/) | Forecast R² 0.47 → **0.78** |

## Models

| Folder | Model |
|---|---|
| [`hyff/`](hyff/) | HyFF: force fields for molecules and materials (2.3M – 1.2B) |
| [`hyplm_flash/`](hyplm_flash/) | HyPLM-Flash: protein language model (650M) |
| [`hyinv/`](hyinv/) | HyInv: protein inverse folding (1.96M) |
| [`hycell/`](hycell/) | HyCell: single-cell embeddings (16.1M) |
| [`hypde/`](hypde/) | HyPDE: 2D PDE foundation model (323M) |
| [`hyeeg/`](hyeeg/) | HyEEG: EEG foundation models (3.25M – 25.2M) |
| [`hydenovo/`](hydenovo/) | HyDeNovo-1.0 for biomolecular design · [Technical report](hydenovo/HyDeNovo_Technical_Report.pdf) |

## Tools

| Folder | Tool |
|---|---|
| [`hyqec/`](hyqec/) | Certified distances of quantum stabilizer codes |
| [`hyprover/`](hyprover/) | Agent workflow for pure mathematics |

Sources for every previous-best figure are in [docs/RESULTS.md](../docs/RESULTS.md).

---

Part of [Hyra-results](../README.md).
