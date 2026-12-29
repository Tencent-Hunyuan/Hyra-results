<div align="center">

# Hyra: Hunyuan Research Agent

**Results, models and tools produced by Tencent Hunyuan's autonomous research agent**

[![Hyra](https://img.shields.io/badge/Blog-Hyra-0052D9?style=flat-square)](https://hy.tencent.com/research/hyra)
[![Hyra 2.0](https://img.shields.io/badge/Blog-Hyra_2.0-0052D9?style=flat-square)](https://hy.tencent.ai/research/hyra2)
[![License](https://img.shields.io/badge/License-Apache_2.0-green?style=flat-square)](LICENSE)
[![Stars](https://img.shields.io/github/stars/Tencent-Hunyuan/Hyra-results?style=flat-square&logo=github)](https://github.com/Tencent-Hunyuan/Hyra-results)

**English** | [简体中文](README_zh.md)

</div>

**Hyra** is an autonomous research agent developed by Tencent Hunyuan. The first
release applied Hyra directly to open problems in mathematics, science and AI
engineering. **Hyra 2.0** goes further and builds reusable scientific tools,
foundation models and research workflows that later research can build on.

This repository is the official companion to both releases. Every result comes
with an artifact that can be checked independently: a solution file, a paper,
a certificate, or released model weights with inference code and a technical
report.

## News

- **2026-12-28** · [FFDist](AI4Science/ffdist/): next-generation upgrade of [hyqec](AI4Science/hyqec/) unifying static stabilizer codes, multi-round noisy quantum circuits, and classical LDPC codes with Lean 4 formally verified checkers (217 `leanchecker`-verified modules). Certifies 181 stabilizer codes up to `[[485,97,25]]` and `[[568,143,22]]`, raises 12-round gross-code memory distance from 10 to optimal 11, certifies two-gross distance 16, and exposes overlooked weight-8 faults in distributed CNOT and teleportation protocols.
- **2026-12-26** · [HyDeNovo-1.0](AI4Science/hydenovo/) jointly generates protein sequences and all-atom structures. [Technical report](AI4Science/hydenovo/HyDeNovo_Technical_Report.pdf)
- **2026-12-01** · [Results of benchmark HYM140](AI4Science/Results%20of%20benchmark%20HYM140/) brings together 52 Hy4 solutions and 13 additional solutions and research assets by HyProver. The [Hy4 trajectory release](https://github.com/Tencent-Hunyuan/Hyra-results/releases/tag/hym140-hy4-trajectories) includes all 416 runs.
- **2026-12-01** · [HyFF V1.5](AI4Science/hyff/): Flash and Pro force fields for molecules and inorganic materials. Mol-Pro-V1.5 reaches a force MAE of 4.57 meV/Å at 15.5× the speed of DPA4-Pro. On [Matbench Discovery](https://arxiv.org/abs/2308.14920), Mat-Pro-V1.5 matches the top published model (CPS 0.938, self-evaluated) at 76× its MD speed.
- **2026-11-26** · [HyProver](AI4Science/hyprover/): an agent workflow for pure mathematics.
- **2026-11-20** · [HyEEG](AI4Science/hyeeg/): montage-agnostic EEG foundation models. Its three scales take the top three places on six frozen-probe benchmarks.
- **2026-11-04** - [HyPDE](AI4Science/hypde/): a 355.9M-parameter 2D PDE foundation model. Fine-tuned per dataset, its geometric mean VRMSE ratios (HyPDE/Walrus (1.29B)) are 0.83x, 0.58x and 0.46x for one-step, steps 1-20 and steps 21-60, respectively.
- **2026-11-03** · [hyqec](AI4Science/hyqec/): proves the exact distances of 165 of the 184 non-CSS codes on the qldpc-challenge board.
- **2026-11-02** · [Hyra 2.0](https://hy.tencent.ai/research/hyra2) released, together with [HyCell](AI4Science/hycell/), [HyFF](AI4Science/hyff/), [HyInv](AI4Science/hyinv/), [HyPLM-Flash](AI4Science/hyplm_flash/) and new results on the conjectures of [Petty](AI4Science/petty_dimension_five/) and [Yau](AI4Science/yau_circle_action_conjecture/).

<details>
<summary>Earlier news</summary>

- **2026-08-19** · Three new results: [Beurling–Ahlfors](AI4Science/beurling_ahlfors_bellman/), [partial Hadamard matrices](AI4Science/partial_hadamard_counting/) and [commutators close to the identity](AI4Science/commutator_log_cubed/).
- **2026-08-17** · [Blaschke–Lebesgue in three dimensions](AI4Science/3d_blaschke_lebesgue/): the certified lower bound now closes 77.4% of the remaining gap.
- **2026-07-29** · The [sum-vs-difference problem](https://github.com/linhaowei1/sum-diff-proof) is settled: the optimal exponent has supremum exactly 2.

</details>

The full release notes are in the [news archive](docs/NEWS.md).

## Mathematics

New theorems and improved bounds on open problems, each with a manuscript.

| Problem | Previous state | Hyra | Artifacts |
|---|---|---|---|
| Sum–difference exponent, `\|A+A\|` vs `\|A−A\|` | open | **settled**: supremum exactly 2, never attained | [proof](https://github.com/linhaowei1/sum-diff-proof) · [arXiv](https://arxiv.org/abs/2607.27199) |
| Petty's equilateral-set conjecture | settled up to dim 4 (Makeev, 2005) | **settled in dim 5** | [paper](AI4Science/petty_dimension_five/) |
| Yau's circle-action conjecture (unrestricted form) | open | **counterexample** in dim 7 | [paper](AI4Science/yau_circle_action_conjecture/) |
| Results of benchmark HYM140 | 65 open problems | **52** solutions by Hy4 and **13** additional solutions and research assets by HyProver | [results](AI4Science/Results%20of%20benchmark%20HYM140/) · [Hy4 trajectories](https://github.com/Tencent-Hunyuan/Hyra-results/releases/tag/hym140-hy4-trajectories) |
| Beurling–Ahlfors transform, uniform `Lᵖ` coefficient ↓ | 1.575 (Bañuelos–Janakiraman, 2008) | **1.523958** | [paper](AI4Science/beurling_ahlfors_bellman/) |
| Partial Hadamard matrices, critical counting exponent ↓ | 3 (Davis, 2026) | **2** | [paper](AI4Science/partial_hadamard_counting/) |
| Commutators close to the identity, `O(logᵏ(1/ε))` ↓ | k = 4 (Bilich, refining Tao's k = 5) | **k = 3** | [paper](AI4Science/commutator_log_cubed/) |
| Blaschke–Lebesgue in 3D, lower bound on `Vol/w³` ↑ | 0.380799 (Nishioka, 2026) | **0.411040** | [paper](AI4Science/3d_blaschke_lebesgue/) |

## Open models

Trained by Hyra 2.0 and released with weights, inference code and a technical
report.

| Model | Domain | Parameters | Highlight |
|---|---|---|---|
| [**HyFF**](AI4Science/hyff/) | Force fields for molecules and materials | 2.3M – 1.2B | HyFF models make up the entire speed–accuracy Pareto frontier among 23 models on OMol25. On [Matbench Discovery](https://arxiv.org/abs/2308.14920), Mat-Pro-V1.5 is on par with the top published model (CPS 0.938, self-evaluated) at 76× its MD speed. |
| [**HyPLM-Flash**](AI4Science/hyplm_flash/) | Protein language model | 650M | ProteinGym zero-shot ρ = 0.409, tied with ESM-2 650M. Embeds about 130k residues/s on one H20. |
| [**HyInv**](AI4Science/hyinv/) | Protein inverse folding | 1.96M | ProteinMPNN-style design, fine-tuned with structure-reward reinforcement learning. Runs on CPU and GPU. |
| [**HyCell**](AI4Science/hycell/) | Single-cell embeddings | 16.1M | Scores 0.735 on 7 held-out atlases, level with Stack (0.736, 218M). |
| [**HyPDE**](AI4Science/hypde/) | 2D PDE foundation model | 355.9M | Fine-tuned per dataset, its geometric mean VRMSE ratios (HyPDE/Walrus (1.29B)) are 0.83x, 0.58x and 0.46x for one-step, steps 1-20 and steps 21-60, respectively. |
| [**HyEEG**](AI4Science/hyeeg/) | EEG foundation models | 3.25M – 25.2M | Top three places across 6 benchmarks (17 cross-subject tasks). |
| [**HyDeNovo-1.0**](AI4Science/hydenovo/) | Biomolecular design | 471M (+28.5M SiteHead) | At least one design met the computational criteria in [167 of 168 target conditions](AI4Science/hydenovo/BENCHMARKS.md). |

## Benchmark records

On every benchmark, the previous best is the strongest published result we
know of. Arrows show which direction is better.

| Domain | Task | Metric | Previous best | Hyra |
|---|---|---|---|---|
| Analysis | [First autocorrelation inequality](AI4Science/autocorrelation_first/) | C₁ ↓ | 1.502870 [[TTT-Discover]](https://arxiv.org/abs/2601.16175) | **1.502850** |
| | [Second autocorrelation inequality](AI4Science/autocorrelation_second/) | R ↑ | 0.962694 [[SimpleTES]](https://arxiv.org/abs/2604.19341) | **0.962901** |
| Combinatorics | [Erdős minimum overlap](AI4Science/erdos_min_overlap/) | C₅ ↓ | 0.380868 [[SimpleTES]](https://arxiv.org/abs/2604.19341) | **0.380859** |
| | [Sums vs differences](AI4Science/sums_diffs/) | C(A) ↑ | 1.14489 [[SimpleTES]](https://arxiv.org/abs/2604.19341) | **1.21079** |
| Geometry | [Packing records](AI4Science/packing_records/) | records broken ↑ | – [[Packing Center]](https://erich-friedman.github.io/packing/) | **100** |
| Machine learning | [Smallest 10-digit adder](AI4Science/smallest_adder/) | parameters ↓ | 36 [[AdderBoard]](https://github.com/anadim/AdderBoard) | **15** |
| Drug design | [PARP1 docking](AI4Science/parp1_docking/) | objective ↓ | −9.77 (Olaparib) | **−10.60** |
| Quantum computing | [Qubit routing](AI4Science/qubit_routing/) | CNOTs added ↓ | 269,037 [[SimpleTES]](https://arxiv.org/abs/2604.19341) | **258,369** |
| Time series | [Sunspot forecasting](AI4Science/sunspot_symbolic/) | forecast R² ↑ | 0.47 (persistence) | **0.78** |
| AI research | [nanochat autoresearch](AI4AI/nanochat_autoresearch/) | val BPB ↓ | 0.9109 [[Recursive]](https://github.com/recursive-org/first-steps-toward-automated-ai-research) | **0.9015** |
| | [nanoGPT speedrun](AI4AI/nanogpt_speedrun/) | wall-clock ↓ | 77.5 s [[Recursive]](https://github.com/recursive-org/first-steps-toward-automated-ai-research) | **76.4 s** |
| | [SOL-ExecBench](AI4AI/sol_execbench/) | score ↑ | 0.754 [[Recursive]](https://github.com/recursive-org/first-steps-toward-automated-ai-research) | **0.771** |

Each metric is defined in [docs/RESULTS.md](docs/RESULTS.md), together with
the full source of every previous-best figure and the measurement dates. Some of
these benchmarks are public leaderboards that keep being updated, and later
entries may start from Hyra's published solutions.

## Research tools

| Tool | What it does | Highlight |
|---|---|---|
| [**FFDist**](AI4Science/ffdist/) | Unified exact distance framework and Lean 4-verified checker suite for quantum codes, noisy multi-round circuits, and classical LDPC codes (successor to `hyqec`) | Certifies **181** stabilizer codes up to `[[485,97,25]]` (1.614 PB streamed) and `[[568,143,22]]`; raises 12-round gross-code memory distance to optimal **11**; certifies two-gross memory distance **16**; tightens distributed BB CNOT & teleportation to exact **8**. Seven compiled checkers backed by **217** `leanchecker`-verified modules. |
| [**hyqec**](AI4Science/hyqec/) | Prover plus an independent checker for exact distances of quantum stabilizer codes | Exact distance for **165 / 184** non-CSS codes on the qldpc-challenge board, against 0 before. Includes `[[452,115,18]]`, certified over 124.6 billion search nodes. |
| [**HyProver**](AI4Science/hyprover/) | Multi-agent workflow for pure mathematics | Explores proof routes and proposes intermediate conjectures. Proofs are checked by independent review before they enter a shared notebook, which tracks their dependencies. |

## AI4Fun

Creative and game-playing demos with no leaderboard comparison:
an [AlphaZero-style Reversi bot](AI4Fun/reversi/) for Botzone,
a five-part [arrangement of 望春風](AI4Fun/music/), and two procedural Blender models,
the [QQ penguin](AI4Fun/3d_penguin/) and a [Hunyuan-inspired orb](AI4Fun/3d_hunyuan/).

## Repository layout

```text
Hyra-results/
├── AI4Science/          # mathematics, scientific records, models and tools
│   ├── hyff/ hyplm_flash/ hyinv/ hycell/ hypde/ hyeeg/ hydenovo/   # open models (pip-installable)
│   ├── ffdist/ hyqec/ hyprover/                          # research tools
│   └── <task>/          # one folder per mathematical result or benchmark record
├── AI4AI/               # AI-for-AI: training speedruns and GPU kernels
├── AI4Fun/              # creative and game-playing demos
└── docs/                # full results with sources, and the news archive
```

Every task folder has its own README covering the problem, the result, the
files and how to reproduce or verify it. Model packages can be installed straight from GitHub, for example:

```bash
pip install "git+https://github.com/Tencent-Hunyuan/Hyra-results.git#subdirectory=AI4Science/hyff"
```

## Citation

```bibtex
@misc{hyra2026,
  title        = {Hyra: Hunyuan Research Agent},
  author       = {{Hyra Team}},
  year         = {2026},
  howpublished = {\url{https://hy.tencent.com/research/hyra}},
}
```

Individual models and tools provide their own `CITATION.cff` or BibTeX entry
in their folders.

## License

This repository is released under the [Apache License 2.0](LICENSE). Files
derived from upstream projects keep their original notices.
