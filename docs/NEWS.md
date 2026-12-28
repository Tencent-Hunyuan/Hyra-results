# News archive

Full release notes for every Hyra update, newest first. The repository
[README](../README.md#news) shows one-line summaries.

- **2026-12-28**: 🔐 **FFDist released: fast and Lean 4-verified distance determination for quantum codes and circuits (upgraded successor to `hyqec`).**
  **FFDist** unifies static non-CSS/CSS stabilizer codes, noisy multi-round
  quantum circuits, and classical QC-LDPC codes (including certified puncturing)
  into one binary check-and-observable matrix framework, introduces
  project-and-lift two-stage circuit search, and backs lower bounds with seven
  compiled Lean 4 checkers (52 Mathlib-free checker modules + 165 proof modules,
  all verified by standalone `leanchecker` with zero `sorry` and standard axioms
  only). Highlights include **181** Lean-certified stabilizer codes up to
  `[[485,97,25]]` (1.614 PB GPU-streamed trace) and `[[568,143,22]]`, CNOT
  reordering raising the 12-round `[[144,12,12]]` gross-code memory circuit
  distance from **10 to optimal 11**, streamed Lean certification of exact
  distance **16** for the 18-round `[[288,12,18]]` two-gross memory, distance
  **9 → 10** optimization of a gross-code logical-$X$ measurement, and exact
  weight-**8** faults lowering published heuristic bounds (9 and 10) on
  distributed CNOT and logical teleportation across 90-qubit BB blocks. Code,
  proofs, producers, adapters, and offline test suite:
  **[`AI4Science/ffdist/`](../AI4Science/ffdist/)**.

- **2026-12-26** · [HyDeNovo-1.0](../AI4Science/hydenovo/) jointly generates protein sequences and all-atom structures.
  Across 33,600 attempts, at least one design met the computational criteria in 167 of 168 target conditions.
  [Technical report](../AI4Science/hydenovo/HyDeNovo_Technical_Report.pdf) · [Benchmark results](../AI4Science/hydenovo/BENCHMARKS.md)

- **2026-12-01**: 📐 **Results of benchmark HYM140.**
  The collection includes solutions to **52** open mathematical problems by
  Hy4 and **13** additional solutions and research assets by HyProver.
  **[Results directory](../AI4Science/Results%20of%20benchmark%20HYM140/)**. The
  **[Hy4 trajectory release](https://github.com/Tencent-Hunyuan/Hyra-results/releases/tag/hym140-hy4-trajectories)**
  contains the redacted records of all **416** runs for the 52 Hy4 problems,
  eight runs per problem, including unsuccessful runs.

- **2026-12-01**: ⚛️ **HyFF V1.5 released: Flash and Pro models for molecules and inorganic materials.**
  Adds four primary models in two tiers—sub-millisecond Flash (`mol-flash`,
  `mat-flash`) and 24.4M-parameter Pro (`mol-pro`, `mat-pro`)—plus two
  OMat24-pretrained materials checkpoints (`mat-flash-omat`, `mat-pro-omat`),
  all eleven models sharing one `hyff` package and CUDA-graphed MD engine
  (native MD, ASE, TorchSim and LAMMPS). On all 2.76M OMol25 validation
  structures, HyFF V1 and V1.5 form the entire speed–accuracy Pareto frontier
  among 23 models, with **Mol-Pro-V1.5** reaching **4.57 meV/Å** force MAE
  and **0.357 meV/atom** energy MAE at **15.5×** DPA4-Pro's speed. In our
  Matbench Discovery evaluation, **Mat-Pro-V1.5** reaches **CPS 0.938** (on
  par with DPA-4.1-Max at **76×** its MD speed) and **Mat-Flash-V1.5**
  reaches **CPS 0.792** at **0.398 ms/step** (2.2× faster than DPA-4.1C-Air).
  Weights, the `hyff` package and the updated technical report:
  **[`AI4Science/hyff/`](../AI4Science/hyff/)**.

- **2026-11-26**: 📐 **HyProver is an agent workflow for pure mathematics that combines broad exploration with efficient token use.**
  As a run progresses, agents search the literature, investigate leads,
  reformulate problems, propose conjectures, and establish facts. They
  organize the work around promising routes, connecting different areas of
  mathematics through reformulations and proposing intermediate conjectures
  that advance a proof.
  The project includes the source code and, as an
  example of the workflow, an annotated record of a run on the Grünbaum–Loewner
  centroid-section theorem. **[`AI4Science/hyprover/`](../AI4Science/hyprover/)**.

- **2026-11-20**: 🧠 **HyEEG, a three-scale family of EEG foundation models, released with weights and code.**
  **HyEEG** (**Small** 3.25M, **Base** 9.53M, and **Large** 25.23M parameters),
  montage-agnostic spatio-temporal Transformers trained from scratch on over
  64,000 hours of waveform-decontaminated public human EEG, extracts frozen
  representations from arbitrary electrode layouts. Under strict frozen-encoder
  linear probing across six public EEG benchmarks (LargeMI, EEGMMIDB, SHU-DB,
  BCIC IV-2a, EEGMAT, and DTU; 17 cross-subject tasks, 79 splits), HyEEG-Large
  (**0.557** BA / **0.229** cnBA), HyEEG-Base (**0.548** / **0.213**), and
  HyEEG-Small (**0.540** / **0.194**) occupy the top three positions and form a
  continuous Pareto frontier ahead of five public EEG foundation models (winning
  76%–92% of splits for HyEEG-Large). Weights, the `hyeeg` package, and the
  technical report: **[`AI4Science/hyeeg/`](../AI4Science/hyeeg/)**.

- **2026-11-04**: 🌊 **HyPDE, a 2D foundation model for PDEs, released with weights and code.**
  **HyPDE**, a 323M-parameter fused-history transformer trained from scratch on
  thirteen 2D physics datasets, forecasts simulated fields from their last six
  frames. Zero-shot on the test split of thirteen datasets of The Well and
  FlowBench, against Walrus (1.29B parameters, released weights, no
  fine-tuning on either side), it has the lower median VRMSE on **9 of 13**
  datasets in one-step forecasting, **10 of 13** over rollout frames 1-20 and
  **8 of 13** over frames 21-60. Weights, the `hypde` package and the full
  table: **[`AI4Science/hypde/`](../AI4Science/hypde/)**.

- **2026-11-03**: 🔐 **Certified distances of non-CSS quantum codes.** The
  qldpc-challenge board labels all 184 of its general (non-CSS) stabilizer codes
  as upper bounds only. **hyqec**, a prover plus an independently written
  certificate checker, proves the exact Pauli-weight distance of **165** of
  them: 122 with SAT proofs checked by `drat-trim`, 42 with re-executable
  branch-and-bound records, and the board's `[[452,115,18]]` (**d = 18**) with
  a coverage certificate of 124.6 billion search nodes that the independent
  checker re-executed in full. Code:
  **[`AI4Science/hyqec/`](../AI4Science/hyqec/)**.

- **2026-11-02**: 🚀 **Hyra 2.0 blog released.**
  Read **[Hyra 2.0: The Next Step for Auto Research](https://hy.tencent.ai/research/hyra2)**
  for an overview of Hyra's progress in developing reusable scientific tools,
  models, and workflows.

- **2026-11-02**: 🧫 **HyCell, a single-cell embedding model, released with weights and code.**
  **HyCell**, a 16.1M-parameter model, maps the raw counts of a human cell to
  a 512-dimensional embedding and decodes embeddings back to gene expression.
  On seven atlases held out from pretraining, its frozen embeddings reach an
  overall score of **0.735**, level with Stack (**0.736**, 218M parameters).
  Weights, the `hycell` package and the technical report:
  **[`AI4Science/hycell/`](../AI4Science/hycell/)**.
  
- **2026-11-02**: ⚛️ **HyFF force fields released with weights and code.** Five
  machine-learning force fields for molecular simulation, from 2.3M to 1.2B
  parameters, covering 83 elements with total charge and spin and trained on
  OMol25. On the full OMol25 validation set, **HyFF Andante** reaches a force
  error comparable to UMA-S-1.2 (7.65 vs 7.55 meV/Å) at **29×** its MD speed,
  and **HyFF Largo** has the lowest energy error of the evaluated models
  (0.364 meV/atom; DPA4-Pro: 0.380) at **9.7×** DPA4-Pro's speed (MD of a
  2,586-atom system on one H20). The `hyff` package runs NVE, NVT and NPT
  molecular dynamics and batched prediction:
  **[`AI4Science/hyff/`](../AI4Science/hyff/)**.

- **2026-11-02**: 🧬 **Two protein models released with weights and code.**
  **HyInv**, a 1.96M-parameter inverse-folding model, and **HyPLM-Flash**, a
  650M-parameter protein language model with a fast INT8 inference engine, are
  published under `AI4Science/` together with their weights, inference code and
  technical reports: **[`AI4Science/hyinv/`](../AI4Science/hyinv/)**,
  **[`AI4Science/hyplm_flash/`](../AI4Science/hyplm_flash/)**.

- **2026-11-02**: 📐 **Two results on Petty's and Yau's conjectures.**
  - **Petty's equilateral-set conjecture in dimension five.** The highest
    settled dimension rises from **4** (Makeev, 2005) to **5**: every
    five-dimensional real normed space contains **six equidistant points**.
    Paper: **[`AI4Science/petty_dimension_five/`](../AI4Science/petty_dimension_five/)**.
  - **Yau's circle-action conjecture (unrestricted form).** A closed
    **seven-manifold** with strictly positive sectional curvature admits
    **no effective smooth circle action**, giving a counterexample. The
    manifold is not simply connected; the simply connected version remains
    open. Paper:
    **[`AI4Science/yau_circle_action_conjecture/`](../AI4Science/yau_circle_action_conjecture/)**.

- **2026-08-19**: 🧾 **Three new results, each with a Lean 4 formalization of its
  finite and numerical core.**
  - **Beurling–Ahlfors transform.** Iwaniec's 1982 conjecture predicts the sharp
    `Lᵖ` operator norm `p*−1`; the best proven uniform coefficient drops from
    `1.575` (Bañuelos and Janakiraman, 2008) to **1.523958**. Paper:
    **[`AI4Science/beurling_ahlfors_bellman/`](../AI4Science/beurling_ahlfors_bellman/)**.
  - **Partial Hadamard matrices.** Their asymptotic count is now known
    throughout every power-law range above `n²`, not just the cubic range
    `m ≫ n³`, lowering the critical exponent from **3**
    ([arXiv:2603.30013](https://arxiv.org/abs/2603.30013)) to **2**. Paper:
    **[`AI4Science/partial_hadamard_counting/`](../AI4Science/partial_hadamard_counting/)**.
  - **Commutators close to the identity.** The identity is never a commutator,
    but comes within `ε` at a price: the least `‖D‖·‖X‖` needed falls from Tao's
    `O(log⁵(1/ε))`, since refined to `O(log⁴)`, to **O(log³(1/ε))**, against
    Popa's `log(1/ε)` lower bound. Paper:
    **[`AI4Science/commutator_log_cubed/`](../AI4Science/commutator_log_cubed/)**.

- **2026-08-17**: 📐 **Blaschke–Lebesgue in three dimensions.** The least volume
  of a convex body of constant width `w` is conjectured to be Meissner's
  `≈ 0.419860 w³`; the best certified lower bound rises from
  `4π/33 · w³ ≈ 0.380799 w³` (Nishioka,
  [arXiv:2606.01754](https://arxiv.org/abs/2606.01754)) to **> 0.411040 w³**,
  closing **77.4%** of the remaining gap. Paper:
  **[`AI4Science/3d_blaschke_lebesgue/`](../AI4Science/3d_blaschke_lebesgue/)**.

- **2026-07-29**: 🎉 **The sum-vs-difference problem is settled.** For finite
  `A ⊆ ℤ`, the optimal exponent relating `|A+A|` to `|A−A|` has supremum
  **exactly 2**, approached arbitrarily closely but never attained: a complete,
  machine-checked resolution going beyond the `sums_diffs` record below. Proof:
  **[sum-diff-proof](https://github.com/linhaowei1/sum-diff-proof)**.
