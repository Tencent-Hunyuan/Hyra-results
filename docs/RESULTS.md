# Results, sources and metric definitions

This page gives the complete results table with the source of every
previous-best figure and the exact definition of every metric. The repository
[README](../README.md) shows a condensed version of it.

## Results table

Each row compares the best prior published result or conjecture status
(**Prev best**, from the cited sources) against **Hyra**. Arrows mark the better
direction (↓ lower is better, ↑ higher is better); the Hyra result is in bold.

| Track | Task | Metric | Prev best | Hyra |
|---|---|---|---|---|
| **AI4AI** | [`nanochat_autoresearch`](../AI4AI/nanochat_autoresearch/) | val BPB ↓ | 0.9109 <sup>e</sup> | **0.9015** |
| | [`nanogpt_speedrun`](../AI4AI/nanogpt_speedrun/) | wall-clock ↓ | 77.5 s <sup>e</sup> | **76.4 s** (mean val loss: **3.280**) |
| | [`sol_execbench`](../AI4AI/sol_execbench/) | score ↑ | 0.754 <sup>e</sup> | **0.771** |
| **AI4Science** | [`autocorrelation_first`](../AI4Science/autocorrelation_first/) | C₁ ↓ | 1.502870 <sup>a</sup> | **1.502850** |
| | [`autocorrelation_second`](../AI4Science/autocorrelation_second/) | R ↑ | 0.962694 <sup>b</sup> | **0.962901** |
| | [`erdos_min_overlap`](../AI4Science/erdos_min_overlap/) | C₅ ↓ | 0.380868 <sup>b</sup> | **0.380859** |
| | [`sums_diffs`](../AI4Science/sums_diffs/) | C(A) ↑ | 1.14489 <sup>b</sup> | **1.21079** |
| | [`packing_records`](../AI4Science/packing_records/) | records broken | n/a <sup>f</sup> | **100** |
| | [`smallest_adder`](../AI4Science/smallest_adder/) | params ↓ | 36 <sup>c</sup> | **15** |
| | [`parp1_docking`](../AI4Science/parp1_docking/) | objective ↓ | −9.77 <sup>d</sup> | **−10.60** |
| | [`qubit_routing`](../AI4Science/qubit_routing/) | CNOTs added ↓ | 269,037 <sup>b</sup> | **258,369** |
| | [`sunspot_symbolic`](../AI4Science/sunspot_symbolic/) | forecast R² ↑ | 0.47 <sup>g</sup> | **0.78** |
| | [`3d_blaschke_lebesgue`](../AI4Science/3d_blaschke_lebesgue/) | Vol/w³ bound ↑ | 0.380799 <sup>h</sup> | **0.411040** |
| | [`beurling_ahlfors_bellman`](../AI4Science/beurling_ahlfors_bellman/) | C_BA ↓ | 1.575 <sup>i</sup> | **1.523958** |
| | [`partial_hadamard_counting`](../AI4Science/partial_hadamard_counting/) | regime exponent ↓ | 3 <sup>j</sup> | **2** |
| | [`commutator_log_cubed`](../AI4Science/commutator_log_cubed/) | log exponent ↓ | 4 <sup>k</sup> | **3** |
| | [`petty_dimension_five`](../AI4Science/petty_dimension_five/) | dimension settled ↑ | 4 <sup>l</sup> | **5** |
| | [`yau_circle_action_conjecture`](../AI4Science/yau_circle_action_conjecture/) | conjecture status | open <sup>m</sup> | **counterexample (dim 7)** |
| | [`hyqec`](../AI4Science/hyqec/) | board non-CSS codes with exact d ↑ | 0 / 184 <sup>n</sup> | **165 / 184** (122 with `drat-trim`-checked SAT proofs, 1 independently re-checked certificate) |

## Previous-best sources

- <sup>a</sup> TTT-Discover: *Learning to Discover at Test
Time* ([arXiv:2601.16175](https://arxiv.org/abs/2601.16175)). 
- <sup>b</sup>
SimpleTES: *Evaluation-driven Scaling for Scientific Discovery*
([arXiv:2604.19341](https://arxiv.org/abs/2604.19341)). 
- <sup>c</sup> AdderBoard
trained-weights leaderboard ([github.com/anadim/AdderBoard](https://github.com/anadim/AdderBoard)).
- <sup>d</sup> Olaparib, an approved PARP1 inhibitor (drug baseline).
- <sup>e</sup> Recursive: *First Steps Toward Automated AI Research*
([github.com/recursive-org/first-steps-toward-automated-ai-research](https://github.com/recursive-org/first-steps-toward-automated-ai-research));
AI4AI baselines: nanoGPT-speedrun, nanochat, and SOL-ExecBench.
- <sup>f</sup> Erich Friedman's *Packing Center*
([erich-friedman.github.io/packing](https://erich-friedman.github.io/packing/)).
Hyra's record-improving packings are credited there as "Found by Haowei Lin":
**100** across 28 shape-in-shape families, each beating the previously listed
best.
- <sup>g</sup> Baseline: a "copy last frame" (persistence) forecast. Hyra's score is
the forecast R² on a fully-held-out, half-century-long segment of the record.
- <sup>h</sup> Nishioka: *An improved lower bound for the three-dimensional
Blaschke–Lebesgue problem from spectral and dual perspectives*
([arXiv:2606.01754](https://arxiv.org/abs/2606.01754)), which gives `4π/33 ≈
0.380799109526`. Hyra's certified bound is `(130838246407123/10¹⁵)·π >
0.411040473721188`.
- <sup>i</sup> R. Bañuelos and P. Janakiraman, *Lᵖ-bounds for the
Beurling–Ahlfors transform* (2008), which gives the uniform coefficient
`1.575`. Iwaniec's conjectured sharp value is `1`.
- <sup>j</sup> D. Davis: *Counting Partial Hadamard Matrices in the Cubic
Regime* ([arXiv:2603.30013](https://arxiv.org/abs/2603.30013)).
- <sup>k</sup> B. Bilich: *An O(log⁴(1/ε)) refinement of Tao's construction of
commutators close to the identity*
([github.com/bilichboris/TaoCommutators](https://github.com/bilichboris/TaoCommutators));
the published exponent is Tao's `5`, since refined to `4`.
- <sup>l</sup> V. V. Makeev: *Equilateral simplices in normed 4-space*,
Zap. Nauchn. Sem. POMI 329 (2005), 88–91; English translation in
J. Math. Sci. 140(4) (2007), 548–550, establishing the four-dimensional case
of Petty's equilateral-set conjecture.
- <sup>m</sup> S.-T. Yau: *Open problems in geometry*, Proc. Sympos. Pure
Math. 54, Part 1 (1993), 1–28; see also *Structure of manifolds with positive
curvature based on geometric analysis*, Notices of the ICCM 1(2) (2013),
24–27, for the smooth circle-action conjecture.
- <sup>n</sup> The qldpc-challenge board
([github.com/unitaryfoundation/qldpc-challenge](https://github.com/unitaryfoundation/qldpc-challenge))
labels every one of its general stabilizer (non-CSS) entries as an upper bound
(`d≤`) only, as its certifier does not minimise Pauli weight (`TRACKS.md`,
2026-10-27). Codes are from the 2026-10-16 snapshot. Exact distances of other
non-CSS codes have been computed elsewhere (e.g. Lee et al.,
[arXiv:2609.30069](https://arxiv.org/abs/2609.30069)); the count is about this
board. Hyra's 165 are made up as follows. 122 have SAT proofs checked by
`drat-trim`; the CNF encoding is hyqec's own. 1 (`[[452,115,18]]`) has a
branch-and-bound coverage certificate re-executed by the independent checker.
42 have branch-and-bound search records that only the same prover can re-run.

Metrics are as defined by each benchmark; comparisons are against the cited
published results and conjecture statements.

## Metric definitions
- **C₁**: first autoconvolution/autocorrelation constant, `max(f∗f)/(∫f)²` (minimize).
- **R**: second autocorrelation ratio, `‖f∗f‖₂² / (‖f∗f‖₁·‖f∗f‖∞)` (maximize).
- **C₅**: Erdős minimum-overlap constant (minimize).
- **C(A)**: sum-vs-difference exponent, `log(|A+A|/|A|) / log(|A−A|/|A|)` (maximize).
- **params**: unique trainable parameters of a transformer that adds two
  10-digit integers at ≥ 0.99 accuracy (minimize).
- **objective**: PARP1 docking objective, `Vina score + 10·(1 − QED)` (minimize).
- **CNOTs added**: extra CNOTs inserted by SWAP routing (minimize; 1 SWAP = 3 CNOTs).
- **forecast R²**: rolling-origin, free-running (24-month) forecast R² for monthly
  sunspot numbers (maximize).
- **Vol/w³ bound**: largest proven universal lower bound on `Vol(K)/w³` over all
  convex bodies `K ⊂ ℝ³` of constant width `w` (maximize; the conjectured
  optimum is `≈ 0.419860`).
- **C_BA**: smallest proven uniform coefficient in
  `‖B‖_{Lᵖ→Lᵖ} ≤ C_BA·(p*−1)` for the Beurling–Ahlfors transform, over all
  `1 < p < ∞` (minimize; the conjectured optimum is `1`).
- **regime exponent**: infimum of the power-law exponents `u` for which
  `m/nᵘ → ∞` is known to force the asymptotic formula for `N(n,m)` (minimize;
  the endpoint value itself is not claimed).
- **log exponent**: smallest proven `k` in `m(ε) = O(logᵏ(1/ε))` for
  commutators within `ε` of the identity (minimize; the matching lower bound
  is `k = 1`).
- **dimension settled**: highest dimension `n` for which every real
  `n`-dimensional normed space is known to contain `n + 1` equidistant points,
  as conjectured by Petty (maximize).
- **conjecture status**: status of the unrestricted claim that every closed
  manifold admitting strictly positive sectional curvature admits an effective
  smooth circle action. The counterexample has `π₁ ≅ (ℤ/6)²`; the simply
  connected version remains open.
- **board non-CSS codes with exact d**: number of the board's 184 general
  stabilizer codes whose Pauli-weight distance is proven exactly, not only
  bounded (maximize).

> **Note.** The results above were current as of **2026-07-10**, except
> `3d_blaschke_lebesgue`, added **2026-08-17**, the three entries added
> **2026-08-19**, `petty_dimension_five` and `yau_circle_action_conjecture`,
> added **2026-11-02**, and `hyqec`, added **2026-11-03**. Several of these
> problems live on public, continuously-updated leaderboards; later entries there
> may *warm-start from Hyra's published solutions* to reach still-better numbers.
