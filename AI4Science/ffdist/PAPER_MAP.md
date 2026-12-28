# Paper-to-Code Map (`FFDist`)

This document maps every unified checker mode, formal Lean 4 theorem, producer
binary, and experimental table in the manuscript (*Fast and Formally Verified
Distance Determination for Quantum Codes and Circuits*) to the exact files and
CLI commands in this repository.

## 1. Unified Lean 4 Checker Suite (`./bin/ffdist`)

All seven native Lean 4 checkers compile from a single deduplicated,
Mathlib-free Lake package (`lean/lakefile.lean`, Lean 4.32.1, `52` compiled
`.olean` modules verified by standalone `leanchecker` via `make verify-lean`).

| Paper Mode | Domain & Track | CLI Command | Lean Entry Root | Core Executable Modules | Trace Format(s) |
| --- | --- | --- | --- | --- | --- |
| `Direct` | Direct circuits & classical LDPC | `./bin/ffdist direct` | `lean/DirectMain.lean` | `lean/CDCert/{Core,CoreAll,FastCore,PunctCore,StreamCore}.lean` | `CDLT2`, `CDLC1` |
| `Direct-Q` | Direct circuits + quotient pruning | `./bin/ffdist direct-q` | `lean/DirectQMain.lean` | `lean/CDCert/*`, `lean/TwoLevel/QuotCore.lean` | `CIRCUIT_Q` |
| `Code-Fast` | Static stabilizer & CSS codes (bitmask P6) | `./bin/ffdist code-fast` | `lean/CodeFastMain.lean` | `lean/Code/{ExecQ,ExecQFast,ExecQP6,ExecQSetupV2Core,ExecQSetupV3Core}.lean` | `CODE_V1` (`TL1B`) |
| `Code-Q` | Static codes + quotient-leaf streaming | `./bin/ffdist code-q` | `lean/CodeQMain.lean` | `lean/Code/{ExecQ,ExecQQ,ExecQS}.lean` | `CODE_Q_FRAMED`, `TL1S` |
| `PL-Fast` | Project-and-lift circuits (bitmask P6) | `./bin/ffdist pl-fast` | `lean/PLFastMain.lean` | `lean/TwoLevel/{ExecCore,ExecFastCore,ExecFastP6}.lean` | `TL2_L1`, `TL2_L2` |
| `PL-Q` | Project-and-lift circuits + quotient pruning | `./bin/ffdist pl-q` | `lean/PLQMain.lean` | `lean/TwoLevel/{ExecCore,QuotCore}.lean` | `TL2_Q` |
| `PL-Compact` | Project-and-lift compact traces (Fast32) | `./bin/ffdist pl-compact` | `lean/native_runtime/Main.lean` | `lean/V3Fast32*.lean`, `lean/V3Native*.lean`, `lean/native_runtime/VerifiedCore.lean` | `V3B1` |

## 2. Formal Proof Suite (`lean_proofs/`, verified via `make verify-proofs`)

All `165` proof and specification modules build in one self-contained Lake
package (`lean_proofs/lakefile.lean`, requiring `FFDistCheckers` from `../lean`
and Mathlib `v4.32.1`) and pass standalone `leanchecker` with zero `sorry`,
zero `native_decide`, and standard axioms only (`propext`, `Classical.choice`,
`Quot.sound`).

### 2a. Core Soundness & Refinement Modules (Appendix B.3)

| Layer / Track | Specification & Soundness Modules (`lean_proofs/`) | Key Theorems |
| --- | --- | --- |
| Direct & classical (`Direct`) | `CDCert/{Basic,Spec,Nodes,Cover,Transfer,Impl,ImplSound,CheckSound,AllSound,TransferSound,FastMain,StreamProof,PunctProof}.lean`, `Axioms.lean` | `fullCheck_sound`, `stmt_streamFullSound`, `stmt_streamPunctSound` |
| Project-and-lift (`PL-Fast`, `PL-Q`) | `TwoLevel/{Spec,Proj,StrongMin,S0,L1Sound,L1Cover,L2Sound,Compose,ExecCompose,FastMainF,FastP6Main,QuotSound,QuotExec,QuotExecF}.lean`, `TwoLevel/{Axioms,FastP6Axioms,QuotAxioms}.lean` | `stmt_twoLevelSym`, `stmt_execTwoLevelSym`, `stmt_fastP6TaskChecked`, `stmt_quotCheckFExec` |
| Static codes (`Code-Fast`, `Code-Q`) | `Code/{Spec,Stab,Reduce,ReduceQ,ExecComposeQ,ExecComposeQQ,ExecQSProof,FastQMain,FastQSetupV3,FastQP6Main}.lean`, `Code/{Axioms,AxiomsQ,QS1Axioms,FastQSetupV3Axioms,FastQP6Axioms}.lean` | `stmt_execCode`, `stmt_execCSS`, `stmt_execCodeQ`, `stmt_streamTaskQ`, `stmt_fastTaskQP6CheckedShared` |
| Group & circuit quotient (`Direct-Q`, `PL-Q`) | `Group/{GenCompose,GenFastComp,GenAxioms,GenFastAxioms}.lean`, `Circ/{CircQ1,CircQ2,CircAxioms}.lean` | `stmt_execCodeGenF`, `stmt_execCircuitQGenFull`, `stmt_execTwoLevelQSym` |
| Compact V3B1 (`PL-Compact`) | `V3Dual.lean`, `V3RowPack.lean`, `V3Native{RowSum,SetupProof,StateProof,PackProof,SeparatorProof,SlackProof,NodeProof,DualProof,DualBytesProof,LeafProof,Compose,EntryProof}.lean`, `V3Fast32*Proof.lean` | `checkTask_sound`, `execTwoLevelSym_semantic`, `nodeDirect_eq` |

### 2b. Campaign Closure & Analytical Theorems (`lean_proofs/FFDistProofs/`)

| Module | Key Proved Theorems | Manuscript Reference |
| --- | --- | --- |
| `lean/native_runtime/VerifiedCore.lean` | Shared executable `parseMatrixTokens`, `checkWitnessCols`, `checkFramedSlice`, `intervalsCover` (exposed via standalone `ffdist pl-compact --prepare/--l1s/--l1f/--cover/--witness`; `--l1f` calls proved `checkFramedSlice`, while `--l1s` reads frames in IO glue) | Sec. 3.4, Fig. 4, App. B.2–B.3 |
| `lean_proofs/FFDistProofs/V3FullCompose.lean` | `execTwoLevelV3_sound`, `execTwoLevelV3Full_sound`, `execTwoLevelV3Sym_sound`, `checkFramedSlice_sound`, `intervalsCover_sound`, `execTwoLevelV3FramedFull_sound` | Sec. 3.4, App. B.3 |
| `lean_proofs/FFDistProofs/WitnessAndParser.lean` | `checkWitnessCols_sound`, `execTwoLevelV3ExactDist_sound`, `parseMatrixTokens_wf`, `parseMatrixTokens_encode_roundtrip` | Sec. 3.4, App. B.3 |
| `lean_proofs/FFDistProofs/ChannelClosureAndDoubling.lean` | `channelClosure_distGt_iff`, `channelToMat_distGt_iff`, `symplecticDoubling_css`, `symplecticDoubling_yfree_exact`, `isoTransfer_distGt_iff` | Lemma `lem:merge-faults`, App. B.1, App. B.3 |
| `lean_proofs/FFDistProofs/EndpointHook.lean` | `endpoint_hook_schedule_bound`, `endpoint_hook_family_bound`, `endpoint_hook_family_optimal` | Thm. `thm:schedule-endpoint` (App. A.1) |
| `lean_proofs/FFDistProofs/RingReduction.lean` | `ring_lower_bound`, `ring_threshold_finite_iff`, `ring_threshold_iff` | Thm. `thm:ring-threshold` (App. A.3) |
| `lean_proofs/FFDistProofs/ColorCodeFamily.lean` | `color_face_lower_bound`, `staggered_boundary_hook_upper`, `color_uniform_openDist_exact`, `color_uniform_min_eq` (abstract round & boundary-hook model) | Thm. `thm:colour-family` (App. A.2) |
| `lean_proofs/FFDistProofs/ColorCode876.lean` | `mem_allValidOrders_iff`, `allValidOrders_length`, `allValidOrders_nodup`, `c3Reps_length`, `allValidOrders_bdy_counts`, `every_validOrder_has_bdyPair` (pure kernel reduction) | Thm. `thm:colour-family` (App. A.2) |

## 3. Search Producers (`producers/bin/`, built via `make producers`)

| Domain | Binaries | Source Directory |
| --- | --- | --- |
| Static codes (CPU) | `code_bnb`, `code_bnb_q`, `code_pack_q`, `code_css_x` | `producers/code_cpu/` |
| Static codes (GPU, `sm_90`) | `code_gpu_server`, `code_gpu_worker`, `code_stream_q` | `producers/code_gpu/` |
| Project-and-lift (CPU) | `pl_level1`, `pl_level2`, `pl_compact`, `pl_to_compact` | `producers/pl_cpu/` |
| Direct circuits & classical (CPU) | `direct_bnb`, `direct_q`, `direct_pack_q`, `direct_stream_gen`, `direct_stream_check` | `producers/direct_cpu/` |

## 4. Manuscript Section & Table Crosswalk

- **Section 3.4, Figure 4, & Appendix B.3** (Formal certification, trust boundary, and theorem map): `lean/` + `scripts/verify_lean.sh` (`52/52` checker `.olean` modules) and `lean_proofs/` + `scripts/verify_proofs.sh` (`165/165` proof `.olean` modules), totaling `217` independently `leanchecker`-verified modules.
- **Section 4.1 & Table 2** (Flagship non-CSS codes vs. matched CSS codes): `CODE_V1` stored-trace format replayed by `Code-Fast` (historical runs used the baseline code checker on `[[452,115,18]]` and `[[488,123,22]]`, and the proved fast code checker on `[[568,143,22]]` and the leaderboard batches); `[[485,97,25]]` used GPU streaming into the `Code-Q` streaming checker.
- **Section 5.3, Table 9, & Figure 7** (Optimized Lean 4 checker instruction costs): `PL-Fast` (`316.3` B), `Code-Fast` (`75.35` B / `19.44` B / `365.5` B), and `PL-Compact` (`70.72` B).
- **Section 5.3, Appendices A–B, & Tables 10–13** (Resource accounting, schedule hook gaps, lattice-surgery & classical LDPC results): compact offline regression tests across all 7 checkers, `VerifiedCore` CLI modes, producer roundtrips, and Python adapters are provided in `scripts/run_tests.sh` (`make test`; full multi-day/PB experimental runs use the same binaries on the full datasets).
