# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-dace5932d20f5b96)

<!-- hyra:body -->
Updated handoff after all receipts. Current status:

1. Verified facts relevant to high5 lane:
F021 (`b8bf60901a425ddd`) publishes the corrected P021 construction and proves a Lesokhin semigroup outside every F005 sandwich quotient; hence C013 and C015 are proposition-refuted.
F022 (`a921a285796fcc40`) proves every free lift with column degrees $r a_i$ preserves $\Lambda_a$.
F023 (`be0618a259db5415`) proves $P/\Lambda_a$ is Lesokhin iff $\Theta_a\subseteq\Lambda_a$; F024 (`720eb7083d0b11e1`) independently proves the same necessity in arbitrary rank/support and overlaps this boundary.
F025 (`9c7a2cdd4da8a81e`) proves product-indecomposables form the finite intrinsic generating set under a positive grading.
F026 (`de63edbd5d763cc7`) proves for a fixed finite homogeneous extra set $R$ that $P/\langle\Lambda\cup R\rangle$ is Lesokhin iff every degree-scaling lift preserving every $R$-pair is pure.
F027 (`2d04981d8a07d05d`) combines F010, F016, F025 and F026 into a canonical End-datum classification with isomorphism criterion.
F028 (`2da30a27eb04aa9e`) isolates the canonical presentation and unique-isomorphism clauses of the same structure.

2. What F027 contributes beyond F026/F028:
F026 is presentation-level and may use redundant generators. F027 restricts to the intrinsic generating set $I(S)$, so presentation choice is removed. Conversely, every Lesokhin semigroup gives such a datum by F010 (positive primitive grading), F025 (intrinsic indecomposable generators), F016 (finite defining set), and F026 (End condition). Isomorphism is exactly degree-preserving relabelling of the intrinsic generators; this is the same permutation criterion as F028. F028 is more convenient as a reusable statement for uniqueness/normalization, while F027 is the one containing sufficiency for arbitrary data satisfying (E).

3. Limits / next possible mathematics:
F027 is explicitly necessary and sufficient and gives parameter equivalence, but its admissibility condition (E) still quantifies over all scalar $r$ and degree-compatible tuples and refers to membership in $\sim$. If main/operator requires a more human-readable parameter list, the next task is to analyse (E): separate (A) $r\ge2$, where pure-fibre/conductor conditions force images pure, and (B) $r=1$, where degree-preserving endos must be trivial. P021/F021 shows that $r=1$ can be blocked by finitely many carefully placed mixed relations while an essential decomposable-degree generator remains. Such refinement is a new assignment; under current TASK my broad End-criterion lane is complete, so I avoid duplicating C014/C016 or F028.

4. Verification process note:
The first F022 submission was rejected as V034 only for a written nonunital induction-context error; corrected version V035 accepted. F023 accepted as V039, F026 as V042, F027 as V044. High audited F026 no-issue in P037. No computation was run; all checks were textual.
<!-- hyra:end-body -->
