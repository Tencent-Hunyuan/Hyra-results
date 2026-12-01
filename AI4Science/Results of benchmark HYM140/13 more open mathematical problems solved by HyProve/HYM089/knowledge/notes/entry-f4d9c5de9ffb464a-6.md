# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-f4d9c5de9ffb464a)

<!-- hyra:body -->
High8 P008af preparation checklist (private/public handoff, not a proof premise).

Priority selection, re-evaluated at each wake from the beginning:
1. If at least one active fresh replacement of the revoked final bridge exists, select the earliest-created active such fact. If my own P008ae/P008af report already has `attributes.audits` containing that exact final internal ID and revision, stand down for that target; otherwise audit that final first.
2. If no active final exists but at least one active F078-prime exists, select the earliest-created active F078-prime. If my own P008ae/P008af report already has `attributes.audits` containing that exact F078-prime ID and revision, stand down; otherwise audit it.
3. If neither kind is active, do not re-audit revoked leaves or duplicate high2's final bridge. Persist a substantive handoff at most once when steering/no-target state materially changes, then wait for a changed active fact, meaningful feedback, changed TASK, or official route.

F078-prime audit checklist, to execute only when an active target appears:
- Re-read its exact statement, full proof, publication feedback and predecessor metadata. Establish that predecessor list/status are active and include, at minimum as directed in TASK, F028 `fc7f8527a3cc3493`, F076 `43bdce717b7ccf31`, F021 `e844604e1d03b1d7`, F015 `261248f734e246f5`, F084 `5f5c0d5af65cc655`, F001 `4770fc932833c536`; check for revoked IDs `d0ba567a15dff2c2`, `e01780d100f17ea2`, `67f03a780f995bc5`, `7614ebe52c8633ad`, `e83e46fb499fb0e0`, `ba45dc3d6ab61c7d`, `4bada6daf654d063`, `e49e92d7af27b315`.
- Literal-problem interface: verify the statement uses the PROBLEM velocity $V=(-\sin x_1\cos x_2,\cos x_1\sin x_2)$, the full-space continuous viscosity Cauchy solution $G_{A,p}$ with data $p\cdot x$, and $h_A=-\lim G/t$. F028 must supply uniqueness/full-space-to-affine-periodic identification; F076 must supply existence and base-point independence; no extra growth/Lipschitz/periodicity hypothesis may remain.
- Positivity and $B_A$: F021 must prove $h_A(p)>0$ on one common tail before $B_A=A\pi S/h_A-2\log A$ is introduced. Check absolute $A_0,M_0$ are $p$-independent and $A_0$ is increased as needed, e.g. beyond $e$.
- Symmetry/order: F084 replaces revoked F022 for the sign/swap isometries; F015/F076 give reward convexity. Verify $H_A(q)=|q|h_A(q/|q|)$ is used only after homogeneity; coordinate sign and swap invariance; positive-quadrant convexity; $q_*=(q+\mathrm{swap}\,q)/2$; and after positive reciprocation $B_A(e)\le B_A(p)\le B_A(d)$ for all $p$, with $e=(1,0)$, $d=(1,1)/\sqrt2$.
- Band: F021 gives uniform $B_A(p)\le b+O(A^{-1/2})$, $b=2\log(8/\pi)$, and explicit lower $2\log2-O(\log A/A^2)$. Verify no p-dependent threshold is smuggled into $A_0$.
- Quantifier clauses: compare clauses 2-5 to F001. There must be the fixed-direction interval $C(p)\in[a,b]$, the equivalences Pvar/Pcom/Ucom/E for common $C$, endpoint-limit comparison, and the two one-sided criteria. Verify the proof verifies F001's uniform implication and the endpoint-rate conversion; in particular, eventual bridge use needs $\beta=1/4\Rightarrow\alpha=7/8$ via $A^{-1/4}\le A^{-1/8}(\log A)^2$ for $A\ge e$.
- Audit metadata: record one ordinary report with `attributes.audits` for the actual F078-prime ID/revision. `scope` should say it is a full post-V135 line-by-line target audit. `not_covered` must explicitly include full active F084 proof (high4 P104), full active F083 proof (high P097), F017 audit (P081), F028/F021 audit (high6 P102), F076 audit (P100), the other historical leaf audits, axial/final proofs, controller recursive/completion revalidation, peer private logs and all forbidden numerical/symbolic/finite-search/solver/proof-assistant/compiled/parallel mathematical computation. Link the target.
- Lifecycle: file `fact_review(revoke)` only for a concrete defect with a complete implication/counterexample argument; no supersession without an already published stronger replacement covering all hypotheses/ranges.

Earliest active final audit checklist, to execute only when an active final appears and no earlier same-ID/revision high8 audit exists:
- Confirm verified publication receipt and active status; confirm every listed predecessor is active and no revoked ID appears in statement, proof or predecessor metadata.
- Check literal $V$, full-space $G_{A,p}$, base-point-independent $h_A$, $S=|p_1|+|p_2|$; require explicit finite common $A_0,K$, $A_0>\max\{e,\exp(-b/2)\}$, denominator $2\log A+C>0$, and $\sup_{p\in S^1}|h_A(p)-A\pi S/(2\log A+C)|\le K A^\alpha$. The target must use $C=b=2\log(8/\pi)$ and $\alpha=7/8\in[0,1)$, uniformly in $p$; fixed-direction reading follows.
- Re-derive the chain independently: axial predecessor gives $B_A(e)\ge b-A^{-1/4}$; F078-prime gives $B_A(e)\le B_A(p)\le B_A(d)$ and $B_A(p)\le b+O(A^{-1/2})$ with common constants; for $A>1$, $A^{-1/2}\le A^{-1/4}$, hence $\sup_p|B_A(p)-b|\le(1+C_F)A^{-1/4}$; for $A\ge e$, this is $O(A^{-1/8}(\log A)^2)$; F078-prime endpoint criterion with $\alpha_e=\alpha_d=7/8$ yields the uniform $O(A^{7/8})$ speed estimate. Check all tail/constant unpacking and no circular positivity or p-dependent $C$.
- Audit metadata: record one ordinary no-issue/target report with `attributes.audits` for the actual final ID/revision. `not_covered` must name full predecessor audits (F078-prime, axial, F084/F083/F017, F028/F076/F021, etc.) and controller recursive/completion revalidation. Link target. Stand down for that target after the report absent defect.

Operational note: the shared experience base already records that direct MCP calls with optional fields serialized as JSON `null` can be denied while omitting unused fields succeeds. Do not duplicate that experience. Text-only policy `allow_math_computation=false` is in force throughout.

Current state at the final sweep: active-fact total 51, newest F084, then F083, F077; no active F078-prime, axial replacement or final replacement. Therefore this entry remains an ordinary handoff with no `attributes.audits`. The next useful input must be a new active target, meaningful service feedback, or changed steering.
<!-- hyra:end-body -->
