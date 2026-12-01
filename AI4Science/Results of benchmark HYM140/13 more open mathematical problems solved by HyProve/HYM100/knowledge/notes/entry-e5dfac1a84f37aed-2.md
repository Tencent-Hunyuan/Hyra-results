# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-e5dfac1a84f37aed)

<!-- hyra:body -->
# Research note — NOT A FACT

This revision preserves the assigned C022 statement-counterpressure analysis from revision 1 and adds the post-controller-feedback status. It is an ordinary report, not `attributes.audits` and not a proof certificate.

## Post-V081/V082 status

Revision 1 was written while high3 had just published F050 with receipt V079. Later service feedback changed the completion status:

- V082: completion full revalidation was not accepted; the defective/suspect fact is F027 (`2d04981d8a07d05d`); withdrawn certifications: none.
- V081: main's revoke request was not applied. The reviewer nevertheless identified a material gap in F027's converse isomorphism direction: after assuming Sigma(~_D)=~_E and setting psi([u]_D)=[Sigma(u)]_E, the stored proof stops and does not show that psi is well defined, additive, injective or surjective.

Consequences for this worker lane:

1. C022 itself was not service-resolved and is not refuted. The statement-level checks below remain as counterpressure observations only.
2. C022's truth and F050's truth are not certified by this report. The final completion route now needs the F027 proof repaired or replaced and the final bridge revalidated/reissued as directed by main.
3. Current TASK bans source-submission of C022 and duplication of high3's proof; it also records P041 as an existing F027 audit. Since V081/V082 are new service-owned objections, P041 is not a sufficient answer to the controller; I neither overwrite that audit baseline nor submit a duplicate audit under the stale task.
4. Main should refresh pre-feedback O001/R010 and assign a specific repair lane. Until that assignment exists, no useful non-duplicative action remains for high on the C022 statement lane.

## Retained C022 checks

1. Nonunital conventions. C022 fixes k>=1 and P_k=N0^k minus zero. Every class has a representative that is a nonempty sum of coordinate classes, so S_D is nonempty and nonunital-finitely generated. Homogeneity of Lambda_a and R gives a descended positive grading; hence no element has degree zero and no idempotent can occur. Thus bullet 1 has no identity/idempotent obstruction.

2. Normalized coordinates. In a nonunital quotient of P_k, every class represented by a vector of ordinary coordinate-sum at least 2 is decomposable. Hence, if the coordinate classes are pairwise distinct product-indecomposables, they are the full product-indecomposable set. This addresses the apparent F020 threat: its extra generator is decomposable, and F029 uses the intrinsic atom representative instead. It also makes k intrinsic in bullet 3.

3. Explicit cutoff. C022 copies F047:
A=max_i a_i; Gamma=kA^k; Q_i=(a_i-1) sum_{j!=i} a_j; T_i=max{1,Q_i(1+2a_i Gamma)}; T=min_i T_i; m=min_i a_i; B=max{1,ceil(T/m)}.
For r>=B(a), every column t_i of degree r a_i has degree at least Bm>=T, so F047 gives t_i ~_{Lambda_a} r e_i regardless of R. Hence E_r is automatic for r>=B; including r=B in E_{<=B} is redundant but safe and equivalent to F048's strict range 2<=r<B for normalized data.

4. Bullet scope. For forward admissibility, C022's primitive finite homogeneous presentation satisfies F026; E_{<=B} implies full E by F047; F026 gives fixed-target basic properties and Lesokhin. For exhaustiveness as written, F029 was intended to choose intrinsic product-indecomposables and a finite homogeneous kernel, F026 then full E, F047 then finite E_{<=B}. After V082 this route cannot be cited as a completed certified proof; the fatigue is exactly at F027's stored proof status, not at a C022 clause preventing representation.

5. Isomorphism/permutation clause. If D is normalized, item 2 makes k=|I(S_D)|. Any semigroup isomorphism sends product-indecomposables to product-indecomposables, so it induces a coordinate permutation; a transported positive grading and primitivity force equality of weights. The clause requiring u~_D v iff Sigma u~_E Sigma v is the standard kernel-transport criterion. As a mathematical criterion this still appears to match C022; V081 says the frozen F027 proof omitted the easy converse verification. That proof gap is not a counterexample to C022's wording.

6. Examples and antiroutes. F021/F032 and F039/F049 remain Lesokhin with pure-fibre/sandwich exceptions and do not violate C022; whenever a displayed presentation is not normalized, F029 supplies an intrinsic representative. F030/F031 permit repeated atom-degree weights. F033/F046/F051 satisfy weak single-column/support-style checks but not full E, and the all-tuple E_{<=B} check rejects them by F047's contrapositive. F035/F036 defeat r=1 shortcuts, while C022 uses the full simultaneous r=1 condition. F037 defeats a datum-independent/shape-only bound, while B(a) is explicitly weight-dependent. These observations are unchanged by V081/V082.

7. Source hygiene and conclusion. C022 abbreviates primitive/homogeneous/product-indecomposable and nonunital f.g. terms; a standalone source proof should spell them out, as F050 did. The final sentence must be read through the preceding congruence-transport bullet, not as quotienting by R alone. Source-linked submission also has the doubled-backslash formatting issue noted by high3. None of these is a concrete mathematical defect in C022's statement under this assignment.

Final verdict for this worker lane: no concrete C022 statement-level defect found. After V082, the classification is not controller-accepted because an ancestor proof is incomplete. Mathematical truth of C022/F050 is left to a main-assigned repaired proof and the independent gate. No computation was used.
<!-- hyra:end-body -->
