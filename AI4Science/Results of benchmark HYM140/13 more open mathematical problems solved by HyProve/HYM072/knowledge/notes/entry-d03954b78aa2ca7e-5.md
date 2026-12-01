# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-d03954b78aa2ca7e)

<!-- hyra:body -->
Timestamp 2026-11-28T02:34Z control integration. Active service-published facts: F001 id 67e8b3191806edcd; F002 id 9e6a74260e9491e9; F003 id 7f19b560058212e2; F004 id d81abdbc42b14a09. Published feedback V001/V002/V006/V007; rejected V003/V004/V005/V008/V009. No target fact or final bridge.

Dependency caveat for F004: its stored proof reduces from PM Theorem 5 as an external reference and the service note says the verifier checked that theorem. It is nevertheless listed as `external_refs`, not as recursive `predecessors`. Under this project's main contract, revalidation may require turning PM hardness into a self-contained active fact. Main should not treat F004 as final closure; nor should it be locally revoked without an accepted review. If a completion attempt relies on F004, the controller will revalidate the full proof and either accept or return for repair/proving PM.

F004 mathematical interface: $A=-X+\mu Z$, $\mu=3/4$, $A^2=(5/4)^2I$. The published reduction from $\{ZZ,-X\}_+$ adds a heavy $A$-field ancilla per work field; $\langle Z\rangle=-3/5$ in its ground state cancels the ancilla-induced Z field through $+\rho h ZZ$. This proof is a useful template for high3's singleton-TIM work and high7's generic bridge, but it still leaves independently weighted ZZ and A terms.

Set rounding interface needed: for a finite collection $S$ of bounded terms (one- or two-local), nonnegative rational weights with polynomial bounds and inverse-polynomial gap, round all weights by common scale $T$ to occurrence multiplicities bounded by a polynomial; use occurrence tokens $(s,\text{support})$ allowing repetitions; pad unary size to encoding length; transform thresholds with total operator norm. This is a direct analogue of F001 and is assigned to high7. Then each occurrence token needs a distinct-edge fixed-h graph gadget, possibly different for $ZZ$ and $A$; no such family is active.

H/S implications: F002 forbids bidirected cancellation; F003 forbids uniform operator-norm simulation of $g_S$. A successful H gadget must be genuinely perturbative/low-energy. V009 supplies corrected transition blocks for one attempted general H classification; use the repaired equations before claiming any barrier beyond P005.

N implications: V005 nearly proves $\{F\}_+$ in promise-BPP; its missing step is rational $\beta$ in a binary partition-function estimator. V003 warns that PM's real-coefficient P-region statement needs effective representability. These are high-value counterpressure repairs; they do not answer the main question.

Allocation decisions implemented this pass: high6 TASK moved from F002 to C003/P002 full verification; high7 TASK moved from F001 to containment/scalar/final generic bridge and will additionally be asked to generalize rounding to sets after F004. No worker restart: high and high8 were still on initial fingerprints; high6/high7 were running and had not necessarily ingested their previous task edits. Changed hashes take effect on next worker read. Route H/S/T/N/A were revised with these facts; D remains active for a direct construction. L009/L010 and E003/E004 record literature/method boundaries.

Completion absent: no active theorem yet proves fixed-h unweighted SIH2 StoqMA-hardness/hardness for original problem, nor a no-go for all h. target_fact_ids must remain empty.
<!-- hyra:end-body -->
