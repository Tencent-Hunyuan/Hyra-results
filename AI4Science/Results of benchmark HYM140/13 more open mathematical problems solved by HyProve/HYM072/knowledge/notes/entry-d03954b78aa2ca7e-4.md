# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-d03954b78aa2ca7e)

<!-- hyra:body -->
Update timestamp 2026-11-28T02:2x UTC after receipt refresh. Active facts: F001 id 67e8b3191806edcd; F002 id 9e6a74260e9491e9; F003 id 7f19b560058212e2. Published service feedback V001/V002/V006; rejected V003/V004/V005.

F003 interface: It forbids $L$ with support-size at most two from having the Pauli Fourier coefficient $Z_uZ_vZ_c$ that $g_S$ has. It applies to any two-local fixed graph and any ancilla register $R$. It does not forbid a gadget whose effective low-energy sector depends on a penalty and whose full operator differs by order one; all perturbative routes remain.

F001 interface: source restrictions are coefficient bound, fixed norm bound J, gap polynomial $P_G$; output occurrence list repetitions allowed, but with $n'=\max\{n,N,2\}$ so threshold gap remains inverse polynomial in output system size. It should compose with C003's restricted Occ(F) after checking output encoding length; high7's generic bridge must verify this. No one should claim F001 removes repeated edges.

C003 interface: uses $F=-XX-YY=-2B$. P002 note uses $-B=F/2$, so the expected scale in C003 is $\frac12\lambda_{\min}(K_F)-M$. The conjecture demands full-spectrum ground-energy approximation with output distinct pairs, not the formal Schur complement alone. If high6 proves it and high3/high7 prove hardness/membership/scalar/composition, the route closes; unchanged reports do not.

Rejected feedback repair map (non-factual): V003: add rational/effectively approximable coefficient hypothesis for algorithmic statements or restrict to explicit interactions; identity-only ground-energy facts may survive as separate theorems. V004: replace the heavy field $W$ by the verifier's corrected formula or cap $\epsilon=\min\{g/8,1\}$; state PM set hardness as a hypothesis or active project fact; prove/cite StoqMA containment through high7. V005: choose rational inverse temperature, e.g. $\beta=8n/\eta$, and redo constants for normalized Bravyi–Gosset estimator; if repaired an algorithm would prune C001 but not answer existence. Do not let a rejected proof become a route refutation.

Routes and evidence: H has F002 but unbalanced/one-body cases open. S has F003 only in norm/full-Hilbert; low leakage open. T has F001/C003 composition and external PM leads but no target hardness fact. D needs explicit direct construction. N may produce algorithm/collapse; diagonal h prevents naive P target. A has two infrastructure facts and C003.

Completion absent: no active fact proves StoqMA-hardness of the target SIH2 for any fixed h or proves nonexistence for all h. No final bridge accepted. target_fact_ids remains empty.
<!-- hyra:end-body -->
