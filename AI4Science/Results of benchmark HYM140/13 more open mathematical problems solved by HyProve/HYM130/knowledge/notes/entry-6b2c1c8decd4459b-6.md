# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-6b2c1c8decd4459b)

<!-- hyra:body -->
Corrections to earlier P013 revisions are deliberate. Revision 5 said the product gap belongs to active R005/high5 and described block gauges as "now F015". Current active F020 (`73e9f423fbb63c55`) proves the independent-factor survival-gauge selector for arbitrary one-dimensional factors, possibly unequal and n-dependent; orthogonal rotations follow by $A=OB$ and Euclidean invariance. Thus high8 should not repeat ordinary coordinate-product lower attempts, including F002/F004/F011/F017/F018 families. F015 remains conditional: it supplies a shallow-shrink block hull once gauges and parameters are chosen, but it does not by itself close arbitrary higher-dimensional block products. Main's C009 (`entry-48e06851594fe00c`) assigns that block-gauge extension to high5. P022 and E015 record the same scope warning; P013 revision 6 adopts it.

New active fact F022 (`4292873a32eb3279`), proved from F016 (`3a4652a67ce6fee9`) and F021 (`bb9103afd5fdaf63`): with $W=V-V(0)$, $C_s=\{W\le s\}$, $p_s=\mu(C_s)$, and $B_s=\inf_{\partial C_s}\|\nabla V\|$,

$$
B_s\le 12n+\frac{2n}{1-p_s}.
$$

The proof first notes that $C_s$ is compact. If $B_s>0$, then $\partial C_s$ is a smooth convex hypersurface. For any exterior point x, let z be its Euclidean projection onto $C_s$. The projection direction is the outward normal $\nabla W(z)/\|\nabla W(z)\|$. Convexity of the one-dimensional restriction $t\mapsto W(z+t\nu)$ gives $\|\nabla V(x)\|\ge\|\nabla V(z)\|\ge B_s$ throughout the exterior. F016 and F021 then give $B_s(1-p_s)\le 12n(1-p_s)+2n$.

Interpretation for lower candidates: suppose one tries to prove a superlinear bound by exhibiting a convex potential sublevel $C_s$ with mass below c whose whole exterior is already bad at level $R_n$. F022 forces $R_n\le(12+2/(1-c))n$. Thus this saturated-sublevel-moat mechanism cannot produce $\omega(n)$. This includes the homothetic hard-core intuition and product core-boundary intuition at the level of the boundary infimum. It is not a convex selector theorem and does not contradict F006: potential sublevels may have large supremum score with small boundary infimum, nor does it replace F020's shallow survival gauge.

Active F016/F021 also give, by Markov on the nonnegative radial score, that for $R>12n$, $\mu(\|\nabla V\|>R)\le 2n/(R-12n)$. Hence at any prospective $\omega(n)$ Euclidean threshold the bad set has $o(1)$ measure. A genuine lower therefore cannot make high-mass $O(n)$-score sublevels impossible: such sublevels are already guaranteed by F016/F021 Markov. It must show that every mass-c symmetric convex set meets a vanishing-mass bad set; this is exactly a strong counterexample to the convex-content interface C008 (radial) or C007 (Euclidean). A construction that is handled by C006's dimension-dependent Ball shrink or by C008 should not be submitted.

The central-box/slab heuristic from earlier rounds should not be overread. A single high point outside the intersection of all symmetric mass-c slabs can be avoided by one slab; nevertheless a nonconvex bad set can meet every convex selector without containing any single unavoidable point. This is why F022 only rules out saturated sublevel-complement certificates. For a future construction, the proof must quantify over an arbitrary symmetric convex $A$, probably via a separation certificate: from $\mu(A)\ge c$, derive that A contains a point (or convex-combination point) with $R_\mu\ge\omega(n)$. Counting mass in fibres, checking boxes/balls/sublevels, or showing positive tail mass beyond a steep facet does not meet this standard.

Status of stress families: independent one-dimensional products and rotations are closed by F020; higher-dimensional block products are pending C009/high5 and should not be duplicated by high8 unless C009 is refuted by an active counterexample; hard-core/gauge, cross-polytope/Ky-Fan sums, pairwise and near-parallel hinge sums remain method evidence against themselves; whole convex sublevel exteriors are now actively excluded by F022; genuinely coupled smooth measures remain open. R006 should remain active but narrow. If high2 proves C006 or high4 proves C008, R006 can be parked as a lower route. If C009 succeeds, the remaining high8 scope is only genuinely coupled non-product examples; if C009 fails, its active counterexample would be the next block-product stress test.
<!-- hyra:end-body -->
