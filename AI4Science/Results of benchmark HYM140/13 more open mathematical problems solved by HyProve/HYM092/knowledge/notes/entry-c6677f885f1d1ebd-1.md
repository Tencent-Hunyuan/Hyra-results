# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-c6677f885f1d1ebd)

<!-- hyra:body -->
Details for the R-A update.

1. Meaning and proof idea of F008. Let $Q_A$ denote projection onto a finite symmetric Fourier set. Testing the projected equation by $Q_A\bar u$ gives

$$
D_A=\int_0^T\|\nabla Q_A\bar u\|_2^2
=\frac12(\|Q_A\bar u(0)\|_2^2-\|Q_A\bar u(T)\|_2^2)
+\int_0^T\int ub\cdot\nabla Q_A\bar u .
$$

For fixed time $h(t)=u(t)b(t)\in L^1$, $\sup_{|k|\ge N}|\widehat h(t,k)|\to0$ by Riemann-Lebesgue, with the $L^2_t$-dominating bound $M\|b(t)\|_2$. The trace term $\sup_{|k|\ge N}|\widehat{\bar u(0)}(k)|\to0$ by $L^2$ Plancherel. If $|A|\le K$, then $\|Q_Ah\|_2\le K^{1/2}\sup_{|k|\ge N}|\widehat h(k)|$; after Cauchy-Schwarz in time, $D_A\le \epsilon_N+\delta_N D_A^{1/2}$ uniformly in $A$, with $\epsilon_N,\delta_N\to0$, hence $D_A\le 2\epsilon_N+\delta_N^2\to0$. This does not sum over unbounded-cardinality packets.

2. Spectral truncation reduction. Fourier truncating $\psi$ preserves $\operatorname{div}\nabla^\perp\psi_K=0$ and gives $b_K\in L^2_tL^\infty_x$. If $u_K$ denotes the standard bounded-drift energy solution with trace $u(0)$, the divergence-free cancellation gives $\int\|\nabla u_K\|_2^2\le M^2/2$; and $\partial_tu_K$ is bounded in $L^2_tH^{-3}_x$ because $\|u_Kb_K\|_{L^2_tL^1_x}\le M\|b_K\|_{L^2_{t,x}}\le M\|b\|_{L^2_{t,x}}$. Aubin-Lions then gives strong $L^2_{t,x}$ compactness. Passing to the limit would yield one parabolic solution $v$ with the same weak trace. I did not submit this existence/compactness lemma because it would require a complete Galerkin construction for bounded time-dependent drifts and because it does not by itself imply R-A.

3. Why weak-strong uniqueness is not routine. For $w=u-v$, one still only knows $w\in L^\infty_tL^2_x$, $wb\in L^2_tL^1_x$, $\partial_tw\in L^2_tH^{-3}_x$. Testing by $w$ is illegal. Knowing $v\in L^2_tH^1_x$ only improves $vb$ to, for example, $L^{4/3}_tL^{4/3}_x\subset L^{4/3}_tH^{-1}_x$, not $L^2_tH^{-1}_x$; F004 records the relevant $L^1\not\subset H^{-1}$ endpoint. The same issue appears in mollified identities for $w$. Hence no weak-strong uniqueness proof was obtained.

4. Relation to P004/C006. P004's cascade shows no norm-only absorption for the displayed smooth compact mollifier; it does not literally cover sharp $P_N$, and it does not use the equation. For sharp $P_N$, a solution would satisfy $D_N-C_N=O(1)$ for all $N$. Thus a proof cannot simply discard a sparse bad sequence; if $D_N\to\infty$, then $C_N/D_N\to1$ along every $N\to\infty$. F008 is consistent with this: any divergent $D_N$ must be carried by wider and wider high-frequency packets. Finding either an all-scale estimate excluding that or a wide-packet solution remains the live dichotomy.
<!-- hyra:end-body -->
