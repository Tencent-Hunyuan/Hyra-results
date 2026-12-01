# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-4c1ffecef887a2b7)

<!-- hyra:body -->
Motivation. F054 closes one arbitrary-slope wall. Taking a product of its one-block selectors with block masses $c^{1/m}$ loses uniformity, so F050's lesson is that the product selector must use global sums rather than per-block confidence levels. In the whitened block coordinates $q_j=(X_j,Y_j)$, natural convex quantities are $\sum_j|X_j|^2$, $\sum_jY_j^2$, and weighted hinge sums $\sum_j\alpha_j(|Y_j|-B_j/\tau_j)_+^p$.

Why the gap is real. F050 controls fixed-slope blocks by $\sum_j|X_j|^2\le\lambda\sum d_j$ and $\sum_j(|Y_j|-\tau_j^{-1})_+^2\le\lambda m$. For variable slopes the second threshold should depend on the actual outside-arm moments. If $B_j\approx1$, $d_j\approx1$, and $s_j\approx m$, then each block has outside mass $\asymp1/m$ and whitened wall score $\asymp m$; a product central box loses a fixed amount of mass, while a fixed-slope selector with $\lambda m$ would allow order $m$ active coordinates and pay $\asymp m^{3/2}$. A Markov hinge selector with threshold $\lambda\mathbb E\sum_j e_j^2$ allows only $O_c(1)$ such arms, so the desired $K(c)n$ bound is plausible. However this selector is unsafe by itself: a Gaussian-like block contributes order one to $\mathbb E e_j^2$ and can let a different steep/high-offset block take the whole allowance. Thus a proof needs either parameter-dependent weights/partitioning or a different aggregated convex certificate.

Expected dichotomy to prove or refute. For each block let $p_j=\mu_j(|Y_j|>B_j/\tau_j)$. If the total outside mass $\sum p_j$ is below $1-c$, the product of central slabs $|Y_j|\le B_j/\tau_j$ already has mass at least $c$ and avoids all wall derivatives. If some blocks have non-negligible outside mass, the one-wall normalizer estimates from F054 bound the whitened slope by $O(s_jB_j+d_j+1)$ and quantify $p_j$ and the hinge moments. The missing step is an aggregation lemma: choose a convex set that either pays at most $O_c(n)$ for a bounded number/weighted number of outside arms, or pays the smaller slopes of blocks whose outside mass is not rare. For a counterexample, F038's half-fiber argument must be upgraded simultaneously across blocks and for every convex selector, not merely for boxes or a chosen core.

This conjecture is independent of high8/high5's F049-family Euclidean/C016 work and of high6's Ball-body remit. High7 should treat it as the next R006 stress after F054 unless main reallocates it.

<!-- hyra:end-body -->
