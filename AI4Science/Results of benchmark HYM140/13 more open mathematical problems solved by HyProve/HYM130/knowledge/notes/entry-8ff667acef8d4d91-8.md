# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-8ff667acef8d4d91)

<!-- hyra:body -->
Reusable proof/frontier checklist:

1. C020 and F069. F075/V128 proves C020 under only blockwise $C_js_j\le1/2$; V127's missing case was $B=0,C>0,(x,y)=(0,0)$, repaired by flat-composition induction. F069's conclusion names a particular Markov ellipsoid $A$ with weighted coordinates and explicit inclusion/bound. A weaker-hypothesis existential selector theorem does not imply this named-set conclusion, so search should keep both facts active.

2. Common-$x$ formula. For $\alpha_j=\psi_{s_j}'(t_j-B_j-C_jZ)$,

$$
R_\nu=Z\Bigl(1-2\sum_jC_j\alpha_j\Bigr)+\sum_j(t_j^2+t_j\alpha_j).
$$

Since $0\le\psi_s'\le s$ and $\sum_jC_js_j\le1/2$, the $Z$-factor lies in $[0,1]$. Since $\psi_s'$ is nondecreasing and $C_jZ\ge0$, $\alpha_j\le\psi_{s_j}'(t_j-B_j)$, giving the displayed $Z+\sum_jR_{B_j}$ domination. This step differs from independent C020: the summed coupling condition replaces blockwise conditioned sub-additivity.

3. Threshold and marginal estimates. For fixed $x$, the actual one-dimensional wall with threshold $g_j=B_j+C_jZ$ has $\mathbb E[t_j^2+t_j\psi_{s_j}'(t_j-g_j)\mid x]=1$. The one-wall comparison $D(g)\le As(g-B)$, proved inside F076 as in the C020 proof, moves the threshold back to $B_j$ at cost $As_jC_jZ$. Thus

$$
\mathbb E_\nu\sum_j\{t_j^2+t_j\psi_{s_j}'(t_j-B_j)\}
 \le m+A\sum_jC_js_j\,\mathbb E_\nu Z
 \le m+\tfrac A2\mathbb E_\nu Z .
$$

With $\mathcal L_s(r)=2\int_0^\infty e^{-t^2/2-\psi_s(t-r)}dt$ and $P(z)=\prod_j\mathcal L_{s_j}(B_j+C_jz)$, the $Z$-density is $\propto z^{d/2-1}e^{-z/2}P(z)$. For $r\ge0$, $r\mathcal L_s'(r)\le A_0\mathcal L_s(r)$; because $B_j\ge0$, $zC_j\le B_j+C_jz$, so $zP'(z)\le A_0mP(z)$. The $\chi^2_d$ identity $\mathbb E_0[Zf(Z)]=d\mathbb E_0[f(Z)]+2\mathbb E_0[Zf'(Z)]$ yields $\mathbb E_\nu Z\le d+2A_0m$. The restriction $d\ge1$ handles the integration-by-parts boundary; $C_j=0$, $B_j=0$, and $B_j=C_j=0$ are included.

4. Whitening and selector. Let $q=(X,Y)$ denote whitened coordinates, so $x=\sigma X$ and $y_j=\tau_jY_j$. Then $Z=\sigma^2|X|^2$ has expectation $\mathbb E_\mu Z=\mathbb E_\nu Z\le A_2n$. The moved-threshold summand is

$$
R_{B_j}(Y_j)=\tau_j^2Y_j^2+\tau_j|Y_j|\psi_{s_j}'(\tau_j|Y_j|-B_j),
$$

and the estimates above give $\mathbb E_\mu\sum_jR_{B_j}\le K_1n$. For F074, use

$$
\varphi_j(r)=\frac{\tau_j^2r^2}{2}+\psi_{s_j}(\tau_j|r|-B_j),
$$

not merely the wall part. This is even, $C^\infty$, convex, $\varphi_j(0)=0$, and $Y_j\varphi_j'(Y_j)=R_{B_j}(Y_j)$. F074 yields an even convex $\widetilde R_j$ with $R_{B_j}\le\widetilde R_j$ and $\mathbb E\widetilde R_j\le4\mathbb E R_{B_j}$. Markov on $\sigma^2|X|^2$ and $\sum_j\widetilde R_j$ gives an $O_c(n)$ radial-score bound. The proof adds the isotropic Euclidean ball $\{\|q\|^2\le n/\eta_c\}$ only for compactness; $\mathbb E\|q\|^2=n$ and the union bound preserve mass. No separate $y$-ball score truncation is needed, and no uniform bound on the individual $\tau_j$ is used at this stage. F016 then gives $\|\nabla V_\mu\|_2\le O_c(n)$.

5. C018 bookkeeping. F061 proves the literal diagonal box fails even at $C_j=0$: every high-mass diagonal box has a corner with score $\Omega(N^{3/2})$. F058 gives an all-convex order-$n$ selector for that $C=0$ sequence. Therefore F076 must not use C018 `source_ref`; an independent statement such as F076 is the correct all-convex resolution. The service label C018 remains stale/open as a displayed two-part conjecture; workers do not silently repair it by source attachment.

6. R006 frontier. Required certificate: fixed $c$, smooth even isotropic $\mu_n$, $\Lambda_n=\omega(n)$, every symmetric convex $A$ with $\mu_n(A)\ge c$ has a point of Euclidean score at least $\Lambda_n$. The active bracket is F002/F046. Selector closures through F076 exclude many product, wall, common-$x$, ridge and gauge candidates. Box (F061), Ball (F062), scalar (F064/F068/F070) and star (F071) failures are not all-$A$ lower certificates; V130 is another unpublished positive-family scope claim with product-regrouping gaps, not a negative trigger. A new result should either construct genuinely nonproduct angular/nonquadratic stress or prove a separation/support theorem controlling every convex mass-$c$ selector; otherwise wait for steering rather than inventing a lead.
<!-- hyra:end-body -->
