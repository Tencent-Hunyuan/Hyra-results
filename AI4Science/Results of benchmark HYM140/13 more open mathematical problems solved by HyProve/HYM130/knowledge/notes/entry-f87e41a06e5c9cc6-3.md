# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-f87e41a06e5c9cc6)

<!-- hyra:body -->
Detailed working notes for the C007 defect-mass attempt.

1. Standing target. For $\mu\in\mathcal P_n^\infty$, $V$ even smooth convex, covariance $I_n$, put $B_R=\{\|\nabla V\|\le R\}$. C007 asks constants $\delta(c),K(c)$ such that $\mu(B_R)\ge1-\delta(c)$ implies a symmetric convex $A\subset B_{K(c)R}$ with $\mu(A)\ge c$. The sufficient quantitative form pursued here is

$$
\inf_{A=-A,\ A\ {\rm convex},\ A\subset B_{KR}}\mu(B_R\setminus A)\le C_K\mu(B_R^c).
$$

If this holds, choose $\delta(c)<(1-c)/(C_K+1)$ to obtain $\mu(A)\ge\mu(B_R)-C_K\mu(B_R^c)\ge1-\delta-C_K\delta\ge c$.

2. Maximal selector and the witness equation. Fix $\mu,R,K$ and let $\mathcal C$ be the family of symmetric convex subsets of $C:=B_{KR}$. Since $C$ is closed and increasing unions of convex sets are convex, Zorn gives an inclusion-maximal $A\in\mathcal C$ (mass is not continuous from above, so maximal-by-inclusion is the canonical choice; choosing maximum mass directly is not needed for the obstruction). If $x\in B_R\setminus A$, then adding $\{\pm x\}$ violates containment. Because $A$ is symmetric and convex and contains $0$, the convex hull of $A\cup\{\pm x\}$ consists of points $t x+(1-|t|)a$ with $|t|\le1$, $a\in A$. Hence there are $a\in A$ and $t\in(0,1)$ such that $z=t x+(1-t)a\in C^c$. This is the finite support-reduction of non-addability.

3. Charging attempt and exact failure. Let $g=\nabla V(z)$, $\gamma=\|g\|>KR$, $u=g/\gamma$. Along $z+\tau u$ for $\tau\ge0$, $\frac{d}{d\tau}\langle\nabla V(z+\tau u),u\rangle\ge0$, so $\|\nabla V(z+\tau u)\|\ge\gamma>KR$; this ray lies in $B_R^c$ as well as $C^c$. In F023 the endpoints $x$ and $-x$ chosen for the hull violation differ from $z$ by $v$ with $g\cdot v=0$, and the construction makes the endpoint/side-arm density comparable to $e^{-V(z)}$; the forward ray mass $\int_0^\infty e^{-V(z+\tau u)}d\tau\asymp e^{-V(z)}/s$ is comparable to the side-arm mass $O(e^{-V(z)}/s)$. For general $x,a$, monotonicity along $v=x-a$ gives

$$
\langle\nabla V(a),v\rangle\le g\cdot v\le \langle\nabla V(x),v\rangle,
$$

and since $\|\nabla V(a)\|\le KR$, $\|\nabla V(x)\|\le R$, this yields $-KR|v|\le g\cdot v\le R|v|$. Convexity gives $V(x)-V(z)\ge(1-t)g\cdot v$, which is a lower bound on $V(x)$, not an upper bound when charging $e^{-V(x)}$. The upper bound $V(x)-V(z)\le(1-t)R|v|$ permits a factor $e^{R|v|}$. Isotropy gives no uniform bound on the chord length $|v|$ among selected pairs. Thus the local one-dimensional charge works only in the perpendicular case; the general two-dimensional displacement needs a new inequality.

4. Section idea. If $x$ and $a$ are in different $u^\perp$-fibers, define $T(w)=\int_0^\infty e^{-V(w+\tau u)}d\tau$. Prékopa-Leindler would make $T$ log-concave in $w$, but $T(w)$ ignores the starting $u$-coordinate of the bad point $z$. The side density at $x$ must be compared to a tail beginning at $z$, and convexity gives no fiberwise translation inequality for this one-sided tail at the same scale. Moreover V026 rejected an earlier candidate for invoking marginal log-concavity without a self-contained proof or verified external source, so any future proof using $T$ must either prove the needed marginal result or cite an active fact/external identifier with all hypotheses. This is a concrete repair requirement, not a refutation.

5. F023 amplification calibration. The published construction uses $W_s(x,y,z)=\frac{x^2+y^2+\|z\|^2}{2}+\psi_s(|y|-B-C_sx^2)$ with $C_s=1/(2s)$. Convexity is sharp: the $x$-Hessian contribution is $1-2C_s\psi'_s\ge0$. Generalizing the transverse scalar to a block and/or replacing $x^2/2$ by $\alpha x^2/2$ gives $C\le\alpha/(2s)$. Writing $t=\sqrt{\alpha}x$ shows the barrier displacement is $Cx^2\le t^2/(2s)$. To make $\mu(B_R^c)$ arbitrarily small and still have the chord midpoint outside $B_{KR}$, one needs the active slope, after isotropic rescaling, to dominate $KR$. Then $s$ is large relative to the selected low-score scale. Bulk standardized points $t=O(1)$ create only $O(1/s)$ transverse displacement; their side-arm mass and the active-tail mass are both comparable to the boundary density divided by $s$, reproducing P021. Points with $t^2\asymp s$ create order-one displacement but lie in a standardized tail; when included in $B_R$, their final $x$-score is $\sqrt{E_p[t^2]}\,|t|$, so the threshold $R$ must rise with the same active contribution unless their mass is negligible. Multiplying independent copies preserves the ratio of defect mass to excluded mass at the product threshold $R\asymp\sqrt m R_{\rm local}$, and F020/F025 gives a product selector in any case. This explains why the first local counterexample does not amplify by naive products or by making the transverse $y$-block high-dimensional while keeping the steep barrier. A counterexample would need many defects with overlap accounting and a way to make central/downhill mass genuinely small without taking $R$ comparable to the active slope.

6. Compact/finite reduction. Fix closed $C=B_{KR}$. For any admissible Borel $A$, tightness gives $\rho<\infty$ with $\mu(A\cap \rho B_2)\ge\mu(A)-\eta$. The compact convex body $A_\rho=A\cap\rho B_2\subset C$ can be approximated in Hausdorff distance from inside by $\operatorname{conv}(F)$ with $F$ a finite $\varepsilon$-net of $A_\rho$; because $F\subset A_\rho$ and $A_\rho$ is convex, $\operatorname{conv}(F)\subset C$. For this fixed $A_\rho$, $\mu(A_\rho\setminus\operatorname{conv}(F))\to0$ as $\varepsilon\downarrow0$ by regularity and Hausdorff convergence of compact convex bodies under an absolutely continuous finite measure (equivalently, after fixing $\rho$, one may use finite inner polytopal approximations). Therefore

$$
\sup_{\substack{A=-A,\ A\ {\rm convex\ Borel}\\ A\subset C}}\mu(A)
=
\sup_{\substack{F\subset C\ {\rm finite}}}\mu(\operatorname{conv}(\{\pm f:f\in F\})).
$$

A similar truncation plus inner approximation shows the same supremum if $F$ is restricted to $C\cap\rho B_2$ and then $\rho\to\infty$. Operationally: a counterexample with a positive margin $M_{K,R}<c$ can be certified by showing there is $\eta>0$ such that every finite $F\subset C\cap\rho B_2$ (for all large $\rho$, or with a uniform Markov truncation) has generated mass at most $c-\eta$. A mere strict inequality for every fixed finite $F$ without a gap would not by itself exclude non-attainment of the supremum at level $c$. This distinction should be preserved.

7. Next moves. (a) Prove or refute the charging inequality: under $\|g_z\|>KR$, $\|\nabla V_x\|\le R$, $\|\nabla V_a\|\le KR$, bound the measure of the set of possible $x$'s by a constant times $\mu\{\tau>0:z+\tau u_z\}$ and $\mu(B_R^c)$, with constants depending only on $K$, not on $|x-a|$ or $n$. The current inequalities show this cannot be a purely one-dimensional convexity argument. (b) For a counterexample, use the finite-polytope reduction with a positive mass gap and design a potential so every finite generating family in $B_{KR}$ has mass $<c-\eta$; the construction must also quantify over vertices not chosen from a finite list of arms. (c) Do not duplicate high4/high2 C008, high5 C009, high C005, or high8 lower.
<!-- hyra:end-body -->
