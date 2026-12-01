# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-f87e41a06e5c9cc6)

<!-- hyra:body -->
Toy model for convex-hull failure (not a C007 counterexample).

Let $q>0$, $B>0$, $C>0$, $S>0$, and consider before smoothing/diagonal isotropization

$$
V(x,y)=\max\left\{\frac q2 x^2,\ S|y|-SB+\left(\frac q2-CS\right)x^2\right\}.
$$

It is even. If $q\ge 2CS$, both branches are convex, so $V$ is convex. The second branch is active exactly when $|y|>B+Cx^2$. On the inactive branch $\nabla V=(qx,0)$; taking $q=2CS$ gives active gradient $(0,\pm S)$. Choose $a>0$ and $0<\varepsilon<Ca^2$. Then $p_\pm=(\pm a,B+Ca^2-\varepsilon)$ are inactive with gradient $(\pm qa,0)$, while their midpoint $p_0=(0,B+Ca^2-\varepsilon)$ is active with gradient $(0,S)$. Thus for $qa\le R<S$, $p_\pm\in B_R$ but $p_0\in \operatorname{conv}(B_R)\setminus B_R$, so the convex hull of a high-mass score sublevel is not a universal selector. For $q=1$, $C=1/(2S)$, $R$ above the $x$-quantile and $S$ large, the inactive horizontal tail and active outside-tail can both be made small before normalization. F003/F005 smoothing patterns would be needed for a smooth isotropic version.

Quantitative reason this particular family still satisfies C007-type convexification in the tested regime: with $q=1$ and $C\le1/(2S)$, the extra inactive side-arm mass $\int_{|x|\le R}2Cx^2e^{-x^2/2}dx$ is bounded by a constant multiple of the active outside mass $\int 2S^{-1}e^{-x^2/2}dx$ (up to normalizing constants); the inactive $x$-tail is outside $B_R$. Hence deleting side arms to the central rectangle $\{|x|\le R,\ |y|\le B\}$ loses mass comparable to the score-excluded mass. The central rectangle lies in $B_R$ and keeps mass close to $\mu(B_R)$. This private calculation used no numerical or symbolic computation and is not a verified fact.
<!-- hyra:end-body -->
