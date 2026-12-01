# 130. Optimal pointwise gradient bounds on large symmetric convex sets

## Problem

Let $\mathcal P_n^\infty$ be the class of even isotropic log-concave probability measures $\mu$ on $\mathbb R^n$ with smooth positive density

$$
d\mu(x)=e^{-V_\mu(x)}\,dx,
$$

where $V_\mu:\mathbb R^n\to\mathbb R$ is a smooth convex function. Evenness means $\mu(B)=\mu(-B)$ for every Borel set $B$. Isotropy means that the mean is zero and the covariance matrix is the identity:

$$
\int_{\mathbb R^n}x\,d\mu(x)=0,
\qquad
\int_{\mathbb R^n}xx^{\mathsf T}\,d\mu(x)=I_n.
$$

For each fixed $c\in(0,1)$, determine, as $n\to\infty$, the optimal dimensional order of the universal pointwise bound on $\|\nabla V_\mu(x)\|_2$ that can be achieved on a symmetric convex Borel set $A=-A$ with $\mu(A)\ge c$, for every $\mu\in\mathcal P_n^\infty$. The set $A$ may depend on $\mu$ and $c$, and $\|\cdot\|_2$ denotes the Euclidean norm.

Equivalently, determine the optimal dimensional order, for fixed $c$, of

$$
d_n(c)=
\sup_{\mu\in\mathcal P_n^\infty}
\inf_{\substack{A=-A,\ A\text{ convex Borel}\\\mu(A)\ge c}}
\sup_{x\in A}\|\nabla V_\mu(x)\|_2.
$$

The order is understood up to positive multiplicative constants depending only on $c$. The inner supremum is a pointwise supremum, not an essential supremum: every point of the selected convex set must satisfy the gradient bound.

## Source

supplied by Kaiwen Yang
