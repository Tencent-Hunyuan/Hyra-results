# 71. Uniqueness and equal-measure pairs in the even dual Minkowski problem

## Problem

Let $n\ge2$ be an integer, let $q\in\mathbb R$, and let $\mu$ be a nonzero finite even Borel measure on $S^{n-1}$. Evenness means that $\mu(\eta)=\mu(-\eta)$ for every Borel set $\eta\subseteq S^{n-1}$.

An origin-symmetric convex body $K\subset\mathbb R^n$ is a compact convex set with nonempty interior satisfying $K=-K$; in particular, the origin lies in its interior. Its radial function is

$$
\rho_K(u)=\max\{t\ge0:tu\in K\},\qquad u\in S^{n-1}.
$$

For a Borel set $\eta\subseteq S^{n-1}$, let $\alpha_K^*(\eta)$ be its reverse radial Gauss image: the set of radial directions $u$ for which the boundary point $\rho_K(u)u$ has an outer unit normal in $\eta$. Define the $q$-th dual curvature measure by

$$
\widetilde C_q(K,\eta)
=\frac1n\int_{\alpha_K^*(\eta)}\rho_K(u)^q\,du,
$$

where $du$ is the usual spherical surface measure, not normalized to have total mass one.

Assume that

$$
\widetilde C_q(K,\cdot)=\mu
$$

has an origin-symmetric convex body solution.

**1. Universal uniqueness.** For each dimension $n\ge2$, determine all real indices $q$ for which this solution is necessarily unique for every such $\mu$.

**2. Failure of uniqueness.** For indices at which universal uniqueness fails, does there exist an admissible measure $\mu$ with two distinct origin-symmetric convex body solutions $K,L$, so that

$$
\widetilde C_q(K,\cdot)=\widetilde C_q(L,\cdot)=\mu?
$$

**3. Endpoint classification.** At $q=0$ and $q=n$, characterize all pairs of origin-symmetric convex bodies $K,L$ having the same dual curvature measure.

Here admissible means that at least one origin-symmetric convex body solution exists. Uniqueness means literal equality of bodies, not equality modulo dilation or another transformation. No smoothness or absolute-continuity assumption on the measure is imposed.

## Source

This is the supplied combined uniqueness-and-classification formulation of the **even dual Minkowski problem**, rather than a verbatim numbered conjecture from a single paper.

Yong Huang, Erwin Lutwak, Deane Yang, and Gaoyong Zhang, *Geometric measures in the dual Brunn–Minkowski theory and their associated Minkowski problems*, **Acta Mathematica 216(2) (2016), 325–388**, DOI **10.1007/s11511-016-0140-6**. In the accessible **arXiv:2502.05436v1** version, Definition 3.2 and Equation (3.17), PDF p. 21, give the dual curvature measure for every real index; §5, PDF p. 35, formulates the dual Minkowski problem. Lemma 3.8, PDF p. 24, identifies the cases $q=0$ and $q=n$ with the integral curvature measure of the polar body, up to the factor $1/n$, and the cone-volume measure, respectively. These page numbers refer to the arXiv PDF, not the journal pagination.

Yiming Zhao, *The dual Minkowski problem for negative indices*, **Calculus of Variations and Partial Differential Equations 56 (2017), Article 18**, DOI **10.1007/s00526-017-1124-x**; **arXiv:1703.00524v1**, §1, PDF pp. 2–4, explicitly discusses the uniqueness question and its relation to the endpoint problems.

[Dual curvature measure (PDF, p. 21)](https://arxiv.org/pdf/2502.05436v1#page=21) · [Dual Minkowski problem (PDF, p. 35)](https://arxiv.org/pdf/2502.05436v1#page=35) · [Endpoint identities (PDF, p. 24)](https://arxiv.org/pdf/2502.05436v1#page=24) · [Uniqueness discussion (PDF, p. 2)](https://arxiv.org/pdf/1703.00524v1#page=2) · [Original journal article](https://doi.org/10.1007/s11511-016-0140-6)
