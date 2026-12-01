# 53. Zero distribution for a Chebyshev problem with a vanishing boundary weight

## Problem

Let $\mathbb T=\{z\in\mathbb C:|z|=1\}$. For a fixed real number $s>0$ and each integer $n\ge1$, let $T_n^{(s)}$ be the monic polynomial of degree $n$ minimizing

$$
\max_{z\in\mathbb T}|z-1|^s|p(z)|
$$

over all monic complex polynomials $p$ of degree $n$. Define its normalized zero-counting measure by

$$
\nu_{n,s}=\frac1n\sum_{T_n^{(s)}(\zeta)=0}\delta_\zeta,
$$

where $\delta_\zeta$ is the unit point mass at $\zeta$, and zeros are counted with multiplicity.

Is it true that, for every fixed $s>0$,

$$
\nu_{n,s}\overset{*}{\rightharpoonup}m_{\mathbb T}
\qquad(n\to\infty),
$$

where $m_{\mathbb T}$ is uniform angular probability measure on $\mathbb T$, given by $dm_{\mathbb T}(e^{i\theta})=d\theta/(2\pi)$?

## Source

Alex Bergman and Olof Rubin, *Chebyshev polynomials corresponding to a vanishing weight*, **arXiv:2309.02047v2**, **Conjecture 1, PDF p. 25**. Published in **Journal of Approximation Theory 301 (2024), 106048**.

[Conjecture 1 (PDF, p. 25)](https://arxiv.org/pdf/2309.02047v2#page=25) · [arXiv:2309.02047v2](https://arxiv.org/abs/2309.02047v2) · [Journal article](https://doi.org/10.1016/j.jat.2024.106048)
