# 45. Decreasing weighted Chebyshev norms for Jacobi weights

## Problem

For real parameters $a,b\ge0$ and an integer $n\ge1$, define

$$
W_n(a,b)=2^n\min_{\substack{p\in\mathbb R[t]\text{ monic}\\\deg p=n}}
\max_{-1\le t\le1}(1-t)^a(1+t)^b|p(t)|.
$$

Here monic means that the leading coefficient is one, and a weight factor with exponent zero is interpreted as one, including at the endpoints.

Prove or disprove that, whenever

$$
\left(a-\frac14\right)^2+\left(b-\frac14\right)^2>\frac{1.184}{8},
$$

the sequence satisfies

$$
W_{n+1}(a,b)\le W_n(a,b)\qquad\text{for every integer }n\ge1,
$$

with

$$
\lim_{n\to\infty}W_n(a,b)=2^{1-a-b}.
$$

The numerical constant $1.184$ is part of the original conjecture.

## Source

Jacob S. Christiansen and Olof Rubin, *Chebyshev polynomials related to Jacobi weights*, **arXiv:2409.02623v1**, **Conjecture 5.2(2), PDF p. 18**. The parameters $a,b$ used here are denoted $\rho_\alpha,\rho_\beta$ in the source. Published in **International Mathematics Research Notices (2025), no. 18, rnaf281**.

[Conjecture 5.2(2) (PDF, p. 18)](https://arxiv.org/pdf/2409.02623v1#page=18) · [arXiv:2409.02623v1](https://arxiv.org/abs/2409.02623v1)
