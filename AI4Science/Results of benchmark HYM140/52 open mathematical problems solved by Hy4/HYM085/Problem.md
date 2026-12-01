# 85. Exact multiplicity for the fractional interior Bernoulli problem on an interval

## Problem

Let $\alpha\in(0,2)$, $x_0\in\mathbb R$, $r>0$, and $D=(x_0-r,x_0+r)$. For a parameter $\lambda>0$, seek a pair $(u,K)$, where $u:\mathbb R\to[0,1]$ is continuous and $K$ is a nonempty open interval whose closure is contained in $D$, satisfying

$$
\begin{cases}
(-\Delta)^{\alpha/2}u=0&\text{in }D\setminus\overline K,\\
u=1&\text{on }\overline K,\\
u=0&\text{in }\mathbb R\setminus D,\\
D_n^{\alpha/2}u(x)=-\lambda&\text{for }x\in\partial K.
\end{cases}
$$

Here $(-\Delta)^{\alpha/2}$ is the one-dimensional fractional Laplacian, and the generalized normal derivative is

$$
D_n^{\alpha/2}u(x)
=\lim_{t\downarrow0}\frac{u(x+tn(x))-u(x)}{t^{\alpha/2}},
$$

where $n(x)$ is the outward unit normal to $K$ at either endpoint.

Prove or disprove that there exists a constant $\lambda_{\alpha,D}>0$ such that this problem has:

1. Exactly two solutions $(u,K)$ for every $\lambda>\lambda_{\alpha,D}$.
2. Exactly one solution for $\lambda=\lambda_{\alpha,D}$.
3. No solution for $0<\lambda<\lambda_{\alpha,D}$.

## Source

Tadeusz Kulczycki and Jacek Wszoła, *On the interior Bernoulli free boundary problem for the fractional Laplacian on an interval*, **arXiv:2307.00896v1**, **Conjecture 5.1, PDF p. 16**, referring to Problem 1, p. 1. Published in **Collectanea Mathematica 76 (2025), 11–34**.

[Conjecture 5.1 (PDF, p. 16)](https://arxiv.org/pdf/2307.00896v1#page=16) · [Problem 1 (PDF, p. 1)](https://arxiv.org/pdf/2307.00896v1#page=1) · [Journal article](https://doi.org/10.1007/s13348-023-00417-5)
