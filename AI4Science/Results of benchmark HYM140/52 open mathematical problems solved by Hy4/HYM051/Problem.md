# 51. Coefficient positivity for Karp polynomials with arbitrary positive shifts

## Problem

Let $n\ge3$ be an integer, let $\alpha,\beta>0$, and let $f_0,\ldots,f_n>0$ satisfy the strict log-concavity inequalities

$$
f_k^2>f_{k-1}f_{k+1},\qquad 1\le k\le n-1.
$$

Using the rising factorial

$$
(z)_0=1,\qquad (z)_k=z(z+1)\cdots(z+k-1)\quad(k\ge1),
$$

define

$$
Q_n^{\alpha,\beta}(z)
=\sum_{k=0}^{n}\binom{n}{k}f_kf_{n-k}
\left[(z+\alpha)_k(z+\beta)_{n-k}
-(z+\alpha+\beta)_k(z)_{n-k}\right].
$$

Is the coefficient of $z^j$ in $Q_n^{\alpha,\beta}(z)$ strictly positive for every $j=0,1,\ldots,n-2$? The shifts $\alpha,\beta$ may be arbitrary positive real numbers.

## Source

Dmitry Karp, *Positivity of Toeplitz determinants formed by rising factorial series and properties of related polynomials*, **arXiv:1203.1482v1**, **Conjecture 1 and Equation (3), PDF p. 2**. Published in **Journal of Mathematical Sciences 193 (2013), 106–114**.

[Conjecture 1 (PDF, p. 2)](https://arxiv.org/pdf/1203.1482v1#page=2) · [arXiv:1203.1482v1](https://arxiv.org/abs/1203.1482v1) · [Journal article](https://doi.org/10.1007/s10958-013-1438-y)
