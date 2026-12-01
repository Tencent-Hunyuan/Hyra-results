# 1. A formula for non-k-gonal-pyramidal numbers

## Problem

For an integer $k\ge9$, define the $k$-gonal-pyramidal numbers by

$$
P_k(m)=\frac{m(m+1)((k-2)m-(k-5))}{6},\qquad m\ge1.
$$

Let $a(n)$ be the $n$-th positive integer, in increasing order, that is not equal to $P_k(m)$ for any positive integer $m$. For each positive integer $n$, put

$$
h=\left\lfloor\left(\frac{6n}{k-2}\right)^{1/3}\right\rfloor.
$$

Prove or disprove that, for every integer $k\ge9$ and every positive integer $n$,

$$
a(n)=
\begin{cases}
n+h+1,&6n\ge h^3(k-2)+3h^2(k-1)+h(2k-1)+6,\\
n+h-1,&6n\le h(h-1)\bigl(h(k-2)+k+1\bigr),\\
n+h,&\text{otherwise}.
\end{cases}
$$

## Source

Chai Wah Wu, *Algorithms for Complementary Sequences*, **Integers 25 (2025), A95**, §2.2.4, Conjecture 1, pp. 11–12, referring to Equation (6) in Theorem 9. Here $h$ abbreviates the repeated floor expression in that equation.

[Journal article (PDF)](https://math.colgate.edu/~integers/z95/z95.pdf) · [arXiv:2409.05844](https://arxiv.org/abs/2409.05844)
