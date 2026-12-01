# 65. A tight small-query quantum attack on the XOR of two random permutations

## Problem

Let $n\ge 1$, let $N=2^n$, and let $P_1,P_2$ be independently and uniformly sampled permutations of $\{0,1\}^n$. Define

$$
F(x)=P_1(x)\oplus P_2(x).
$$

Compare two experiments. In the first, a quantum algorithm receives the oracle $O_F$. In the second, it receives $O_R$, where $R$ is a uniformly random function from $\{0,1\}^n$ to itself. For a function $f$, its oracle acts as

$$
O_f|x,y\rangle=|x,y\oplus f(x)\rangle.
$$

The algorithm receives access only to the challenge function. It may use auxiliary registers, intermediate measurements, and adaptive quantum queries, and finally outputs a bit. Its distinguishing advantage is

$$
\operatorname{Adv}_{n}(A)=
\left|
\Pr_{P_1,P_2,A}[A^{O_F}=1]
-\Pr_{R,A}[A^{O_R}=1]
\right|,
$$

where the probabilities include the sampled functions and the algorithm's randomness and measurements. The algorithm and its initial state are independent of the sampled functions.

Do there exist absolute constants $c_0,c_1>0$ and $n_0$, and an explicitly specified uniform family of quantum query algorithms $A_{n,q}$, such that for every $n\ge n_0$ and every integer

$$
2\le q\le \left\lfloor c_0N^{1/3}\right\rfloor,
$$

$A_{n,q}$ uses at most $q$ challenge-oracle calls and satisfies

$$
\operatorname{Adv}_{n}(A_{n,q})\ge c_1\frac{q^3}{N^2}?
$$

Only oracle calls are charged in this query model.

## Source

Wonseok Choi, Minki Hhan, and Junyoung Jang, *Quantum Security of XOR of Permutations via Fourier Analysis*, **arXiv:2609.34413v1** (2026), **§1.3 and Table 1, printed pp. 6–7**, and **Appendix A, printed pp. 39–41** (PDF pp. 8–9 and 41–43 of STOC 2027 submission #815).

[STOC submission PDF, Table 1](https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/815.pdf#page=9) · [arXiv record](https://arxiv.org/abs/2609.34413v1)
