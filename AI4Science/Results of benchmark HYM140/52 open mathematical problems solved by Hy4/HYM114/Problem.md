# 114. Fixed-Parameter Query Complexity for Space-Efficient Junta Testing

## Problem

For $n\ge 2$ and $1\le k\le n$, a Boolean function $f:\{0,1\}^n\to\{0,1\}$ is a $k$-junta if it depends on at most $k$ coordinates. Its distance from this property is

$$
\operatorname{dist}(f,\mathcal J_k)=\min_{g\in\mathcal J_k}\Pr_{x\sim U_n}[f(x)\ne g(x)],
$$

where $U_n$ is uniform on $\{0,1\}^n$.

Use the following finite-state query model. From its current state a randomized tester chooses a distribution on a query $x\in\{0,1\}^n$, receives $f(x)$, and updates its state using the current state, $x$, and $f(x)$. All information retained between queries, including any query counter and retained random bits, counts toward its memory. The transient query string is not charged to persistent memory; there is no bound on computation within a transition. The tester must enter an accepting or rejecting absorbing state within its query bound.

Do there exist absolute constants $A,B,C>0$ and such testers, for every $n,k$, with at most $A k\log_2 n$ bits of persistent memory and at most

$$
2^{Bk}n^C
$$

queries, accepting every $k$-junta with probability at least $2/3$ and rejecting every $f$ with $\operatorname{dist}(f,\mathcal J_k)\ge 1/100$ with probability at least $2/3$? The exponent $C$ must be independent of $k$.

## Source

Clément Canonne, Xi Chen, William Pires, Toniann Pitassi, and Rocco A. Servedio, *The Space Complexity of Property Testing*, public STOC 2027 submission #895 (2026), Sections 1.2-1.4, PDF pp. 4-6; Theorem 32 and its proof, PDF p. 30; ECCC TR26-312.

[Submission PDF](https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/895.pdf) | [ECCC TR26-312](https://eccc.weizmann.ac.il/report/2026/312/)

Eric Blais, *Testing Juntas Nearly Optimally*, STOC 2009.

[Author PDF](https://www.cs.cmu.edu/~eblais/papers/TestingJuntas.pdf)
