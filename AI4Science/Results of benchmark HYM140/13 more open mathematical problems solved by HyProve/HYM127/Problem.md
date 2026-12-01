# 127. One-pass constant-word estimation of the basic CSP linear program

## Problem

Fix an alphabet $[q]$, an arity $k$, and a finite predicate family $\Gamma\subseteq\{f:[q]^k\to\{0,1\}\}$. An instance $I$ has $n\ge2$ variables and $1\le m\le n^c$ constraints, for a fixed constant $c\ge1$. Constraints may repeat and use distinct variables within each constraint.

The **basic LP** has a probability distribution $\mu_v$ on $[q]$ for each variable and a distribution $\mu_C$ on $[q]^k$ for each constraint. Each marginal of $\mu_C$ must equal the corresponding $\mu_v$. Its optimum is

$$
\operatorname{BLP}(I)=\max_\mu\frac1m\sum_{C=(f,v_1,\ldots,v_k)}\mathbb E_{a\sim\mu_C} f(a).
$$

For every $\varepsilon\in(0,1/2)$, is there a single-pass randomized streaming algorithm using $O_{q,k,\Gamma,c,\varepsilon}(\log n)$ **bits**, including counters and stored random seeds, which outputs $Z$ satisfying

$$
\Pr\bigl[|Z-\operatorname{BLP}(I)|\le\varepsilon\bigr]\ge2/3?
$$

The constraints arrive in a uniformly random permutation of the multiset; probability is over that permutation and the algorithm's coins. The algorithm knows $n$ but is not given $m$ in advance. No bounded-degree promise is allowed, and there is no additional restriction on computation time.

## Source

Noah G. Singer, Madhur Tulsiani, and Santhoshini Velusamy, *A dichotomy theorem for approximating CSPs in random-order streams*, public STOC 2027 submission #139 (2026), Theorem 1.1 and Sections 10-11, especially Lemma 10.15 and Section 11.4, PDF pp. 71-75.

[Submission PDF](https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/139.pdf)

Fei, Minzer, and Wang, *A Dichotomy Theorem for Multi-Pass Streaming CSPs*, STOC 2026.

Saxena, Singer, Sudan, and Velusamy, *Streaming Algorithms via Local Algorithms for Maximum Directed Cut*, SODA 2025.
