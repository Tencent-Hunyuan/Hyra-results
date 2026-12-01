# 120. Improving the privacy exponent for interactive local triangle counting

## Problem

Let $G$ be a simple undirected graph on the public vertex set $[n]$, and let $t(G)$ be its number of unordered triangles. Vertex $v$ is a party holding only its adjacency vector. An untrusted server may interact with the parties through local randomizers, with fresh private randomness; there is no shared secret or trusted curator.

The complete public transcript $\Pi$ must satisfy pure local **edge** differential privacy: for any two graphs differing by one edge and any measurable transcript event $B$,

$$
\Pr[\Pi(G)\in B]\le e^\varepsilon\Pr[\Pi(G')\in B].
$$

Each message is produced by a local randomizer applied to its party's adjacency vector and the preceding public transcript. Conditional on every such history, a randomizer assigned budget $\varepsilon_{v,t}$ must be $\varepsilon_{v,t}$-differentially private under a change to one adjacency bit. Require $\sum_t\varepsilon_{v,t}\le\varepsilon/2$ for every party $v$ on every transcript. Budgets may depend on public history. Thus the two endpoints of any changed edge together spend at most $\varepsilon$. All parties use independent private coins; there is no private inter-party communication.

Do there exist absolute constants $\eta\in(0,1]$, $a\ge0$, and $C>0$, and a polynomial-time interactive protocol such that, for every $n\ge3$, every graph $G$ and every $0<\varepsilon\le1$, it outputs $\widehat t$ with

$$
\Pr\left[|\widehat t-t(G)|\le C\min\left\{n^3,\frac{n^{3/2}\log^a(2n/\varepsilon)}{\varepsilon^{3-\eta}}\right\}\right]\ge\frac23?
$$

Privacy is required on all graphs; no degree or sparsity promise is imposed. The number of interaction rounds may be polynomial. The target is a fixed-power improvement in $1/\varepsilon$ while preserving the optimal $n^{3/2}$ scaling, rather than improving a fixed small example.

## Source

Xian Chen and Pan Peng, *The Power of Interaction in Locally Edge-Private Subgraph Counting*, public STOC 2027 submission #1584 (2026), Theorem 1.1, PDF p. 4; Theorem 1.3 and discussion, PDF pp. 5-6; Definitions 2.13-2.14, PDF p. 19; Theorem 5.3; arXiv:2611.05038.

[Submission PDF](https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1584.pdf) | [arXiv:2611.05038](https://arxiv.org/abs/2611.05038)
