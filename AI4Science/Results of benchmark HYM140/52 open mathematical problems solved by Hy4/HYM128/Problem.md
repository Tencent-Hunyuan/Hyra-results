# 128. Space-optimal constant-pass approximate maximum weighted matching

## Problem

Let $G=(V,E)$ be an arbitrary finite simple undirected graph on $n\ge2$ vertices. Every edge has a nonnegative integer weight represented using at most $c_0\log_2(n+2)$ bits, for a fixed constant $c_0$. Edges and their weights form an arbitrary-order insertion-only stream, which can be scanned repeatedly. A matching consists of pairwise vertex-disjoint edges; let $\mathrm{OPT}$ be the maximum total matching weight.

Design a uniform algorithm which, for every such graph and every rational $0<\varepsilon<1/2$, returns a matching $M$ satisfying

$$
w(M)\ge(1-\varepsilon)\mathrm{OPT}
$$

with probability at least $2/3$, while using at most $C\varepsilon^{-a}$ passes and

$$
C n\varepsilon^{-b}\log_2(n+2)\quad\text{bits of working memory}
$$

for absolute constants $a,b,C>0$ (allowed to depend on the fixed input convention $c_0$). Require total computation polynomial in the input size and $1/\varepsilon$.

All state counts toward memory, including retained edges, identifiers, random seeds, auxiliary certificates, and any stored output matching. There is no uncharged external storage. The pass bound must be independent of $n$: factors $\log n$ and $\log W$, where $W$ is the maximum edge weight, cannot be hidden in it.

## Source

Jiale Chen, *Faster Semi-Streaming and Dynamic Approximate Maximum Weight Matchings in General Graphs: A Unified Framework*, public STOC 2027 submission #244 (2026), Theorem 1.1(2), PDF p. 3; Lemma 4.4, PDF pp. 20-21; Section 4.2, Lemma 4.5 and proof of Theorem 1.1, PDF p. 21; arXiv:2611.02105v1.

[arXiv:2611.02105v1](https://arxiv.org/abs/2611.02105v1)

Aaron Bernstein, Jiale Chen, Aditi Dudeja, Zachary Langley, Aaron Sidford, and Ta-Wei Tu, *Matching Composition and Efficient Weight Reduction in Dynamic Matching*, SODA 2025, Section 6.2, Theorem 6.11, arXiv:2410.18936v2.

[arXiv:2410.18936v2](https://arxiv.org/abs/2410.18936v2)

Sepehr Assadi, *A Simple $(1-\varepsilon)$-Approximation Semi-Streaming Algorithm for Maximum (Weighted) Matching*, SOSA 2024; TheoretiCS 4 (2025), Article 16, Table 1, PDF p. 3; Result 1.2, PDF p. 5; Section 6, PDF p. 22.

[Publisher PDF](https://theoretics.episciences.org/16269/pdf)
