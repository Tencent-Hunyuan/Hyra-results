# 84. Switching reconstruction of oriented graphs on twelve vertices

## Problem

An **oriented graph** here is a finite directed graph with no loops, parallel arcs, or directed 2-cycles; for distinct vertices $v,w$, at most one of $v\to w$ and $w\to v$ is present.

For a vertex $v$ of an oriented graph $G$, let $G_v$ be obtained by reversing every arc incident with $v$, leaving all other arcs unchanged. The **switching deck** of $G$ is the multiset

$$
\mathcal D_{\mathrm{sw}}(G)=\{[G_v]:v\in V(G)\},
$$

where $[G_v]$ denotes its directed-graph isomorphism type and multiplicities are retained.

Do there exist two nonisomorphic oriented graphs $G,H$, each with exactly twelve vertices, such that

$$
\mathcal D_{\mathrm{sw}}(G)=\mathcal D_{\mathrm{sw}}(H)?
$$

Equivalently, does there exist an oriented graph on twelve vertices that is not reconstructible up to isomorphism from its switching deck? No connectedness or maximum-degree restriction is imposed.

## Source

*Switching reconstruction of digraphs*, **Open Problem Garden**, posted **7 March 2013**, asks whether there are switching-nonreconstructible digraphs on twelve or more vertices. The present problem restricts to **exactly twelve vertices and oriented graphs**, excluding directed 2-cycles.

Original reference: J. A. Bondy and F. Mercier, *Switching reconstruction of digraphs*, **Journal of Graph Theory 67(4) (2011), 332–348**. For the twelve-vertex oriented-graph case, see also Brendan D. McKay and Pascal Schweitzer, *Switching Reconstruction of Digraphs*, **arXiv:1308.0675**, **§9**.

[Open Problem Garden entry](https://www.openproblemgarden.org/op/switching_reconstruction_of_digraphs) · [McKay–Schweitzer, §9](https://arxiv.org/html/1308.0675#S9) · [arXiv:1308.0675](https://arxiv.org/abs/1308.0675)
