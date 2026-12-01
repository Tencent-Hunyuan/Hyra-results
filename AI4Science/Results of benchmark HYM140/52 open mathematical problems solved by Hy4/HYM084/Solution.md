# HYM084 · Switching reconstruction of oriented graphs on twelve vertices

*HY4*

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

## Solution

**Answer: yes.** The two oriented graphs constructed below are nonisomorphic, have 12 vertices, have no directed 2-cycle, and have equal switching decks.

### Literature note

McKay and Schweitzer, *Switching Reconstruction of Digraphs*, J. Graph Theory **76** (2014), 279–296 (arXiv:1308.0675), use the same convention as the problem: an oriented graph is a digraph with no loops, parallel arcs, or 2-cycles. They report that the largest previously known nonreconstructible oriented graphs had 8 vertices and that exhaustive enumeration at 12 vertices was too expensive; their partial 12-vertex search covered all tournaments, all orientations of graphs with maximum degree at most 3, and all orientations of regular quartic graphs. No external theorem is needed for the verification below; the cited paper is used only to place the construction in context.

### Construction

Let $T$ be the tournament on vertex set $\{1,\dots,11\}$ whose arcs are

$$
\begin{aligned}
A(T)=\{&
(1,2),(1,3),(4,1),(1,5),(1,6),(7,1),(1,8),(1,9),(1,10),(1,11),\\
&(2,3),(4,2),(5,2),(6,2),(7,2),(8,2),(9,2),(2,10),(2,11),\\
&(4,3),(5,3),(3,6),(3,7),(8,3),(3,9),(10,3),(3,11),\\
&(4,5),(6,4),(4,7),(8,4),(9,4),(10,4),(4,11),\\
&(6,5),(5,7),(5,8),(5,9),(10,5),(11,5),\\
&(7,6),(8,6),(6,9),(10,6),(6,11),\\
&(7,8),(9,7),(10,7),(7,11),\\
&(9,8),(10,8),(11,8),\\
&(9,10),(9,11),(10,11)\}.
\end{aligned}
$$

Thus $T$ has exactly one of $(a,b)$ and $(b,a)$ for every unordered pair in $\{1,\dots,11\}$. Let

$$
G:=T\dot\cup K_1,
\qquad
H:=T_1\dot\cup K_1,
$$

where the extra isolated vertex is labelled $12$, and $T_1$ denotes switching $T$ at vertex $1$.

Both $G$ and $H$ are oriented graphs on 12 vertices: $T$ is a tournament and switching preserves the underlying graph, so the only edges are in the $K_{11}$ on vertices $1,\dots,11$, with vertex $12$ isolated.

### Equality of the decks

Write $F_i$ for switching $F$ at $i$, and $F_{\{i,j\}}$ for switching at both $i$ and $j$. Since $H=T_1\dot\cup K_1$, on vertices $1,\dots,11$ we have

$$
G_i=T_i,\quad
G_{12}=T,\quad
H_1=T_{\{1,1\}}=T,\quad
H_{12}=T_1,\quad
H_j=T_{\{1,j\}}\ (j\ne 1).
$$

The following table gives explicit relabellings proving

$$
T_i\cong T_{\{1,j\}}\qquad (i=2,\dots,11),
$$

with $j$ as shown. The permutations are in one-line notation on $1,\dots,11$; each is extended to $\{1,\dots,12\}$ by fixing $12$. Thus the tuple $(a_1,\dots,a_{11})$ means $k\mapsto a_k$.

$$
\begin{array}{c|c|l}
i & j & \pi_{i,j}\\ \hline
2&3&(6,10,3,7,11,4,8,1,5,9,2)\\
3&10&(6,10,3,7,11,4,8,1,5,9,2)\\
4&2&(10,8,6,4,2,11,9,7,5,3,1)\\
5&4&(10,8,6,4,2,11,9,7,5,3,1)\\
6&11&(5,3,1,10,8,6,4,2,11,9,7)\\
7&9&(10,11,1,2,3,4,5,6,7,8,9)\\
8&7&(6,11,5,10,4,9,3,8,2,7,1)\\
9&6&(5,3,1,10,8,6,4,2,11,9,7)\\
10&8&(6,11,5,10,4,9,3,8,2,7,1)\\
11&5&(10,11,1,2,3,4,5,6,7,8,9)
\end{array}
$$

For every row, direct application of $\pi_{i,j}$ to the arcs of $T_i$ gives exactly the arcs of $T_{\{1,j\}}$. The ten target indices $3,10,2,4,11,9,7,6,8,5$ are precisely $2,\dots,11$ in some order.

Now compare the twelve cards of $G$ and $H$. We have

$$
G_1=T_1\dot\cup K_1=H_{12},\qquad
G_{12}=T\dot\cup K_1=H_1.
$$

For $i=2,\dots,11$, the table gives

$$
G_i=T_i\dot\cup K_1\cong T_{\{1,j\}}\dot\cup K_1=H_j.
$$

These twelve isomorphisms use every card of $H$ exactly once, so

$$
\mathcal D_{\mathrm{sw}}(G)=\mathcal D_{\mathrm{sw}}(H)
$$

as multisets of isomorphism types.

### Nonisomorphism

We distinguish $G$ and $H$ by a local tournament invariant. The outdegree sequences in vertex order are

$$
(d_G^+(1),\dots,d_G^+(12))=(8,3,4,6,5,5,5,4,6,7,2,0),
$$

$$
(d_H^+(1),\dots,d_H^+(12))=(2,4,5,5,6,6,4,5,7,8,3,0).
$$

Thus $G$ has a unique vertex of outdegree $7$, namely $10$, and $H$ has a unique vertex of outdegree $7$, namely $9$.

For a vertex $v$ of a tournament $F$, let

$$
c_F(v):=\#\{\text{directed }3\text{-cycles in }F[N_F^+(v)]\}.
$$

This number is preserved by isomorphism. Also, if a tournament on seven vertices has internal outdegrees $r_1,\dots,r_7$, then its number of directed $3$-cycles is

$$
\binom{7}{3}-\sum_{a=1}^7\binom{r_a}{2},
$$

because $\sum_a\binom{r_a}{2}$ counts the transitive triples by their unique source.

In $G$,

$$
N_G^+(10)=\{3,4,5,6,7,8,11\}.
$$

The induced outdegrees on this set, in the displayed order, are

$$
(3,4,3,3,3,3,2),
$$

so

$$
c_G(10)=35-(3+6+3+3+3+3+1)=13.
$$

In $H$,

$$
N_H^+(9)=\{1,2,4,7,8,10,11\}.
$$

The induced outdegrees on this set, in the displayed order, are

$$
(2,3,3,3,3,5,2),
$$

so

$$
c_H(9)=35-(1+3+3+3+3+10+1)=11.
$$

Any isomorphism $G\to H$ would have to map the unique outdegree-$7$ vertex of $G$ to the unique outdegree-$7$ vertex of $H$, hence would force $c_G(10)=c_H(9)$. Since $13\ne 11$, no such isomorphism exists.

Therefore $G$ and $H$ are nonisomorphic 12-vertex oriented graphs with the same switching deck. The answer is affirmative. $\square$

## Source

*Switching reconstruction of digraphs*, **Open Problem Garden**, posted **7 March 2013**, asks whether there are switching-nonreconstructible digraphs on twelve or more vertices. The present problem restricts to **exactly twelve vertices and oriented graphs**, excluding directed 2-cycles.

Original reference: J. A. Bondy and F. Mercier, *Switching reconstruction of digraphs*, **Journal of Graph Theory 67(4) (2011), 332–348**. For the twelve-vertex oriented-graph case, see also Brendan D. McKay and Pascal Schweitzer, *Switching Reconstruction of Digraphs*, **arXiv:1308.0675**, **§9**.

[Open Problem Garden entry](https://www.openproblemgarden.org/op/switching_reconstruction_of_digraphs) · [McKay–Schweitzer, §9](https://arxiv.org/html/1308.0675#S9) · [arXiv:1308.0675](https://arxiv.org/abs/1308.0675)
