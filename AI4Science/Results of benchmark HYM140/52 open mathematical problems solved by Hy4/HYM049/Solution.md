# HYM049 · Realizing every compact set containing zero as a compact center of distances

*HY4*

## Problem

For a nonempty compact set $K\subset\mathbb R$, define its center of distances by

$$
\mathcal D(K)=\{a\ge0:\text{for every }t\in K\text{ there exists }u\in K
\text{ with }|t-u|=a\}.
$$

Given any compact set $C\subset[0,\infty)$ with $0\in C$, does there exist a nonempty compact set $K\subset\mathbb R$ such that

$$
\mathcal D(K)=C?
$$

The realizing set $K$, not only the prescribed center of distances $C$, must be compact.

## Solution

**Answer: No.** Not every compact $C\subset[0,\infty)$ with $0\in C$ is the center of distances of a compact subset of $\mathbb R$.

### Literature context

The notion was introduced by Bielas, Plewik and Walczyńska, *On the center of distances*, European J. Math. **4** (2018), 687–698 (arXiv:1605.03608). For non-compact realizing sets, the inverse problem is much easier: Bartoszewicz, Filipczak, Horbaczewska, Lindner and Prus-Wiśniowski, *On the operator of center of distances between the spaces of closed subsets of the real line*, Topol. Methods Nonlinear Anal. **63** (2024), 413–427 (DOI:10.12775/TMNA.2023.023), proved that every compact $C\ni0$ is $\mathcal D(A)$ for a closed, possibly unbounded $A$; Kula, *Center of distances and Bernstein sets* (arXiv:2502.06404), later proved that every $A\subset[0,\infty)$ with $0\in A$ is $\mathcal D(X)$ for a Bernstein set $X$. The compact-realizer version is recorded as Problem 34 in Głąb and Prus-Wiśniowski, *Achievement sets — current results and open problems* (arXiv:2512.17285). The following elementary compactness obstruction gives a negative answer. The proof is self-contained; no non-elementary external theorem is used.

### A rigidity lemma

#### Lemma 1
Let $K\subset\mathbb R$ be nonempty compact and suppose that, for some $r>0$,

$$
[0,r]\subseteq \mathcal D(K).
$$

Then $K$ is a finite union of pairwise disjoint closed intervals, each of length at least $2r$.

#### Proof

We first prove a one-sided assertion.

**Claim 1.** If $x\in K$ has no points of $K$ immediately to its left, i.e. either $x=\min K$ or $(x-\varepsilon,x)\cap K=\varnothing$ for some $\varepsilon>0$, then

$$
[x,x+2r]\subseteq K.
$$

Indeed, let

$$
L=\sup\{\ell\ge0:[x,x+\ell]\subseteq K\}.
$$

Since $K$ is compact and closed, $[x,x+L]\subseteq K$. Suppose $L<2r$. We shall choose a small $\eta>0$ with $x+L+\eta\notin K$. Such $\eta$'s occur arbitrarily close to $0$: otherwise, if $x+L+\eta\in K$ for every $0<\eta<\delta$, then together with $[x,x+L]\subseteq K$ this would give $[x,x+L+\delta/2]\subseteq K$, contradicting the definition of $L$.

Choose such an $\eta$ also satisfying $\eta<r-L/2$, and, in the case $x>\min K$, also $\eta<\varepsilon$. Put

$$
t=x+\frac L2,\qquad a=\frac L2+\eta .
$$

Then $0<a<r$, $t\in K$, and

$$
t-a=x-\eta\notin K,\qquad t+a=x+L+\eta\notin K.
$$

Thus no point of $K$ is at distance $a$ from $t$, contradicting $a\in\mathcal D(K)$. Hence $L\ge2r$, proving Claim 1. The reflected version says: if $x\in K$ has no points of $K$ immediately to its right, then $[x-2r,x]\subseteq K$.

**Claim 2.** If $x\in K$, points of $K$ accumulate at $x$ from the right, but no interval $(x,x+\delta)$ is contained in $K$, then $[x,x+2r]\subseteq K$.

Take $k\in K\cap(x,x+\varepsilon)$, where $\varepsilon>0$ is small. Since $(x,k)\not\subseteq K$, choose $y\in(x,k)\setminus K$. Let $(\alpha,\beta)$ be the connected component of $\mathbb R\setminus K$ containing $y$. Because $x,k\in K$,

$$
x\le \alpha<y<\beta\le k<x+\varepsilon .
$$

The point $\beta\in K$ has no points of $K$ immediately to its left, so Claim 1 gives

$$
[\beta,\beta+2r]\subseteq K.
$$

Letting $\varepsilon\downarrow0$, we get points $\beta\to x$ from the right with $[\beta,\beta+2r]\subseteq K$. Therefore every $z\in(x,x+2r)$ belongs to some $[\beta,\beta+2r]$: choose $\beta<z$, and then $\beta+2r>z$. The endpoint $x+2r$ is in $K$ by closedness, as a limit of points $\beta+2r$. Hence $[x,x+2r]\subseteq K$. The reflected version is analogous.

Now consider the connected components of $K$. A point component cannot occur. Indeed, if $K$ accumulates at that point from one side, Claim 2 or its reflection produces a nondegenerate interval in $K$ through the point. Hence a point component would be isolated from both sides (with the obvious interpretation at $\min K$ or $\max K$), and Claim 1 would again produce $[x,x+2r]\subseteq K$, a contradiction.

Thus every component is a nondegenerate closed interval. Let $I=[\alpha,\beta]$ be one such component. If $\alpha>\min K$ and points of $K$ accumulate at $\alpha$ from the left, the reflected Claim 2 gives $[\alpha-2r,\alpha]\subseteq K$, which merges with $I$, contradicting maximality of $I$. Therefore $\alpha$ has no points of $K$ immediately to its left, unless $\alpha=\min K$. In both cases Claim 1 applies and yields $[\alpha,\alpha+2r]\subseteq K$. Hence $\beta-\alpha\ge2r$.

Finally, only finitely many such disjoint intervals of length at least $2r$ can lie inside the compact interval $[\min K,\max K]$: for any $N$ of them, disjointness gives $2rN\le \max K-\min K$. This proves the lemma. $\square$

### Centers of distance of finite unions of intervals

#### Lemma 2
If $K\subset\mathbb R$ is a finite union of closed intervals, then $\mathcal D(K)$ is a finite union of intervals and singleton sets.

#### Proof

If $K$ is a singleton, then $\mathcal D(K)=\{0\}$, so assume $K$ has positive diameter. Write $K=\bigcup_{i=1}^N I_i$, where the $I_i=[\alpha_i,\beta_i]$ are pairwise disjoint and ordered. Let

$$
G_0=(-\infty,\alpha_1),\quad
G_i=(\beta_i,\alpha_{i+1})\ (1\le i<N),\quad
G_N=(\beta_N,\infty)
$$

be the complementary intervals. Put $\Delta=\operatorname{diam}K$. Necessarily $\mathcal D(K)\subseteq[0,\Delta]$.

For $a>0$,

$$
a\notin\mathcal D(K)
\iff
\exists t\in K\text{ such that }t-a\notin K\text{ and }t+a\notin K.
$$

Hence

$$
[0,\Delta]\setminus\mathcal D(K)
=
\bigcup_{i,j,k} P_{ijk},
$$

where

$$
P_{ijk}=\{a\in[0,\Delta]:\exists t\in I_i,\ t-a\in G_j,\ t+a\in G_k\}.
$$

There are only finitely many triples $(i,j,k)$.

For a fixed triple, the set of pairs $(t,a)$ satisfying

$$
t\in I_i,\qquad t-a\in G_j,\qquad t+a\in G_k,\qquad 0\le a\le\Delta
$$

is an intersection of linear half-planes in $\mathbb R^2$ (open or closed according to whether the endpoint is included). It is therefore convex. Its projection onto the $a$-axis is convex, hence an interval. Thus each $P_{ijk}$ is an interval, and $[0,\Delta]\setminus\mathcal D(K)$ is a finite union of intervals.

The complement inside $[0,\Delta]$ of finitely many intervals is again a finite union of intervals and singleton endpoints. Therefore $\mathcal D(K)$ is a finite union of intervals and singleton sets. $\square$

### The counterexample

Let $\Gamma$ be the middle-thirds Cantor set. We use only the following elementary facts: $\Gamma$ is compact, infinite, and has empty interior. For completeness: $\Gamma=\bigcap_{n\ge0}\Gamma_n$, where $\Gamma_n$ is the union of $2^n$ closed intervals of length $3^{-n}$; this gives compactness. It contains the infinitely many points $2/3^n$. If an interval $J$ of positive length were contained in $\Gamma$, then $J\subseteq\Gamma_n$ for every $n$; choosing $n$ with $3^{-n}<|J|$ contradicts the fact that every connected component of $\Gamma_n$ has length $3^{-n}$.

Define

$$
C=[0,1]\cup(2+\Gamma).
$$

Then $C\subset[0,\infty)$ is compact and $0\in C$.

Suppose, toward a contradiction, that $K\subset\mathbb R$ is nonempty compact with $\mathcal D(K)=C$. Since $[0,1]\subseteq\mathcal D(K)$, Lemma 1 with $r=1$ implies that $K$ is a finite union of closed intervals. By Lemma 2, $\mathcal D(K)=C$ would then be a finite union of intervals and singleton sets.

But

$$
C\cap[2,3]=2+\Gamma,
$$

which is infinite and has empty interior. A finite union of intervals and singletons, intersected with $[2,3]$, is again a finite union of intervals and singletons; if it has empty interior, all its interval pieces are degenerate, so it is finite. This contradicts that $2+\Gamma$ is infinite.

Therefore no compact $K\subset\mathbb R$ satisfies $\mathcal D(K)=C$. Hence the proposed universal realization statement is false. $\square$

## Source

Szymon Głąb and Franciszek Prus-Wiśniowski, *Achievement sets — current results and open problems*, **arXiv:2512.17285v1**, **Problem 34, PDF p. 12**.

[Problem 34 (PDF, p. 12)](https://arxiv.org/pdf/2512.17285v1#page=12) · [arXiv:2512.17285v1](https://arxiv.org/abs/2512.17285v1)
