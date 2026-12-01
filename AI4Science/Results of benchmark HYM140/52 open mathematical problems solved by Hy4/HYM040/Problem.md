# 40. Counting nice bases of direct sums of Heisenberg Lie algebras

## Problem

Let $\mathfrak h_3$ be the real three-dimensional Heisenberg Lie algebra with basis $x,y,z$ and only nonzero bracket, up to skew-symmetry, $[x,y]=z$. For an integer $k\ge1$, put

$$
\mathfrak g_k=\mathfrak h_3^{\oplus 2k}.
$$

A basis $B=(e_1,\ldots,e_{6k})$ of $\mathfrak g_k$, with structure constants defined by

$$
[e_i,e_j]=\sum_r c_{ij}^{r}e_r,
$$

is **nice** if both of the following hold:

1. For each pair $i,j$, there is at most one $r$ with $c_{ij}^{r}\ne0$.
2. If $c_{ij}^{r}\ne0$ and $c_{st}^{r}\ne0$, then either $\{i,j\}=\{s,t\}$ or $\{i,j\}\cap\{s,t\}=\varnothing$.

Two nice bases $B=(e_i)$ and $B'=(e'_i)$ are equivalent if there are a Lie algebra automorphism $A$, a permutation $\sigma$, and nonzero real scalars $a_i$ such that

$$
A(e_i)=a_i e'_{\sigma(i)}\qquad\text{for all }i.
$$

Determine the exact number of equivalence classes of nice bases of $\mathfrak g_k$ for every integer $k\ge1$.

## Source

Jonas Deré and Jeroen Gantois, *Nice bases for Lie algebras*, **arXiv:2603.16540v1**, §1, **the unnumbered discussion immediately after Question 1.3, p. 2**, which singles out $\bigoplus_{i=1}^{2k}\mathfrak h_3$ and states that its exact number of nice bases is unknown in general. Nice bases and their equivalence are Definitions 1.1–1.2, pp. 1–2.

[Selected family (PDF, p. 2)](https://arxiv.org/pdf/2603.16540v1#page=2) · [arXiv:2603.16540v1](https://arxiv.org/abs/2603.16540v1)
