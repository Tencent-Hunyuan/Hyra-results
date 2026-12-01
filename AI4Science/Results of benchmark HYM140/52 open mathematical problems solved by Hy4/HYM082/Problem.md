# 82. The growth of the Ohba number of K(3,b)

## Problem

For a finite simple graph $G$, its list chromatic number $\chi_\ell(G)$ is the least integer $r$ such that, for every assignment of a list of $r$ available colours to each vertex, there is a proper vertex colouring choosing each vertex's colour from its list. Write $\chi(G)$ for the ordinary chromatic number.

Let $b\ge1$ be an integer. Write $K_{3,b}$ for the complete bipartite graph with parts of sizes $3$ and $b$. For $t\ge0$, the join $K_t\vee K_{3,b}$ is obtained by taking a disjoint complete graph $K_t$ and adding every edge between it and $K_{3,b}$; $K_0$ is the empty graph.

Define

$$
\tau_0(3,b)=\min\{t\in\mathbb Z_{\ge0}:
\chi_\ell(K_t\vee K_{3,b})=\chi(K_t\vee K_{3,b})\}.
$$

Is

$$
\tau_0(3,b)=\Theta(\sqrt b)\qquad\text{as }b\to\infty?
$$

Explicitly, do there exist constants $c,C>0$ and an integer $b_0$ such that

$$
c\sqrt b\le\tau_0(3,b)\le C\sqrt b
\qquad\text{for all integers }b\ge b_0?
$$

## Source

Kennedy Cano, Emily Gutknecht, Gautham Kappaganthula, George Miller, Jeffrey A. Mudrock, and Ezekiel Thornburgh, *On the Ohba Number and Generalized Ohba Numbers of Complete Bipartite Graphs*, **arXiv:2403.06291v3**, **Question 14**, specialized to $s=0$ and $a=3$. The general question asks whether $\tau_s(a,b)=\Theta(b^{1/(2s+2)})$ for fixed integers $s\ge0$ and $a\ge s+2$.

[Original paper (Question 14)](https://arxiv.org/html/2403.06291v3) · [arXiv:2403.06291v3](https://arxiv.org/abs/2403.06291v3)
