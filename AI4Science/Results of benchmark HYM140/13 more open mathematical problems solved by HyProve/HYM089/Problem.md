# 89. A next-order asymptotic constant for the effective speed in a cellular flow

## Problem

For $x=(x_1,x_2)\in\mathbb R^2$, define the stream function and velocity field

$$
H(x_1,x_2)=\sin x_1\sin x_2,\qquad
V(x)=(-\partial_{x_2}H(x),\partial_{x_1}H(x)).
$$

For a unit vector $p=(p_1,p_2)\in S^1$ and $A>0$, let $G$ be the viscosity solution of

$$
G_t+|DG|+AV(x)\cdot DG=0,\qquad G(x,0)=p\cdot x,
$$

where $DG$ denotes the spatial gradient. Define the effective speed by

$$
\overline H(p,A)=-\lim_{t\to\infty}\frac{G(x,t)}{t}.
$$

Does there exist a constant $C$ such that, for some $\alpha\in[0,1)$,

$$
\left|\overline H(p,A)-
\frac{A\pi(|p_1|+|p_2|)}{2\log A+C}\right|
=O(A^\alpha)\qquad\text{as }A\to\infty?
$$

The correction $C$ is independent of $A$. The original question does not separately specify whether the remainder is uniform over all directions $p$.

## Source

Jack Xin, Yifeng Yu, and Paul Ronney, *Lagrangian, Game Theoretic and PDE Methods for Averaging G-equations in Turbulent Combustion: Existence and Beyond*, **arXiv:2401.14575v1**, **Question 2, PDF p. 23 (printed p. 22)**. The effective-speed limit is Equation (2.8), and the bounds motivating the correction are Equation (3.6), discussed in §3.3. The source writes the error estimate as $\le O(A^\alpha)$.

[Question 2 (PDF, p. 23)](https://arxiv.org/pdf/2401.14575v1#page=23) · [arXiv:2401.14575v1](https://arxiv.org/abs/2401.14575v1)
