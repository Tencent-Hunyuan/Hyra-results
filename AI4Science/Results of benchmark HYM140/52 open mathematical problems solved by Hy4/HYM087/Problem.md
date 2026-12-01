# 87. Uniqueness of a positive bounded solution outside two balls

## Problem

Let $d\ge2$, $r_1,r_2>0$, and $a_1,a_2\in\mathbb R^d$ satisfy $|a_1-a_2|>r_1+r_2$. Define the exterior domain

$$
\Omega=\mathbb R^d\setminus
\left(\overline{B_{r_1}(a_1)}\cup\overline{B_{r_2}(a_2)}\right).
$$

Let $f:[0,\infty)\to\mathbb R$ be of class $C^{1,\gamma}$ for some $\gamma\in(0,1]$, and assume

$$
f(0)=f(1)=0,\qquad f>0\text{ on }(0,1),\qquad
f'(0)>0,\qquad f'(1)<0,\qquad f<0\text{ on }(1,\infty).
$$

Does the problem

$$
\begin{cases}
-\Delta u=f(u)&\text{in }\Omega,\\
u=0&\text{on }\partial\Omega
\end{cases}
$$

admit a unique positive bounded solution, meaning $u>0$ in $\Omega$ and $\sup_\Omega u<\infty$? Does the answer depend on the radii of the balls or their separation?

No additional boundary condition at infinity is imposed. The question concerns all strictly disjoint pairs of balls, not only sufficiently separated ones.

## Source

Henri Berestycki and Cole Graham, *A Stable-Compact Method for Qualitative Properties of Semilinear Elliptic Equations*, **Archive for Rational Mechanics and Analysis 250 (2026), Article 21**, **§8.5, “Specific Domains,” Open Question 7(ii)**, referring to Equation (1.1) and the standing assumptions on $f$.

The question is cited from the journal version, DOI **10.1007/s00205-026-02168-6**. The predecessor preprint is **arXiv:2309.16642**.

[Journal article and Open Question 7(ii)](https://link.springer.com/article/10.1007/s00205-026-02168-6) · [DOI](https://doi.org/10.1007/s00205-026-02168-6) · [Preprint record](https://arxiv.org/abs/2309.16642)
