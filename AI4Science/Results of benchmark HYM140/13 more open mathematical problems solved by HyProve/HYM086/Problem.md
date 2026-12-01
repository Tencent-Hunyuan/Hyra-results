# 86. Uniqueness near the first eigenvalue in the antimaximum regime for the p-Laplacian

## Problem

Let $p>1$ with $p\ne2$, and let $\Omega\subset\mathbb R^N$, $N\ge1$, be a bounded domain of class $C^{1,1}$. Assume that

$$
f\ge0,\qquad f\not\equiv0\text{ in }\Omega,\qquad
f\in L^\gamma(\Omega)\text{ for some }\gamma>N.
$$

Consider the Dirichlet problem

$$
\begin{cases}
-\Delta_pu=\lambda|u|^{p-2}u+f(x)&\text{in }\Omega,\\
u=0&\text{on }\partial\Omega,
\end{cases}
\qquad
\Delta_pu=\operatorname{div}(|\nabla u|^{p-2}\nabla u).
$$

Solutions are weak solutions in $W^{1,p}_0(\Omega)$. Let $\lambda_1$ be the first Dirichlet eigenvalue of the $p$-Laplacian, equivalently

$$
\lambda_1=\inf_{0\ne v\in W^{1,p}_0(\Omega)}
\frac{\int_\Omega|\nabla v|^p\,dx}{\int_\Omega|v|^p\,dx}.
$$

Is the solution unique when $\lambda$ approaches $\lambda_1$ from above? More precisely, for each such $\Omega,p,f$, does there exist $\delta>0$ such that the problem has exactly one weak solution for every

$$
\lambda\in(\lambda_1,\lambda_1+\delta)?
$$

The neighbourhood may depend on $\Omega,p,f$; no uniformity over different right-hand sides is required.

## Source

Vladimir Bobkov, *Remarks on the antimaximum principle*, **arXiv:2608.03460v1**, **Open problem 1.12, PDF p. 7**. The equation $(\mathcal D_\lambda)$ and assumption (1.1) are on p. 1.

[Open problem 1.12 (PDF, p. 7)](https://arxiv.org/pdf/2608.03460v1#page=7) · [Equation and assumptions (PDF, p. 1)](https://arxiv.org/pdf/2608.03460v1#page=1) · [arXiv:2608.03460v1](https://arxiv.org/abs/2608.03460v1)
