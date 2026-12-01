# 80. Uniform flattening of reaction–diffusion fronts in the whole space

## Problem

Let $N\ge2$ be an integer, and let $f\in C^1([0,1])$ satisfy $f(0)=f(1)=0$. Consider

$$
\partial_tu=\Delta u+f(u),\qquad t>0,\quad x\in\mathbb R^N.
$$

Assume that the equation admits a planar traveling front connecting $1$ to $0$ with positive speed: there exist $c_0>0$ and $\phi\in C^2(\mathbb R)$ such that

$$
\phi''+c_0\phi'+f(\phi)=0,\qquad
0<\phi(z)<1,\qquad
\lim_{z\to-\infty}\phi(z)=1,\quad
\lim_{z\to+\infty}\phi(z)=0.
$$

Thus $\phi(x\cdot e-c_0t)$ is a solution for every direction $e\in S^{N-1}$.

Write $x=(x',x_N)\in\mathbb R^{N-1}\times\mathbb R$, and let $u$ be the solution with initial datum

$$
u_0(x',x_N)=
\begin{cases}
0,&x_N>\gamma(x'),\\
1,&x_N\le\gamma(x'),
\end{cases}
\qquad\gamma\in L^\infty_{\mathrm{loc}}(\mathbb R^{N-1}).
$$

For $t>0$, $x'\in\mathbb R^{N-1}$, and $\lambda\in(0,1)$, let $X_\lambda(t,x')$ denote the level-set height determined by

$$
u(t,x',X_\lambda(t,x'))=\lambda.
$$

Suppose that $\gamma$ is of class $C^1$ outside a compact set and that

$$
\lim_{|x'|\to\infty}\nabla\gamma(x')=0.
$$

Prove or disprove that, for every $\lambda_0\in(0,1)$,

$$
\lim_{t\to\infty}\sup_{\substack{x'\in\mathbb R^{N-1}\\0<\lambda\le\lambda_0}}
\left|\nabla_{x'}X_\lambda(t,x')\right|=0,
$$

and, moreover,

$$
\lim_{t\to\infty}\sup_{x\in\mathbb R^N}
\left|\nabla_{x'}u(t,x)\right|=0.
$$

The first limit must be uniform over the whole transverse space and over levels arbitrarily close to zero, not merely over a compact interval of levels inside $(0,1)$. No global boundedness assumption on $\gamma$ is imposed.

## Source

François Hamel and Luca Rossi, *Spreading, flattening and logarithmic lag for reaction-diffusion equations in $\mathbb R^N$: old and new results*, **arXiv:2307.03555v2**, §3, **Conjecture 3.4, PDF p. 22**, Equations (3.11)–(3.13). The equation and assumptions on $f$ appear on p. 2; the positive-speed traveling-front assumption is Hypothesis 2.2 and Equation (2.8), p. 7; the initial datum and level-set height are Equations (3.1)–(3.2), p. 18.

Journal version: **EMS Surveys in Mathematical Sciences**, DOI **10.4171/EMSS/85**. The numbering and page references above are to arXiv v2, dated **1 July 2024**.

[Conjecture 3.4 (PDF, p. 22)](https://arxiv.org/pdf/2307.03555v2#page=22) · [Hypothesis 2.2 (PDF, p. 7)](https://arxiv.org/pdf/2307.03555v2#page=7) · [Initial datum and level-set height (PDF, p. 18)](https://arxiv.org/pdf/2307.03555v2#page=18) · [arXiv:2307.03555v2](https://arxiv.org/abs/2307.03555v2) · [Journal article](https://doi.org/10.4171/EMSS/85)
