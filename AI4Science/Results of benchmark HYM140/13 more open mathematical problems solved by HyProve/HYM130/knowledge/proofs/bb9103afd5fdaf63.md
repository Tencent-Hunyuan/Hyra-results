# Verified proof

[Back to knowledge](../../KNOWLEDGE.md#fact-bb9103afd5fdaf63)

<!-- hyra:body -->
Fix $\mu\in\mathcal P_n^\infty$ and write $V=V_\mu$, $R=R_\mu$.

First, evenness and convexity give $V(0)\le \frac12V(x)+\frac12V(-x)=V(x)$. The supporting-hyperplane inequality for the convex differentiable function $V$, evaluated at $0$, gives

$$
V(0)\ge V(x)+\langle \nabla V(x),0-x\rangle
=V(x)-R(x).
$$

Hence $R(x)\ge V(x)-V(0)\ge 0$.

We now compute the integral with compactly supported cutoffs. Choose a smooth nonincreasing function $\eta:[0,\infty)\to[0,1]$ such that $\eta(t)=1$ for $0\le t\le1$, $\eta(t)=0$ for $t\ge2$, and $|\eta'|\le C$ for some finite $C$. Define $\phi_\rho(x)=\eta(|x|/\rho)$ for $\rho>0$. Because $\eta$ is constant near $0$, each $\phi_\rho$ is $C^\infty$; it has compact support in $B_{2\rho}$, equals $1$ on $B_\rho$, and satisfies

$$
|\nabla\phi_\rho(x)|\le \frac C\rho\,\mathbf 1_{\{\rho<|x|<2\rho\}}.
$$

Also, for each fixed $x$, $\rho\mapsto\phi_\rho(x)$ is nondecreasing and $\phi_\rho(x)\to1$.

For fixed $\rho$, the vector field $F(x)=x\,\phi_\rho(x)e^{-V(x)}$ is $C^1$ with compact support. Therefore its divergence has integral zero. Since

$$
\nabla\cdot F
=
n\phi_\rho e^{-V}
+\langle x,\nabla\phi_\rho\rangle e^{-V}
-\phi_\rho \langle\nabla V,x\rangle e^{-V},
$$

we obtain

$$
\int \phi_\rho R\,d\mu
=
n\int \phi_\rho\,d\mu
+
\int \langle x,\nabla\phi_\rho\rangle\,d\mu .
\tag{1}
$$

No boundary term occurs because $F$ is compactly supported.

Let $\rho\to\infty$. Since $\mu$ is a probability measure and $\phi_\rho\to1$ with $0\le\phi_\rho\le1$, dominated convergence gives $\int\phi_\rho\,d\mu\to1$. The last term in (1) is bounded by

$$
\int |x|\,|\nabla\phi_\rho(x)|\,d\mu(x)
\le
\int_{\rho<|x|<2\rho} \frac{C}{\rho}|x|\,d\mu(x)
\le
2C\,\mu\{|x|>\rho\}\to0.
$$

Thus the right-hand side of (1) tends to $n$. On the left, $R\ge0$, $\phi_\rho R\ge0$, and $\phi_\rho R\uparrow R$ pointwise. By monotone convergence,

$$
\int R\,d\mu=\lim_{\rho\to\infty}\int\phi_\rho R\,d\mu=n.
$$

This also proves that $R$ is $\mu$-integrable. The covariance assumption was not used in the calculation, but is part of the stated class.
<!-- hyra:end-body -->
