# Verified proof

[Back to knowledge](../../KNOWLEDGE.md#fact-cf64fdc2f4d9dd90)

<!-- hyra:body -->
Let $B(t):=\sup_{p\in\mathbb R^n,\,0<\lambda<1}|\nabla_pX_\lambda(t,p)|$, with values in $[0,\infty]$. By F009 and F016 the solution $u$, its uniqueness, and the level graphs $X_\lambda$ are well defined under the stated scope.

Fix $\varepsilon>0$. Apply F002 with $m=1$ to the chosen finite locally bounded measurable representative $\gamma$. This gives a globally $C^1$ function $\eta_\varepsilon:\mathbb R^n\to\mathbb R$ and a radius $R_\varepsilon$ such that

$$
\operatorname{Lip}(\eta_\varepsilon)
=\sup_{p\ne q}\frac{|\eta_\varepsilon(p)-\eta_\varepsilon(q)|}{|p-q|}
\le\varepsilon,
\qquad
\eta_\varepsilon(p)=\gamma(p)\quad\text{for }|p|\ge R_\varepsilon .
$$

In particular $\eta_\varepsilon$ is globally Lipschitz with Lipschitz constant $L=\varepsilon<\infty$. The vertical discrepancy is finite: outside $B_{R_\varepsilon}$ it vanishes, while on the compact set $\overline B_{R_\varepsilon}$ the functions $\gamma$ and $\eta_\varepsilon$ are bounded, because $\gamma$ is locally bounded and $\eta_\varepsilon$ is continuous. Hence

$$
A_\varepsilon:=\operatorname{ess\,sup}_{p\in\mathbb R^n}|\gamma(p)-\eta_\varepsilon(p)|<\infty .
$$

We next verify the compact-time hypotheses of F050 for this pair $(\gamma,\eta_\varepsilon)$. Choose the fixed time $\tau=1$. Let $T>1$. By F054, applied on the compact time interval $[1,T]$,

$$
\lim_{R\to\infty}\ 
\sup_{\substack{1\le t\le T\\ |p|\ge R,\ 0<\lambda<1}}
|\nabla_pX_\lambda^\gamma(t,p)|=0 .
$$

By F051, also applied on $[1,T]$, if

$$
g_T(\lambda):=\sup_{\substack{1\le t\le T\\ p\in\mathbb R^n}}
|\nabla_pX_\lambda^\gamma(t,p)|,
$$

then $g_T(\lambda)\to0$ as $\lambda\downarrow0$ and as $\lambda\uparrow1$. Since these are ordinary limits of the function $g_T$, their epsilon-delta formulations give

$$
\lim_{\delta\downarrow0}\sup_{0<\lambda\le\delta}g_T(\lambda)=0,
\qquad
\lim_{\delta\downarrow0}\sup_{1-\delta\le\lambda<1}g_T(\lambda)=0.
$$

These two displays are precisely the endpoint-tail hypotheses required by F050 for the interval $[1,T]$. Thus all hypotheses of F050 hold with comparison graph $\eta_\varepsilon$ and constant $L=\varepsilon$. F050 yields

$$
\limsup_{t\to\infty}B(t)\le\varepsilon .
$$

Since $\varepsilon>0$ was arbitrary and $B(t)\ge0$, it follows that $\limsup_{t\to\infty}B(t)\le0$, hence

$$
\lim_{t\to\infty}
\sup_{\substack{p\in\mathbb R^n\\0<\lambda<1}}
|\nabla_pX_\lambda(t,p)|=0.
$$

In particular, for every fixed $\lambda_0\in(0,1)$,

$$
A_{\lambda_0}(t):=
\sup_{\substack{p\in\mathbb R^n\\0<\lambda\le\lambda_0}}
|\nabla_pX_\lambda(t,p)|\le B(t)\longrightarrow0 .
$$

The function $\gamma$ is measurable and locally essentially bounded, and $u$ is the F009 mild subgraph solution. We have just proved $A_{\lambda_0}(t)\to0$ for every $\lambda_0\in(0,1)$. Therefore all hypotheses of F015 are satisfied, and F015 gives

$$
\lim_{t\to\infty}
\sup_{(p,z)\in\mathbb R^n\times\mathbb R}
|\nabla_pu(t,p,z)|=0 .
$$

This proves both displayed assertions of the problem; indeed the first is proved in the stronger form with $0<\lambda<1$ instead of $0<\lambda\le\lambda_0$.
<!-- hyra:end-body -->
