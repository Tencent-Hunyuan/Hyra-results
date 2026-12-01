# Verified proof

[Back to knowledge](../../KNOWLEDGE.md#fact-764ba80eabbbab26)

<!-- hyra:body -->
Write $D(u)=\int_\Omega |u|^p$ and $G(u)=\int_\Omega|\nabla u|^p$. By Poincare's inequality and by testing with any nonzero $C_c^\infty(\Omega)$ function, $0<\lambda_1<\infty$.

First, $F$ is a continuous linear functional on $W$. If $p<N$, take $q$ with $\max\{p,\gamma'\}<q<p^*=Np/(N-p)$; this is possible because $p<p^*$ and $\gamma'<N/(N-1)<p^*$. Then $q'<\gamma$ and $f\in L^{q'}(\Omega)$. If $p=N$, take $q=p$; then $p'\le N$, with equality only when $N=p=2$, and since $\gamma>N$ we still have $\gamma>p'=q'$, hence $f\in L^{q'}(\Omega)$. If $p>N$, use the compact Morrey embedding and Arzela-Ascoli, $W\hookrightarrow C^0(\overline\Omega)$, and $f\in L^1(\Omega)$. In all cases $F$ is continuous. Moreover, under weak convergence in $W$, a subsequence converges strongly in the corresponding $L^q$ space (or uniformly when $p>N$); since the chosen $q$ is at least $p$, this also gives strong $L^p$ convergence. Thus $F$ passes to such limits.

We next show $F\ne0$. Choose $\eta>0$ with $A=\{f>\eta\}$ of positive measure. By inner regularity of Lebesgue measure, choose a compact $K\subset A$ with $|K|>0$. Since $K\Subset\Omega$, choose $\psi_1\in C_c^\infty(\Omega)$ with $0\le\psi_1\le1$ and $\psi_1=1$ on $K$. Then $F(\psi_1)\ge\eta|K|>0$. Since $C_c^\infty(\Omega)$ is infinite-dimensional, choose $\psi_2\in C_c^\infty(\Omega)$ linearly independent of $\psi_1$. If $F(\psi_2)=0$, then $\psi_2\in\ker F\setminus\{0\}$. Otherwise $F(\psi_2)\psi_1-F(\psi_1)\psi_2$ is nonzero and has $F$-value zero. Hence $\ker F\setminus\{0\}\neq\varnothing$, so $\Lambda_f$ is a well-defined finite number; and $\Lambda_f\ge\lambda_1$ follows from the definition of $\lambda_1$.

We need a direct sign statement. Claim: if $z\in W\setminus\{0\}$, $z\ge0$ a.e., and $G(z)=\lambda_1D(z)$, then $z>0$ a.e. in $\Omega$. To prove it, normalize $D(z)=1$. Since $z$ minimizes the Rayleigh quotient $G/D$ subject to $D=1$, differentiating $t\mapsto G(z+tw)/D(z+tw)$ at $t=0$, in both directions $\pm w$, gives

$$
\int_\Omega |\nabla z|^{p-2}\nabla z\cdot\nabla w=\lambda_1\int_\Omega z^{p-1}w
\qquad(w\in W).
$$

Thus $z$ is a weak solution of $-\Delta_pz=\lambda_1z^{p-1}$ with $\|z\|_p=1$. By the active fact `0dacaa38a45374c3`, applied with $h=0$, $\lambda=\lambda_1$, $H=1$, $M=1$, we get $z\in L^\infty(\Omega)$.

Let $B_{2r}=B(x_0,2r)\Subset\Omega$, let $\eta\in C_c^\infty(B_{2r})$ satisfy $0\le\eta\le1$, $\eta=1$ on $B_r=B(x_0,r)$, and let $0<\varepsilon<1$, $z_\varepsilon=z+\varepsilon$. The function $\varphi=\eta^p z_\varepsilon^{1-p}$ belongs to $W$ and is nonnegative. Testing the eigenfunction equation by $\varphi$ gives

$$
p\int \eta^{p-1}z_\varepsilon^{1-p}|\nabla z|^{p-2}\nabla z\cdot\nabla\eta
-(p-1)\int \eta^p z_\varepsilon^{-p}|\nabla z|^p
=\lambda_1\int \eta^p z^{p-1}z_\varepsilon^{1-p}\ge0.
$$

Since $\nabla z_\varepsilon=\nabla z$,

$$
(p-1)\int \eta^p|\nabla\log z_\varepsilon|^p
\le p\int \eta^{p-1}|\nabla\log z_\varepsilon|^{p-1}|\nabla\eta|.
$$

Young's inequality yields

$$
\int_{B_r}|\nabla\log(z+\varepsilon)|^p\le C,
$$

with $C$ independent of $\varepsilon$.

Suppose now that both $\{z=0\}\cap B_r$ and $\{z>0\}\cap B_r$ have positive measure. Choose $\delta>0$ such that $E_\delta=\{z>\delta\}\cap B_r$ has positive measure. Set $g_\varepsilon=\log(z+\varepsilon)$. On $\{z=0\}\cap B_r$, $g_\varepsilon=\log\varepsilon$, and $g_\varepsilon\le\log(\|z\|_\infty+1)$ on $B_r$. Therefore the mean $m_\varepsilon=\fint_{B_r}g_\varepsilon$ tends to $-\infty$. On $E_\delta$, $g_\varepsilon\ge\log\delta$, so $\|g_\varepsilon-m_\varepsilon\|_{L^p(B_r)}\to\infty$. This contradicts the Poincare inequality and the uniform gradient bound. Thus, for every such $B_r$, either $z=0$ a.e. in $B_r$ or $z>0$ a.e. in $B_r$.

Define $Z$ as the set of points having a neighbourhood on which $z=0$ a.e., and $P$ as the set of points having a neighbourhood on which $z>0$ a.e. The preceding paragraph shows $Z\cup P=\Omega$; both sets are open and disjoint. Since $\Omega$ is connected and $z\not\equiv0$, $P\ne\varnothing$, hence $Z=\varnothing$ and $P=\Omega$. A countable cover by positivity neighbourhoods gives $z>0$ a.e. in $\Omega$. The claim is proved.

Now assume, toward contradiction, that $\Lambda_f=\lambda_1$. Choose $u_n\in W$ with $F(u_n)=0$, $D(u_n)=1$, and $G(u_n)\to\lambda_1$. Then $(u_n)$ is bounded in $W$. Passing to a subsequence, $u_n\rightharpoonup u$ in $W$, $u_n\to u$ strongly in $L^p$, and, by the compactness choice above, strongly in the $L^q$ space (or uniformly if $p>N$) needed for $F$. Hence $D(u)=1$ and $F(u)=0$. Weak lower semicontinuity gives $G(u)\le\liminf G(u_n)=\lambda_1$, while the definition of $\lambda_1$ gives $G(u)\ge\lambda_1$. Thus $G(u)=\lambda_1D(u)$.

Decompose $u=u^+-u^-$. Since $G(u)=G(u^+)+G(u^-)$ and $D(u)=D(u^+)+D(u^-)$, and since $G(u^\pm)\ge\lambda_1D(u^\pm)$, equality in the sum forces equality for every nonzero $u^\pm$. If both $u^+$ and $u^-$ were nonzero, the claim would make both strictly positive a.e. in $\Omega$, impossible because their supports are disjoint. Hence $u$ has one sign. Applying the claim to $u^+$ or $u^-$, whichever is nonzero, shows that $|u|>0$ a.e. Consequently $F(u)>0$ if $u\ge0$, and $F(u)<0$ if $u\le0$, because $f\ge0$, $f\not\equiv0$. This contradicts $F(u)=0$. Therefore $\Lambda_f>\lambda_1$.
<!-- hyra:end-body -->
