# Verified proof

[Back to knowledge](../../KNOWLEDGE.md#fact-47d981ab3dd9ccdb)

<!-- hyra:body -->
We prove the displayed $\delta$-statement by contradiction. Let $\phi_1$ be the eigenfunction fixed in the statement. Active fact F014 (`f4a5d1f9cbb1d679`) gives $\phi_1>0$ a.e.; F007 (`46a1373f447decf1`) gives $\phi_1\in L^\infty(\Omega)$. Since $f\in L^\gamma(\Omega)$, $\Omega$ has finite measure, $f\ge0$, and $f\not\equiv0$, we have $A=\int_\Omega f\phi_1\in(0,\infty)$.

Assume the conclusion is false. Then there are $\eta_0>0$, numbers $\lambda_n\in(\lambda_1,\lambda_1+1/n)$, and positive weak solutions $v_n$ of the transformed problem such that, with

$$
R_n:=\|v_n\|_{L^p(\Omega)},\qquad w_n:=\frac{v_n}{R_n},\qquad
\varepsilon_n:=\lambda_n-\lambda_1,\qquad \alpha_n:=R_n^{p-1},
$$

one has

$$
\left|\alpha_n\varepsilon_n-A\right|\ge\eta_0
\tag{1}
$$

for every $n$. We may discard finitely many terms. By F019 (`c3f275b447473521`), $R_n\to\infty$; hence $R_n\ge1$ and $\mu_n:=R_n^{1-p}=\alpha_n^{-1}\le1$ for all remaining $n$. By F021 (`91d8658532d90058`), $w_n\to\phi_1$ strongly in $W^{1,p}_0(\Omega)$. By F003 (`0dacaa38a45374c3`) applied to $w_n$, with $\lambda=\lambda_n\le\lambda_1+1$, $h=-\mu_nf$, $\|h\|_{L^\gamma}\le\|f\|_{L^\gamma}$, and $\|w_n\|_{L^p}=1$, the sequence $w_n$ is uniformly bounded in $L^\infty(\Omega)$. F007 gives $\phi_1\in L^\infty(\Omega)$. Also F028 (`f98a839e0e894f23`) gives, after again discarding finitely many terms,

$$
\alpha_n\varepsilon_n>A-\frac{\eta_0}{2}.
\tag{2}
$$

Combining (1) and (2) yields $\alpha_n\varepsilon_n\ge A+\eta_0$ for all large $n$. We pass to a subsequence, without changing notation, so that $w_n\to\phi_1$ a.e. in $\Omega$. All preceding inequalities remain true on the subsequence.

For each $n$, $w_n>0$ a.e., $\|w_n\|_{L^p}=1$, and homogeneity of the $p$-Laplacian gives

$$
\int_\Omega|\nabla w_n|^{p-2}\nabla w_n\cdot\nabla\xi\,dx
=\lambda_n\int_\Omega w_n^{p-1}\xi\,dx-\mu_n\int_\Omega f\xi\,dx
\qquad(\xi\in W^{1,p}_0(\Omega)).
\tag{3}
$$

Fix $\rho>0$ and set

$$
\xi_{n,\rho}:=\frac{\phi_1^p}{(w_n+\rho)^{p-1}}.
$$

Since $\phi_1,w_n\in W^{1,p}_0(\Omega)\cap L^\infty(\Omega)$ and the map $(s,t)\mapsto s_+^p/(t_++\rho)^{p-1}$ is Lipschitz on the bounded range of $(\phi_1,w_n)$, the Sobolev chain rule gives $\xi_{n,\rho}\in W^{1,p}_0(\Omega)$; moreover $\xi_{n,\rho}\le\rho^{1-p}\|\phi_1\|_\infty^p$.

At a.e. point, convexity of $X\mapsto |X|^p$ gives, for $X,Y\in\mathbb R^N$,

$$
|X|^p\ge |Y|^p+p|Y|^{p-2}Y\cdot(X-Y)
=p|Y|^{p-2}Y\cdot X-(p-1)|Y|^p .
\tag{4}
$$

Take $X=\nabla\phi_1$ and $Y=\phi_1\nabla w_n/(w_n+\rho)$. After computing $\nabla\xi_{n,\rho}$, (4) becomes the pointwise inequality

$$
|\nabla\phi_1|^p
\ge
|\nabla w_n|^{p-2}\nabla w_n\cdot\nabla\xi_{n,\rho}.
\tag{5}
$$

Integrating (5), using (3) with $\xi=\xi_{n,\rho}$, and using $\int_\Omega|\nabla\phi_1|^p=\lambda_1\int_\Omega\phi_1^p=\lambda_1$, we obtain

$$
\lambda_1
\ge
\lambda_n\int_\Omega\left(\frac{w_n}{w_n+\rho}\right)^{p-1}\phi_1^p\,dx
-\mu_n\int_\Omega\frac{f\phi_1^p}{(w_n+\rho)^{p-1}}\,dx .
$$

Define

$$
P_{n,\rho}:=\int_\Omega\left[1-\left(\frac{w_n}{w_n+\rho}\right)^{p-1}\right]\phi_1^p\,dx,
\qquad
Q_{n,\rho}:=\int_\Omega\frac{f\phi_1^p}{(w_n+\rho)^{p-1}}\,dx .
$$

Since $\|\phi_1\|_{L^p}=1$, the preceding inequality is

$$
\varepsilon_n\le\lambda_nP_{n,\rho}+\mu_nQ_{n,\rho}.
$$

Multiplying by $\alpha_n=\mu_n^{-1}$ gives

$$
\alpha_n\varepsilon_n\le \lambda_n\alpha_nP_{n,\rho}+Q_{n,\rho}.
\tag{6}
$$

For fixed $n$, $0\le P_{n,\rho}\le\int_\Omega\phi_1^p=1$, and $P_{n,\rho}\to0$ as $\rho\downarrow0$ by dominated convergence, because $w_n>0$ a.e. Thus we may choose $0<\rho_n<1/n$ such that

$$
\alpha_nP_{n,\rho_n}<\frac1n.
\tag{7}
$$

We claim $Q_{n,\rho_n}\to A$. Let

$$
H_n:=\frac{f\phi_1^p}{w_n^{p-1}},
\qquad
q_n:=\frac{f\phi_1^p}{(w_n+\rho_n)^{p-1}},
$$

with $H_n$ and $q_n$ defined as $0$ on the null set where $w_n=0$. The additional hypothesis, for all large $n$, says $\|H_n\|_{L^r(\Omega)}\le K$. Since $\rho_n>0$, $0\le q_n\le H_n$ a.e., and therefore for every measurable $E\subset\Omega$,

$$
\int_E q_n\,dx\le\int_E H_n\,dx
\le K|E|^{1-1/r},
\tag{8}
$$

while $\int_\Omega q_n\le K|\Omega|^{1-1/r}$. Also $q_n\to f\phi_1$ a.e.: at a.e. point, $w_n\to\phi_1$, $\rho_n\to0$, and $\phi_1>0$. The limit $g:=f\phi_1$ belongs to $L^\gamma(\Omega)$, hence to $L^1(\Omega)$, because $\phi_1\in L^\infty(\Omega)$. The family $\{q_n\}$ is uniformly integrable by (8), and $\{g\}$ is absolutely integrable. We verify the needed convergence directly. Given $\sigma>0$, choose $\kappa>0$ so that $K\kappa^{1-1/r}<\sigma/3$ and $\int_E g<\sigma/3$ whenever $|E|<\kappa$. By Egorov's theorem on the finite-measure set $\Omega$, choose $E\subset\Omega$ with $|E|<\kappa$ such that $q_n\to g$ uniformly on $\Omega\setminus E$. Then, for large $n$,

$$
\int_\Omega|q_n-g|
\le \int_{\Omega\setminus E}|q_n-g|+\int_Eq_n+\int_Eg
<\sigma .
$$

Thus $\int_\Omega q_n\to\int_\Omega g=A$, as claimed.

Taking $\rho=\rho_n$ in (6) and using (7), $\lambda_n\to\lambda_1$, and $Q_{n,\rho_n}\to A$, we get

$$
\limsup_{n\to\infty}\alpha_n\varepsilon_n
\le
\limsup_{n\to\infty}\left(\lambda_n\alpha_nP_{n,\rho_n}+Q_{n,\rho_n}\right)
=A,
$$

contradicting $\alpha_n\varepsilon_n\ge A+\eta_0$. Hence the assumed failure of the $\delta$-statement is impossible. The threshold statement follows. No existence of positive transformed solutions was used or asserted.
<!-- hyra:end-body -->
