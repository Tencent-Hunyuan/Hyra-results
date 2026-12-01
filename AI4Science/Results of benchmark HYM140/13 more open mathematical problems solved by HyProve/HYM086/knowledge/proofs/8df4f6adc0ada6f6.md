# Verified proof

[Back to knowledge](../../KNOWLEDGE.md#fact-8df4f6adc0ada6f6)

<!-- hyra:body -->
Let $d:=d_\Omega$, $a(x):=|\nabla\phi(x)|$, and $Z:=\{a=0\}$. Since $\phi\in C^1(\overline\Omega)$, $A_0:=\|\phi\|_{L^\infty(\Omega)}$ and $A_1:=\|\nabla\phi\|_{L^\infty(\Omega)}$ are finite and positive. By active F080, after using the continuous representative,

$$
\phi=0\text{ on }\partial\Omega,\qquad \phi>0\text{ in }\Omega,\qquad
m d(x)\le \phi(x)\le M d(x)\quad(x\in\Omega)
\tag{1}
$$

for some $m,M>0$.

Let $\mathcal V$ be the vector space of all $\eta\in C_c^\infty(\Omega)$ with finite extended weighted norm. On $Z$, finite norm means $\nabla\eta=0$ a.e. on $Z$; elsewhere the displayed integrand has its ordinary value. The formula

$$
\langle \eta,\zeta\rangle_\phi
:=\int_{\Omega\setminus Z}a^{p-2}\nabla\eta\cdot\nabla\zeta\,dx
+\int_\Omega \phi^{p-2}\eta\zeta\,dx
$$

is an inner product on $\mathcal V$, and $H_\phi$ is its Hilbert completion.

1. Injection into $W^{1,2}_0$. For $\eta\in\mathcal V$, since $1<p<2$,

$$
\int_\Omega \eta^2\,dx
\le A_0^{2-p}\int_\Omega \phi^{p-2}\eta^2\,dx,
\tag{2}
$$

and, because $\nabla\eta=0$ a.e. on $Z$,

$$
\int_\Omega|\nabla\eta|^2\,dx
=
\int_{\Omega\setminus Z}a^{2-p}a^{p-2}|\nabla\eta|^2\,dx
\le
A_1^{2-p}\int_{\Omega\setminus Z}a^{p-2}|\nabla\eta|^2\,dx .
\tag{3}
$$

Thus the identity map $\mathcal V\to W^{1,2}_0(\Omega)$ is continuous with respect to the weighted norm, so it extends to a continuous linear map $I:H_\phi\to W^{1,2}_0(\Omega)$. We prove that $I$ is injective.

Let $x\in H_\phi$ with $I(x)=0$. Choose a weighted-Cauchy sequence $\eta_k\in\mathcal V$ representing $x$. By continuity of $I$, $\eta_k\to0$ in $W^{1,2}(\Omega)$. Fix $\varepsilon>0$. Choose $K$ such that

$$
\|\eta_j-\eta_k\|_\phi\le\varepsilon\qquad(j,k\ge K).
\tag{4}
$$

Fix $k\ge K$. Since $\eta_j\to0$ in $W^{1,2}$, choose a subsequence $j_\ell\to\infty$ with $\eta_{j_\ell}\to0$ a.e. and $\nabla\eta_{j_\ell}\to0$ a.e.; also take $j_\ell\ge K$. Then $\phi>0$ a.e. and Fatou gives

$$
\int_\Omega \phi^{p-2}\eta_k^2\,dx
\le
\liminf_{\ell\to\infty}
\int_\Omega \phi^{p-2}(\eta_{j_\ell}-\eta_k)^2\,dx
\le \varepsilon^2 .
\tag{5}
$$

Similarly, on $\Omega\setminus Z$ we have $\nabla\eta_{j_\ell}\to0$ a.e.; on $Z$, all $\nabla\eta_j$ and $\nabla\eta_k$ vanish a.e. by membership in $\mathcal V$. Hence Fatou applied on $\Omega\setminus Z$ gives

$$
\int_{\Omega\setminus Z}a^{p-2}|\nabla\eta_k|^2\,dx
\le
\liminf_{\ell\to\infty}
\int_{\Omega\setminus Z}a^{p-2}|\nabla(\eta_{j_\ell}-\eta_k)|^2\,dx
\le \varepsilon^2 .
\tag{6}
$$

Together, $\|\eta_k\|_\phi^2\le2\varepsilon^2$ for every $k\ge K$. Thus $\eta_k\to0$ in the weighted norm, so $x=0$. Therefore $I$ is injective, and we identify $H_\phi$ with its image in $W^{1,2}_0(\Omega)$.

We also record the induced identification of the weighted components. If $\eta_k\in\mathcal V$ is weighted-Cauchy and $h=I(x)$, then $\eta_k\to h$ in $W^{1,2}$. The functions $\phi^{(p-2)/2}\eta_k$ and $a^{(p-2)/2}\nabla\eta_k$, with the latter set to $0$ on $Z$, are Cauchy in $L^2$. Passing to an a.e. convergent subsequence of $\eta_k$ and $\nabla\eta_k$, and using $\phi>0$ in $\Omega$ and $\nabla h=0$ a.e. on $Z$, identifies those limits with $\phi^{(p-2)/2}h$ and $a^{(p-2)/2}\nabla h$ (the latter read as $0$ on $Z$). Consequently

$$
\|h\|_{L^2}^2+\|\nabla h\|_{L^2}^2\le C\|h\|_\phi^2
\qquad(h\in H_\phi).
\tag{7}
$$

2. Boundary Hardy estimate. Let $r_0$ and the collar charts be supplied by active F072, and reduce $r_0$ if needed. For $0<\rho<r_0$ put $\Omega_\rho:=\{d<\rho\}$. First take $\eta\in\mathcal V$. In one collar chart $\Phi(y',s)$, $0<s<\rho$, put $v(y',s):=\eta(\Phi(y',s))$. Since $\eta$ is compactly supported inside $\Omega$, $v(y',0)=0$. For a.e. $y'$,

$$
|v(y',s)|^2\le s\int_0^s|\partial_t v(y',t)|^2\,dt ,
$$

hence

$$
\int_{V'}\int_0^\rho s^{p-2}|v|^2\,ds\,dy'
\le
\int_{V'}\int_0^\rho s^{p-1}\int_0^s|\partial_t v(y',t)|^2\,dt\,ds\,dy'
$$


$$
=
\int_{V'}\int_0^\rho |\partial_t v(y',t)|^2
\left(\int_t^\rho s^{p-1}\,ds\right)dt\,dy'
\le
\frac{\rho^p}{p}\int_{V'}\int_0^\rho|\partial_t v|^2\,dt\,dy' .
$$

Using $m s\le\phi(\Phi(y',s))$ from (1), the Jacobian bounds of F072, and summing the finitely many charts,

$$
\int_{\Omega_\rho}\phi^{p-2}\eta^2\,dx
\le C\rho^p\int_{\Omega_\rho}|\nabla\eta|^2\,dx
\le C\rho^p\|\eta\|_\phi^2 .
\tag{8}
$$

Now let $h\in H_\phi$ and choose $\eta_k\in\mathcal V$ with $\eta_k\to h$ in $H_\phi$. By the preceding identification, $\eta_k\to h$ in $W^{1,2}$ and $\phi^{(p-2)/2}\eta_k\to\phi^{(p-2)/2}h$ in $L^2$. Passing to the limit in (8) gives

$$
\int_{\Omega_\rho}\phi^{p-2}h^2\,dx
\le C\rho^p\|h\|_\phi^2
\qquad(h\in H_\phi,\ 0<\rho<r_0).
\tag{9}
$$

3. Compactness. Let $(h_n)$ be bounded in $H_\phi$. By (7) it is bounded in $W^{1,2}_0(\Omega)$. Since $H_\phi$ is Hilbert, pass to a subsequence with $h_n\rightharpoonup h$ in $H_\phi$, hence weakly in $W^{1,2}_0$. Active F124 yields a further subsequence $h_n\to u$ strongly in $L^2(\Omega)$. Weak $W^{1,2}$-convergence to $h$ and strong $L^2$-convergence to $u$ imply $u=h$. Thus $h\in H_\phi$ and $z_n:=h_n-h$ is bounded in $H_\phi$ with $z_n\to0$ strongly in $L^2(\Omega)$.

For fixed $\rho\in(0,r_0)$, (9) applied to $z_n$ gives

$$
\int_{\Omega_\rho}\phi^{p-2}z_n^2\,dx
\le C\rho^p\|z_n\|_\phi^2\le C'\rho^p .
\tag{10}
$$

On $K_\rho:=\Omega\setminus\Omega_\rho$, (1) gives $\phi\ge m\rho$. Since $p-2<0$, $\phi^{p-2}\le(m\rho)^{p-2}$, so

$$
\int_{K_\rho}\phi^{p-2}z_n^2\,dx
\le (m\rho)^{p-2}\|z_n\|_{L^2(\Omega)}^2\to0 .
\tag{11}
$$

Combining (10) and (11),

$$
\limsup_{n\to\infty}\int_\Omega\phi^{p-2}z_n^2\,dx\le C'\rho^p .
$$

Letting $\rho\downarrow0$ proves strong convergence in $L^2(\Omega,\phi^{p-2}dx)$. The same subsequence already converges strongly in $L^2(\Omega)$. Therefore both embeddings are compact.
<!-- hyra:end-body -->
