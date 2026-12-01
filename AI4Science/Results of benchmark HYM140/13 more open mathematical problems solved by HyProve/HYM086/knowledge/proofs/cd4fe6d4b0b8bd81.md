# Verified proof

[Back to knowledge](../../KNOWLEDGE.md#fact-cd4fe6d4b0b8bd81)

<!-- hyra:body -->
Use active fact F072. It supplies $r_0>0$, finitely many domains $V'_j\subset\mathbb R^{N-1}$, maps

$$
\Phi_j(y,s)=\theta_j(y)+s\nu(\theta_j(y)),\qquad (y,s)\in V'_j\times(0,r_0),
$$

bi-Lipschitz onto their images, with $d_\Omega(\Phi_j(y,s))=s$, $c\le|\det D\Phi_j|\le C$ a.e., and with the images covering $\Omega_{r_0}$. Put $\rho_0:=r_0/2$. Since each $\Phi_j$ is bi-Lipschitz and has bounded image, each $V'_j$ is bounded, hence $0<|V'_j|<\infty$.

Fix $0<\rho<\rho_0$. First let $\varphi\in C_c^\infty(\Omega_\rho)$, extended by zero to $\Omega$. For a fixed chart and fixed $y\in V'_j$, the slice

$$
\psi_y(s):=\varphi(\Phi_j(y,s)),\qquad 0<s<r_0,
$$

is $C^1$ in $s$, because $s\mapsto\Phi_j(y,s)=\theta_j(y)+s\nu(\theta_j(y))$ is affine with a fixed direction. No joint $C^1$ regularity in $(y,s)$ is used. Its derivative is the continuous function

$$
\partial_s\psi_y(s)=\nabla\varphi(\Phi_j(y,s))\cdot \nu(\theta_j(y)).
$$

The support of $\varphi$ is compact in $\Omega_\rho$, hence there is $\varepsilon>0$ with $\varphi=0$ on $\{d_\Omega\ge\rho-\varepsilon\}$. Thus $\psi_y(\rho)=0$ for every $y$, and the one-dimensional fundamental theorem gives, for $0<s<\rho$,

$$
\psi_y(s)=-\int_s^\rho \partial_\sigma\psi_y(\sigma)\,d\sigma.
$$

Let $p'=p/(p-1)$ and

$$
B(y):=\int_0^\rho|\partial_\sigma\psi_y(\sigma)|^p\,d\sigma.
$$

Hölder's inequality on $(s,\rho)$ yields

$$
|\psi_y(s)|^r\le(\rho-s)^{r/p'}B(y)^{r/p}.
$$

After integration in $s$,

$$
\int_0^\rho|\psi_y(s)|^r\,ds
\le
\left(\int_0^\rho(\rho-\sigma)^{r/p'}\,d\sigma\right)B(y)^{r/p}
=
\frac{1}{r/p'+1}\rho^{r/p'+1}B(y)^{r/p}.
\tag{1}
$$

Since $1\le r\le p$, $q:=r/p\in(0,1]$. The map $t\mapsto t^q$ is concave on $[0,\infty)$, so Jensen's inequality on the finite-measure set $V'_j$ gives

$$
\int_{V'_j}B(y)^q\,dy
\le |V'_j|^{1-q}\left(\int_{V'_j}B(y)\,dy\right)^q.
\tag{2}
$$

Because $|\nu(\theta_j(y))|=1$,

$$
\int_{V'_j}B(y)\,dy
=
\int_{V'_j}\int_0^\rho
|\nabla\varphi(\Phi_j(y,\sigma))\cdot\nu(\theta_j(y))|^p\,d\sigma\,dy
\le
\int_{V'_j}\int_0^\rho
|\nabla\varphi(\Phi_j(y,\sigma))|^p\,d\sigma\,dy.
$$

By the bi-Lipschitz area formula and the lower Jacobian bound from F072,

$$
\int_{V'_j}\int_0^\rho|\nabla\varphi(\Phi_j(y,\sigma))|^p\,d\sigma\,dy
\le c^{-1}\int_{\Phi_j(V'_j\times(0,\rho))}|\nabla\varphi(x)|^p\,dx.
$$

Similarly, the upper Jacobian bound gives

$$
\int_{\Phi_j(V'_j\times(0,\rho))}|\varphi(x)|^r\,dx
\le C\int_{V'_j}\int_0^\rho|\psi_y(s)|^r\,ds\,dy.
$$

Combining this with (1) and (2), there is a constant $K_j$, depending only on $p,r,N,\Omega$, such that

$$
\int_{\Phi_j(V'_j\times(0,\rho))}|\varphi|^r\,dx
\le K_j\rho^{r/p'+1}
\left(\int_{\Phi_j(V'_j\times(0,\rho))}|\nabla\varphi|^p\,dx\right)^{r/p}.
\tag{3}
$$

The chart images cover $\Omega_\rho$. Let $M$ be their number and put

$$
A_j:=\int_{\Phi_j(V'_j\times(0,\rho))}|\nabla\varphi|^p\,dx,\qquad
S:=\sum_jA_j\le M\int_{\Omega_\rho}|\nabla\varphi|^p\,dx.
$$

Since $q=r/p\le1$, $A_j^q\le S^q$ when $S\ge0$. Summing (3) therefore gives

$$
\int_{\Omega_\rho}|\varphi|^r\,dx
\le
\left(\max_jK_j\right)\rho^{r/p'+1}\sum_jA_j^q
\le
C_{p,r,N,\Omega}\rho^{r/p'+1}
\left(\int_{\Omega_\rho}|\nabla\varphi|^p\,dx\right)^{r/p}.
$$

Taking $r$-th roots proves the estimate for $\varphi$.

Now let $G\subset\Omega_\rho$ be open and let $v\in W^{1,p}_0(G)$. Write $v$ also for its zero extension to $\Omega_\rho$. Choose $\varphi_n\in C_c^\infty(G)$ converging to $v$ in $W^{1,p}(G)$. The same sequence converges to the zero extension of $v$ in $W^{1,p}(\Omega_\rho)$. The estimate already proved, applied to $\varphi_n-\varphi_m$, shows that $(\varphi_n)$ is Cauchy in $L^r(\Omega_\rho)$. Its $L^r$-limit agrees a.e. with $v$, because a subsequence converges a.e. to $v$ from the $W^{1,p}$-convergence. Passing to the limit in the inequalities for $\varphi_n$ yields

$$
\|v\|_{L^r(G)}
\le C_{p,r,N,\Omega}\rho^{1/p'+1/r}
\left(\int_G|\nabla v|^p\,dx\right)^{1/p}.
$$

All constants are independent of $\rho$ for $0<\rho<\rho_0$, since the F072 charts and their Lebesgue/Jacobian data are fixed.

For the eigenvalue conclusion choose $r=p$. Then $1/p'+1/p=1$, so for every nonzero $v\in W^{1,p}_0(G)$,

$$
\|v\|_{L^p(G)}^p
\le C_{p,p,N,\Omega}^p\rho^p\int_G|\nabla v|^p\,dx.
$$

Hence each Rayleigh quotient is at least $C_{p,p,N,\Omega}^{-p}\rho^{-p}$. Taking the infimum over $v$ gives

$$
\lambda_1(G)\ge c_{\Omega,p}\rho^{-p},
\qquad c_{\Omega,p}:=C_{p,p,N,\Omega}^{-p}>0.
$$
<!-- hyra:end-body -->
