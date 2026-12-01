# Verified proof

[Back to knowledge](../../KNOWLEDGE.md#fact-fe4509f87f9afcea)

<!-- hyra:body -->
We first justify the objects used in the hypothesis. F009 gives $0<u,v<1$, $u_N,v_N<0$, the vertical limits, and the $C^1$ level graphs for every $t>0$. By F019 there is a constant $C_1$ such that

$$
|\nabla u(t,x)|+|\nabla v(t,x)|\le C_1\qquad(t\ge1). \tag{1}
$$

We also need bounded second spatial derivatives of $v$ after a fixed positive time. Let $M:=\sup_{[0,1]}|f'|$. For $t\ge3$, the restart identity for the mild equation gives

$$
v(t)=S(1)v(t-1)+\int_0^1S(r)f(v(t-r))\,dr .
$$

The term $D_{ij}S(1)v(t-1)$ is bounded because $\|D_{ij}S(1)\|_{L^\infty\to L^\infty}<\infty$. For $0<r\le1$, $t-r\ge2$, so $f(v(t-r))\in C^1$ and

$$
\partial_j f(v(t-r))=f'(v(t-r))v_j(t-r),\qquad
\|\partial_j f(v(t-r))\|_\infty\le MC_1
$$

by (1). Using $S(r)=S(r/2)S(r/2)$ and moving one derivative to the first semigroup factor,

$$
D_{ij}S(r)f(v(t-r))
=\partial_iS(r/2)\,S(r/2)\,\partial_j f(v(t-r)).
$$

Since $\|\partial_iS(r/2)\|_{L^\infty\to L^\infty}\le Cr^{-1/2}$ and $\|S(r/2)\|_{L^\infty\to L^\infty}\le1$,

$$
\|D_{ij}S(r)f(v(t-r))\|_\infty\le C r^{-1/2}.
$$

The right side is integrable on $(0,1)$, so $D_{ij}v(t)$ is bounded and continuous for $t\ge3$. Thus $Q_i^\eta$ is well-defined and continuous on the sets appearing in the hypothesis. The same argument applies to $u$, although only $v$ is needed for $Q_i^\eta$.

Next, since $\eta-A\le\gamma\le\eta+A$ pointwise, F009 comparison and the vertical-shift identity give

$$
u^{\eta-A}(t,x',z)=v(t,x',z+A)\le u(t,x',z)\le v(t,x',z-A)=u^{\eta+A}(t,x',z).
$$

Because $v(t,x',\cdot)$ is strictly decreasing, this implies

$$
|X^\gamma_\lambda(t,x')-X^\eta_\lambda(t,x')|\le A \tag{2}
$$

for every $t>0$, $x'$, and $\lambda\in(0,1)$.

Fix $R>0$, $\lambda_0\in(0,1)$, and $i<N$. For $t\ge3$, $|x'|\le R$, and $0<\lambda\le\lambda_0$, set

$$
z:=X^\gamma_\lambda(t,x'),\qquad y:=X^\eta_\lambda(t,x').
$$

By (2), $(x',z,y)\in\mathcal P_R^{\lambda_0}(t)$, and also $(x',z,z)\in\mathcal P_R^{\lambda_0}(t)$. Let

$$
p_{\min}:=\min_{s\in[\min(y,z),\max(y,z)]}p(t,x',s),\qquad p_z:=p(t,x',z).
$$

F009 gives $p_{\min},p_z>0$. For $(x',z,z)$, the assumed limiting quantity tends to zero uniformly, so for all large $t$, uniformly in $x'$ and $\lambda$,

$$
|\partial_Nh(t,x',z)|\le \frac12 p_z. \tag{3}
$$

By the level-slope formula in F009,

$$
\partial_iX^\gamma_\lambda(t,x')=-\frac{u_i}{u_N}(t,x',z),\qquad
\partial_iX^\eta_\lambda(t,x')=-\frac{v_i}{v_N}(t,x',y).
$$

Hence

$$
\left|\partial_iX^\gamma_\lambda-\partial_iX^\eta_\lambda\right|
\le
\left|\frac{u_i}{u_N}(z)-\frac{v_i}{v_N}(z)\right|
+
\left|\frac{v_i}{v_N}(z)-\frac{v_i}{v_N}(y)\right|. \tag{4}
$$

For the same-height term, write $u_i=v_i+h_i$, $u_N=v_N+h_N$, and $v_N=-p$. For large $t$, (3) gives $|u_N|\ge p_z/2$ at $z$. Therefore

$$
\left|\frac{u_i}{u_N}(z)-\frac{v_i}{v_N}(z)\right|
=
\left|\frac{h_i v_N-v_i h_N}{u_Nv_N}\right|_{z}
\le
2\left(
\frac{|h_i(z)|}{p_z}
+
\frac{|v_i(z)|\,|h_N(z)|}{p_z^2}
\right). \tag{5}
$$

The two terms on the right are bounded by the assumed supremum with $(x',z,z)\in\mathcal P_R^{\lambda_0}(t)$, so they tend to zero uniformly.

For the vertical term, $Q_i^\eta=\partial_N(v_i/v_N)$ is continuous, and

$$
\left|\frac{v_i}{v_N}(z)-\frac{v_i}{v_N}(y)\right|
\le |z-y|\sup_{s\in[\min(y,z),\max(y,z)]}|Q_i^\eta(t,x',s)|. \tag{6}
$$

Because $u(z)=\lambda=v(y)$,

$$
h(z)=u(z)-v(z)=v(y)-v(z).
$$

Since $\partial_Nv=-p$,

$$
|v(y)-v(z)|=\left|\int_y^z p(t,x',s)\,ds\right|\ge p_{\min}|y-z|.
$$

Thus

$$
|z-y|\le \frac{|h(z)|}{p_{\min}}. 
$$

Combining this with (6),

$$
\left|\frac{v_i}{v_N}(z)-\frac{v_i}{v_N}(y)\right|
\le
\frac{|h(z)|}{p_{\min}}
\sup_{s\in[\min(y,z),\max(y,z)]}|Q_i^\eta(t,x',s)|.
$$

This is bounded by the assumed supremum with $(x',z,y)\in\mathcal P_R^{\lambda_0}(t)$, so it tends to zero uniformly. The same-point term (5) also tends to zero uniformly. By (4), each transverse partial derivative difference tends to zero uniformly over $|x'|\le R$ and $0<\lambda\le\lambda_0$. Taking the finite maximum over $i=1,\dots,N-1$ proves the stated limit for $|\nabla_{x'}(\cdot)|$.
<!-- hyra:end-body -->
