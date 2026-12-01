# Verified proof

[Back to knowledge](../../KNOWLEDGE.md#fact-cde5f92ffa8cf606)

<!-- hyra:body -->
Proof. Fix an arbitrary exponent $\alpha>0$ and assume all displayed hypotheses.

First check the hypotheses of F024 (`abfd66ec6407df5b`) for the local map $T$. Since $\alpha r_0=1$, we have $g_\alpha(r_0)=1$. At $O_\alpha=(0,r_0)$,

$$
V(O_\alpha)=(0,r_0+c(0))=O_\alpha .
$$

Also $z=s-g_\alpha(r)=-1$ at $O_\alpha$; hence, using $d(-1)=0$,

$$
H(O_\alpha)=\bigl(-1+g_\alpha(r_0+d(-1)),\,r_0+d(-1)\bigr)
=\bigl(-1+g_\alpha(r_0),r_0\bigr)=O_\alpha .
$$

Thus $T(O_\alpha)=O_\alpha$. The map $V(s,r)=(s,r+c(s))$ is a real-analytic diffeomorphism onto its image, with analytic inverse $(s,r)\mapsto(s,r-c(s))$ wherever defined. By hypothesis $H|_W$ is a real-analytic diffeomorphism onto $H(W)$ and $V(U)\subset H(W)$. Consequently $T=(H|_W)^{-1}\circ V$ is an analytic diffeomorphism from $U$ onto the open set $H^{-1}(V(U))$. The finite-order hypothesis stated above is exactly F024's finite-order hypothesis with $D=U$, $O=O_\alpha$, and $W=Y$. F024 therefore yields an open neighbourhood $U_*\subset Y$, with $O_\alpha\in U_*\subset U$, $T(U_*)=U_*$, and $T^m=\mathrm{id}$ on $U_*$, and a number $\varrho_0>0$ such that for every $0<\varrho<\varrho_0$ there is a compact convex set $C_\varrho\subset U_*$ with nonempty interior and $C^2$ boundary satisfying $O_\alpha\in\operatorname{int}C_\varrho$, $T(C_\varrho)=C_\varrho$, and positive boundary curvature. F024 also gives $C^2$ convergence of radial boundary parametrizations after rescaling.

Let $A:=DT(O_\alpha)$ and

$$
E:=\left\{y\in\mathbb R^2:\sum_{j=0}^{m-1}|A^jy|^2\le1\right\}.
$$

Set

$$
B:=\sum_{j=0}^{m-1}(A^j)^{\mathsf T}A^j .
$$

The matrix $B$ is symmetric. For $y\ne0$,

$$
y^{\mathsf T}By=\sum_{j=0}^{m-1}|A^jy|^2\ge |y|^2>0,
$$

because the $j=0$ term is $|y|^2$. Hence $B$ is positive definite, so $E=\{y:y^{\mathsf T}By\le1\}$ is a nonsingular linear image of the closed unit disk. In particular $E$ is a strictly convex ellipse with $0\in\operatorname{int}E$ and analytic boundary. F024 states that, for every sequence $\varrho_k\downarrow0$ with $\varrho_k<\varrho_0$, its radial $C^2$ parametrizations $\gamma_k:S^1\to\partial(\varrho_k^{-1}(C_{\varrho_k}-O_\alpha))$ converge in $C^2$ to a positively oriented $C^2$ parametrization $\gamma$ of $\partial E$. Choose $\lambda_k:=\varrho_0/(k+1)$; then $0<\lambda_k<\varrho_0$ and $\lambda_k\downarrow0$. Write $C_k:=C_{\lambda_k}$ and let $\gamma_k$ be the corresponding radial parametrizations. Since these radial parametrizations have the form $\gamma_k(\theta)=b_k(\theta)(\cos\theta,\sin\theta)$ with $b_k>0$, their derivatives satisfy

$$
|\gamma_k'(\theta)|^2=b_k(\theta)^2+b_k'(\theta)^2>0.
$$

The $C^2$ limit $\gamma$ has the same radial form $\gamma(\theta)=b(\theta)(\cos\theta,\sin\theta)$ with $b>0$ on $\partial E$, so $\gamma'\ne0$ everywhere. Thus F039's oval package hypotheses hold with $\lambda_k$, $C_k$, and $\gamma_k$.

Apply F039 (`e6807177684b6d94`) with $\lambda_k$, $C_k$, $\gamma_k$, and the ellipse $E$. It gives an integer $k_0$ such that for every $k\ge k_0$ the planar sets

$$
K_{2,k}:=\Phi_\alpha(C_k),\qquad L_{2,k}:=\Phi_\alpha(V(C_k))
$$

are distinct convex bodies with nonempty interior and $C^2$ boundary, contained in $\{y>1/2\}$, with $L_{2,k}=\Phi_\alpha(H(C_k))$, and with

$$
\rho_{\alpha,K_{2,k}-q_j}(v)=\rho_{\alpha,L_{2,k}-q_j}(v)
\quad\text{for every }v\in S^1,\ j=1,2,
$$

where $q_1=(0,0)$ and $q_2=(1,0)$. Choose one integer $k_*\ge\max\{k_0,1\}$ and abbreviate

$$
K_2:=K_{2,k_*},\qquad L_2:=L_{2,k_*}.
$$

Then $K_2\ne L_2$, $K_2\cup L_2\subset\{y>1/2\}\subset\{y>0\}$, and the two-source $\alpha$-chord data agree at $q_1,q_2$ for every planar direction, hence almost everywhere.

Now fix an arbitrary integer $n\ge2$ and arbitrary distinct points $P_1,P_2\in\mathbb R^n$. Put $m_n:=n-2$. Apply F003 (`b162895971f06408`) with $i=\alpha$, $m=m_n$, and $R=1$. Its hypotheses are satisfied by the preceding paragraph: the planar bodies are distinct, lie in $\{y>0\}$, and have equal $\alpha$-chord data almost everywhere at the standard planar sources. Let $Q_1:=0\in\mathbb R^n$ and $Q_2:=e_1\in\mathbb R^n$ be the standard source pair in F003's coordinates; when $n=2$, the case $m_n=0$ expressly allowed in F003 leaves the planar bodies unchanged. F003 yields convex bodies

$$
K^0:=(K_2)^{[1]},\qquad L^0:=(L_2)^{[1]}
$$

in $\mathbb R^n$ with $K^0\ne L^0$ and

$$
\rho_{\alpha,K^0-Q_j}(u)=\rho_{\alpha,L^0-Q_j}(u)
\quad\text{for spherical almost every }u\in S^{n-1},\ j=1,2.
$$

Finally apply F015 (`cddecc07b45048e8`) in dimension $n$. Because $Q_1\ne Q_2$ and $P_1\ne P_2$, F015 supplies a similarity $F(x)=aRx+b$ with $a>0$, $R$ orthogonal, and $F(Q_j)=P_j$. It also gives that $F(K^0)$ and $F(L^0)$ are convex bodies, that they remain distinct, and that

$$
\rho_{\alpha,F(K^0)-P_j}=\rho_{\alpha,F(L^0)-P_j}
\quad\text{almost everywhere on }S^{n-1},\ j=1,2.
$$

Set $K:=F(K^0)$ and $L:=F(L^0)$. Since $n$ and $P_1,P_2$ were arbitrary, this proves the conclusion for the fixed exponent $\alpha$ under the fixed-exponent hypotheses. The argument was written for an arbitrary $\alpha>0$; therefore the implication is available for every choice of exponent. If the displayed hypotheses are supplied for every $\alpha>0$, applying the implication at each exponent yields the conclusion for every $\alpha>0$, every $n\ge2$, and every prescribed distinct source pair. For a single fixed exponent, the conclusion above is asserted only for that same exponent.
<!-- hyra:end-body -->
