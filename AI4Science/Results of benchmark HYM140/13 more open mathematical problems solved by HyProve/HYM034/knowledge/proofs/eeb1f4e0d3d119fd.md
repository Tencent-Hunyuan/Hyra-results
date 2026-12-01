# Verified proof

[Back to knowledge](../../KNOWLEDGE.md#fact-eeb1f4e0d3d119fd)

<!-- hyra:body -->
Write $\mathbf i=\sqrt{-1}$ and put $d(z):=(z+1)/2$.

First note that the choices of $W,U$ in the statement are possible. Near $O_\alpha=(0,1/\alpha)$, define the displayed inverse branch of $H_\alpha$ by 

$$
H_\alpha^{-1}(S,R)=\left(Z+\left(\alpha(R-d(Z))\right)^{-1/\alpha},\\ R-d(Z)\right),\qquad Z=S-(\alpha R)^{-1/\alpha}.
$$

 At $(S,R)=O_\alpha$, $Z=-1$, $d(Z)=0$, and $R-d(Z)=1/\alpha>0$, so this formula is analytic near $O_\alpha$. Direct substitution shows it inverts the displayed $H_\alpha$ on a sufficiently small neighbourhood. Hence $H_\alpha$ is a local analytic diffeomorphism. Shrinking a first neighbourhood gives $\Theta(W-O_\alpha)\subset\Omega'$; then, since $V(O_\alpha)=H_\alpha(O_\alpha)=O_\alpha$, shrinking again gives an open $U$ with $O_\alpha\in U\subset W$, $V(U)\subset H_\alpha(W)$, and $U,V(U),H_\alpha(U)\subset\{r>0\}$.

With these choices, $\mathcal W=\Upsilon^{-1}(\Theta(W-O_\alpha))$ is open and $\Xi:\mathcal W\to W$ is an analytic diffeomorphism. Also $T=(H_\alpha|_W)^{-1}V$ maps $U$ diffeomorphically onto its open image in $W$. Hence $N=\Xi^{-1}T\Xi$ is a diffeomorphism from $\mathcal U=\Xi^{-1}(U)$ onto an open subset of $\mathcal W$.

We shall use $N(0)=0$. Indeed, at $O_\alpha$, $z=-1$, so 

$$
V(O_\alpha)=(0,1/\alpha)=O_\alpha,
$$

 and, because $d(-1)=0$ and $(\alpha/\alpha)^{-1/\alpha}=1$, 

$$
H_\alpha(O_\alpha)=(-1+1,1/\alpha)=O_\alpha.
$$

 Thus $T(O_\alpha)=O_\alpha$. Also $\Upsilon(0)=0$ and $\Theta^{-1}(0)=0$, so $\Xi(0)=O_\alpha$, and consequently $N(0)=\Xi^{-1}(O_\alpha)=0$.

Fix $k$. Since $R_k>0$, the formula 

$$
P_k(te^{\mathbf i\theta}):=tR_k(\theta)e^{\mathbf i\theta},\qquad 0\le t\le1,
$$

 gives a homeomorphism from the closed unit disc onto 

$$
D_k=\{tR_k(\theta)e^{\mathbf i\theta}:0\le t\le1,\ \theta\in S^1\}.
$$

 Its inverse is $\rho e^{\mathbf i\theta}\mapsto(\rho/R_k(\theta))e^{\mathbf i\theta}$ for $\rho>0$, and $0\mapsto0$. Hence $D_k$ is compact, 

$$
D_k^\circ=\{tR_k(\theta)e^{\mathbf i\theta}:0\le t<1\},\qquad \partial D_k=\Gamma_k,
$$

 and $0\in D_k^\circ$.

Let $E_k:=D_k^\circ$. Since $D_k\Subset\mathcal U$, $N$ is a homeomorphism on a neighbourhood of $D_k$. Continuity and compactness give 

$$
\overline{N(E_k)}=N(\overline{E_k})=N(D_k).
$$

 Since $N$ is injective and $D_k=E_k\sqcup\Gamma_k$, the assumption $N(\Gamma_k)=\Gamma_k$ gives 

$$
\partial N(E_k)=\overline{N(E_k)}\setminus N(E_k)=N(\Gamma_k)=\Gamma_k.
$$

 The set $N(E_k)$ is connected and open, is disjoint from $\Gamma_k$, and contains $N(0)=0\in D_k^\circ$. Therefore $N(E_k)\subset D_k^\circ$, the bounded component of $\mathbb R^2\setminus\Gamma_k$. It is also relatively closed in $D_k^\circ$: if $x_j=N(y_j)$, $y_j\in E_k$, and $x_j\to x\in D_k^\circ$, compactness of $D_k$ gives a subsequence $y_{j_\ell}\to y\in D_k$, and then $x=N(y)$; if $y\in\Gamma_k$, then $x\in N(\Gamma_k)=\Gamma_k$, contradiction, so $y\in E_k$ and $x\in N(E_k)$. Since $D_k^\circ$ is connected and $N(E_k)$ is nonempty, open and relatively closed in $D_k^\circ$, $N(E_k)=D_k^\circ$. Taking closures yields $N(D_k)=D_k$.

Now set $C_k:=\Xi(D_k)$. The same closure-boundary argument for the homeomorphism $\Xi$ gives $\operatorname{int}C_k=\Xi(D_k^\circ)$, hence $O_\alpha=\Xi(0)\in\operatorname{int}C_k$. Also $C_k\subset U$ because $D_k\subset\mathcal U$. Finally, 

$$
T(C_k)=T(\Xi(D_k))=\Xi(N(D_k))=\Xi(D_k)=C_k.
$$

It remains to prove convexity, regularity and normalized convergence. Put 

$$
\rho_k:=\sqrt{2J_k},\qquad u_k(\theta):=\frac{\Delta_k(\theta)}{J_k}.
$$

 By assumption $u_k\to0$ in $C^2(S^1)$. After increasing $k_0$ if necessary, $\sup|u_k|<1/2$. Then 

$$
z_k(\theta):=\frac{R_k(\theta)e^{\mathbf i\theta}}{\rho_k}=\sqrt{1+u_k(\theta)}e^{\mathbf i\theta}
$$

 converges in $C^2$ to $z_\infty(\theta):=e^{\mathbf i\theta}$.

Because $\Upsilon(\zeta)=\zeta+O(|\zeta|^2)$, the quotient 

$$
Q(\rho,w):=\frac{\Upsilon(\rho w)-\rho w}{\rho^2}\quad(\rho>0)
$$

 extends real-analytically to $\rho=0$ by $Q(0,w)=\frac12D^2\Upsilon(0)[w,w]$. Choose $\rho_*>0$ with $\overline{B}_{2\rho_*}(0)\subset\Omega$. For $0\le\rho\le\rho_*$ define 

$$
S_\rho(w):=\Theta^{-1}\left(w+\rho Q(\rho,w)\right),\qquad |w|\le2.
$$

 Then $S_{\rho_k}\to S_0=\Theta^{-1}$ in $C^2(|w|\le2)$. On $\rho_k^{-1}\mathcal W$, this formula is exactly the normalized map induced by $\Xi$; in particular, since $D_k\subset\mathcal U$, it maps $D_k/\rho_k$ homeomorphically onto 

$$
\widehat C_k:=\frac{C_k-O_\alpha}{\rho_k}.
$$

 Hence a boundary parametrization of $\widehat C_k$ is 

$$
\widehat\gamma_k(\theta):=S_{\rho_k}(z_k(\theta))=\frac{1}{\rho_k}\Theta^{-1}\Upsilon(R_k(\theta)e^{\mathbf i\theta}).
$$

 Therefore $\widehat\gamma_k\to\gamma_\infty$ in $C^2$, where $\gamma_\infty(\theta):=\Theta^{-1}(e^{\mathbf i\theta})$. The determinant of $\Theta$ is $(2/\gamma_0)(\gamma_0/2)=1$, so $\Theta^{-1}$ is orientation preserving. Thus $\gamma_\infty$ is a positively oriented parametrization of the boundary of the nondegenerate ellipse $E_\alpha:=\Theta^{-1}\{|\zeta|\le1\}$, and $E_\alpha$ is strictly convex.

For large $k$, $\widehat\gamma_k$ is a $C^2$ Jordan parametrization of $\partial\widehat C_k$: it is the composition of the boundary parametrization $z_k$ of $D_k/\rho_k$ with the injective normalized expression $S_{\rho_k}$ on $D_k/\rho_k$. Also $\widehat\gamma_k$ has rotation index $+1$. Indeed, $\widehat\gamma_k\to\gamma_\infty$ in $C^1$, so the unit tangent maps satisfy $\sup|T_k-T_\infty|<1$ for large $k$; the normalized linear homotopy $((1-s)T_\infty+sT_k)/|\cdot|$ avoids zero and preserves degree, while $T_\infty$ has degree $1$. Moreover $C^2$-convergence gives $\det(\widehat\gamma_k',\widehat\gamma_k'')>0$ for large $k$, because $\det(\gamma_\infty',\gamma_\infty'')=\det\Theta^{-1}>0$. Hence the signed curvature of $\widehat\gamma_k$ is everywhere positive.

We now use the following elementary criterion.

Claim. Let $\eta:S^1\to\mathbb R^2$ be a positively oriented $C^2$ Jordan parametrization of rotation index $+1$ whose signed curvature is everywhere positive. Let $D$ be the bounded component of $\mathbb R^2\setminus\eta(S^1)$. Then $\overline D$ is a compact convex $C^2$ body with no boundary line segment.

Proof of the claim. Reparametrize by arclength $s$, and write $T(s)=(\cos\varphi(s),\sin\varphi(s))$. Positive curvature gives $\varphi'(s)>0$, and rotation index $+1$ gives $\varphi(s+L)=\varphi(s)+2\pi$. Hence $\varphi$ is a $C^1$ diffeomorphism of the circle. Use $\varphi$ as parameter. Put $n(\varphi):=(\sin\varphi,-\cos\varphi)$; then $n'=T$ and $T'=-n$. Define $p(\varphi):=\langle\eta(\varphi),n(\varphi)\rangle$. Then $p\in C^2$, $p'=\langle\eta,T\rangle$, and $\eta=p n+p'T$. Differentiating gives $\eta_\varphi=(p+p'')T$, so $\rho:=p+p''=ds/d\varphi>0$.

Fix $\varphi_0$ and set $F(\varphi):=\langle\eta(\varphi),n(\varphi_0)\rangle-p(\varphi_0)$. On a lift $\varphi\in[\varphi_0,\varphi_0+2\pi]$, $F(\varphi_0)=F(\varphi_0+2\pi)=0$ and $F'(\varphi)=\rho(\varphi)\sin(\varphi_0-\varphi)$. Thus $F'<0$ on $(\varphi_0,\varphi_0+\pi)$, $F'>0$ on $(\varphi_0+\pi,\varphi_0+2\pi)$, and $F<0$ at all other points. Consequently $\eta(S^1)\subset H_{\varphi_0}:=\{x:\langle x,n(\varphi_0)\rangle\le p(\varphi_0)\}$, with equality on the curve only at $\varphi_0$.

Let $B:=\bigcap_{\varphi}H_{\varphi}$. Since $\eta(S^1)\subset H_{\varphi}$ and the opposite open half-plane is connected, unbounded and disjoint from the Jordan curve, the bounded Jordan component $D$ is contained in every $H_{\varphi}$. Hence $D\subset B$, so $B$ has nonempty interior. The constraints for $n(\varphi)$ and $-n(\varphi)=n(\varphi+\pi)$ bound coordinates in two orthogonal directions, so $B$ is compact.

If $x\in B$ and all inequalities are strict, compactness gives a negative maximum of $\varphi\mapsto\langle x,n(\varphi)\rangle-p(\varphi)$, so a small ball around $x$ lies in $B$. Therefore every boundary point of $B$ has an active constraint. We show that each active face meets $B$ in one point. Let $\varphi_0$ be fixed and let 

$$
x\in B\cap\{y:\langle y,n(\varphi_0)\rangle=p(\varphi_0)\}.
$$

 Write $x=p(\varphi_0)n(\varphi_0)+qT(\varphi_0)$. For $G(\varphi):=\langle x,n(\varphi)\rangle-p(\varphi)$, we have $G(\varphi_0)=0$ and $G'(\varphi_0)=q-p'(\varphi_0)$. If this derivative were nonzero, $G$ would be positive on one side of $\varphi_0$, contradicting $x\in B$. Thus $q=p'(\varphi_0)$, so $x=\eta(\varphi_0)$. Therefore 

$$
B\cap\partial H_{\varphi_0}=\{\eta(\varphi_0)\}.\tag{*}
$$

 It follows that $\partial B=\eta(S^1)$: boundary points have active constraints and $(*)$ applies, while every $\eta(\varphi_0)$ has its own active constraint and hence is not interior.

We already know $D\subset B$, and $B$ is closed, so $\overline D\subset B$. Conversely, suppose $x\in B\setminus\overline D$. Then $x\notin\eta(S^1)=\partial B$, so $x\in\operatorname{int}B$. Choose $y\in D$. Since $D\subset B$ and $D\cap\partial B=\varnothing$, also $y\in\operatorname{int}B$. The segment from $x$ to $y$ meets $\eta(S^1)$ at some point $z$. The interior of a convex set is convex: if $B_\epsilon(x),B_\epsilon(y)\subset B$, then for $z=(1-t)x+ty$ and $|w-z|<\epsilon$, $w=(1-t)(x+w-z)+t(y+w-z)\in B$. Hence $z\in\operatorname{int}B$, contradicting $z\in\partial B$. Thus $B\subset\overline D$, so $B=\overline D$.

Finally, a nontrivial boundary segment cannot occur. If a segment 

$$
a,b
$$

\\subset\\partial B\\ had $a\ne b$, choose $c$ in its relative interior and $\varphi_c$ with $c=\eta(\varphi_c)$. The supporting line $\partial H_{\varphi_c}$ contains $c$ and has $B$ on one side; since $a,b\in B$ are collinear with $c$, they must both lie on that same line. This contradicts $(*)$. The claim is proved.

Apply the claim to $\eta=\widehat\gamma_k$ for all sufficiently large $k$. The bounded component is precisely $\widehat C_k^\circ$, because $\widehat\gamma_k$ parametrizes $\partial\widehat C_k$ and $\widehat C_k$ is the homeomorphic image of the closed disc $D_k/\rho_k$. Hence $\widehat C_k$ is a compact convex $C^2$ body with no boundary line segment. A positive homothety preserves all these properties, so $C_k=O_\alpha+\rho_k\widehat C_k$ has the same properties. The displayed parametrizations $\widehat\gamma_k$ converge in $C^2$ to $\gamma_\infty$, a positively oriented boundary parametrization of the fixed nondegenerate ellipse $E_\alpha$. This proves all asserted conclusions for all sufficiently large $k$.
<!-- hyra:end-body -->
