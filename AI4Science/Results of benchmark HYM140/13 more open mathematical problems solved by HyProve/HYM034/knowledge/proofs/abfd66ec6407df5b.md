# Verified proof

[Back to knowledge](../../KNOWLEDGE.md#fact-abfd66ec6407df5b)

<!-- hyra:body -->
Translate the coordinates so that $O=0$. This does not change any claim after translating back at the end.

Choose an open ball $B_\varepsilon(0)\subset W$. Define

$$
U_0:=\bigcap_{j=0}^{m-1}T^j(B_\varepsilon(0)).
$$

Each $T^j(B_\varepsilon(0))$ is open and contains $0$, because $T$ is a diffeomorphism from $D$ onto its image and every iterate is defined on $B_\varepsilon(0)$. Also $T^m(B_\varepsilon(0))=B_\varepsilon(0)$. Since $T$ is injective on $D$,

$$
T(U_0)=\bigcap_{j=0}^{m-1}T^{j+1}(B_\varepsilon(0))
=\bigcap_{j=1}^{m}T^j(B_\varepsilon(0))
=\bigcap_{j=0}^{m-1}T^j(B_\varepsilon(0))=U_0.
$$

Thus $T|_{U_0}:U_0\to U_0$ is a $C^2$ diffeomorphism and $T^m=\mathrm{id}$ on $U_0$.

For $x\in U_0$, set

$$
F(x):=\sum_{j=0}^{m-1}|T^j(x)|^2,\qquad
A:=DT(0),\qquad
Q(x):=\sum_{j=0}^{m-1}|A^j x|^2 .
$$

Then $F\in C^2(U_0)$, $F\ge |x|^2$, and

$$
F(Tx)=\sum_{j=0}^{m-1}|T^{j+1}x|^2
=\sum_{j=1}^{m}|T^jx|^2=F(x).
\tag{1}
$$

For every $j$, $DT^j(0)=A^j$. Since $T^j\in C^2$,

$$
|T^j(x)|^2=|A^j x|^2+R_j(x),
$$

where $R_j\in C^2$, $R_j(0)=0$, $DR_j(0)=0$, and $D^2R_j(0)=0$. Summing in $j$, write $F=Q+R$ with $R\in C^2$,

$$
R(x)=o(|x|^2),\quad DR(x)=o(|x|),\quad D^2R(x)\to0
\tag{2}
$$

as $x\to0$. The quadratic form $Q(x)=x^T Mx$, with $M=\sum_{j=0}^{m-1}(A^j)^TA^j$, is positive definite. Hence $D^2F(0)=2M$ is positive definite. Choose $r>0$ so small that $\overline B_r(0)\subset U_0$ and $D^2F(x)\succeq \lambda I$ on $\overline B_r(0)$ for some $\lambda>0$. Then, for $x\in \overline B_r(0)$,

$$
\langle \nabla F(x),x\rangle
=\int_0^1 x^TD^2F(tx)x\,dt\ge \lambda |x|^2.
\tag{3}
$$

In particular $\nabla F(x)\ne0$ for $0<|x|\le r$, and $F$ is strictly convex on $\overline B_r(0)$.

We next choose the final radius. Let

$$
q(\theta):=Q(e_\theta),\qquad e_\theta=(\cos\theta,\sin\theta),
$$

and let $q_{\min},q_{\max}>0$ be its minimum and maximum over $\theta$. Set

$$
a_-:=\frac1{2\sqrt{q_{\max}}},\qquad
a_+:=\frac2{\sqrt{q_{\min}}},\qquad
R:=a_++2 .
$$

Then the boundary of

$$
E:=\{y:Q(y)\le1\}
$$

has radial function

$$
a_0(\theta):=q(\theta)^{-1/2}\in(a_-,a_+).
$$

For $\rho>0$ define $F_\rho(y):=\rho^{-2}F(\rho y)$ whenever $\rho y\in U_0$. For fixed $R$ this is defined on $\overline B_R(0)$ when $\rho R<r$. From (2),

$$
F_\rho\to Q\quad\text{in }C^2(\overline B_R(0))
\tag{4}
$$

as $\rho\to0$: the zeroth-, first-, and second-derivative statements follow respectively from $R(x)=o(|x|^2)$, $DR(x)=o(|x|)$, and $D^2R(x)\to0$.

Write

$$
h_\rho(\theta,a):=F_\rho(ae_\theta),\qquad
h_0(\theta,a):=Q(ae_\theta)=a^2q(\theta).
$$

On $a\in[a_-,a_+]$, $\partial_a h_0=2aq(\theta)\ge c:=2a_-q_{\min}>0$. Also $h_0\le1/4$ on $0\le a\le a_-$, while $h_0\ge4$ on $a_+\le a\le R$. By the $C^2$-convergence (4), after decreasing $r$ is not needed and choosing $\rho_0>0$ small enough, we may require for every $0<\rho<\rho_0$:

$$
\rho_0R<r,
\tag{5}
$$


$$
\sup_{\overline B_R(0)}|F_\rho-Q|<\frac14,
\tag{6}
$$

and

$$
\sup_{\theta\in S^1,\ a\in[a_-,a_+]}
|\partial_a h_\rho-\partial_a h_0|<\frac c2 .
\tag{7}
$$

Condition (5) will be imposed by taking $\rho_0<r/R$. Then, for $0<\rho<\rho_0$, $h_\rho<1$ on $0\le a\le a_-$, $h_\rho>1$ for $a_+\le a\le R$, and $\partial_a h_\rho>c/2>0$ on $[a_-,a_+]$. Hence for each $\theta$ there is a unique $a_\rho(\theta)\in(a_-,a_+)$ with $h_\rho(\theta,a_\rho(\theta))=1$, and the implicit function theorem gives $a_\rho\in C^2(S^1)$.

Now define

$$
C_\rho:=\{x\in U_0:F(x)\le\rho^2\},\qquad 0<\rho<\rho_0 .
$$

Since $F\ge|x|^2$, $C_\rho\subset\overline B_\rho(0)\subset B_r(0)\subset U_0$; hence $C_\rho$ is compact. Also $F(0)=0<\rho^2$, and by continuity $0\in\operatorname{int}C_\rho$. If $F(x)=\rho^2$, then $x\ne0$ and $|x|\le\rho<r$, so $\nabla F(x)\ne0$ by (3). Therefore $\partial C_\rho=\{F=\rho^2\}$ is a $C^2$ embedded Jordan curve. If $x,y\in C_\rho$, then $x,y\in\overline B_\rho(0)\subset B_r(0)$; convexity of $F$ on $B_r(0)$ gives $F(tx+(1-t)y)\le\rho^2$ for $0\le t\le1$. Thus $C_\rho$ is convex. Differentiating twice along a unit-speed positively oriented boundary parametrization of $\{F=\rho^2\}$ also gives curvature $\tau^TD^2F\tau/|\nabla F|>0$, so $C_\rho$ is a $C^2$ oval. If $T$ is analytic, then $F$ and $h_\rho$ are analytic; the analytic implicit function theorem applied to $h_\rho$ gives analytic $a_\rho$, hence analytic boundary.

We prove invariance. Let $x\in C_\rho$. Since $T(U_0)=U_0$, $Tx\in U_0$, and by (1), $F(Tx)=F(x)\le\rho^2$; hence $Tx\in C_\rho$. Conversely, if $y\in C_\rho$, put $x:=T^{m-1}y\in U_0$. Then $Tx=y$, and (1) gives $F(x)=F(Tx)=F(y)\le\rho^2$; hence $y\in T(C_\rho)$. Thus $T(C_\rho)=C_\rho$.

It remains to prove normalized convergence. For $0<\rho<\rho_0$,

$$
\widehat C_\rho:=\rho^{-1}C_\rho
=\{y\in B_R(0):F_\rho(y)\le1\},
$$

again because $F_\rho(y)\ge|y|^2$. The preceding radial analysis gives

$$
\partial\widehat C_\rho=\{a_\rho(\theta)e_\theta:\theta\in S^1\}.
$$

Let $a_\rho$ be as above and let $a_0(\theta)=q(\theta)^{-1/2}$. From $\partial_a h_\rho\ge c/2$ and $h_\rho(\theta,a_0(\theta))\to h_0(\theta,a_0(\theta))=1$ uniformly,

$$
|a_\rho(\theta)-a_0(\theta)|
\le \frac2c\,|h_\rho(\theta,a_\rho(\theta))-h_\rho(\theta,a_0(\theta))|
=\frac2c\,|1-h_\rho(\theta,a_0(\theta))|\to0
\tag{8}
$$

uniformly in $\theta$. Differentiating $h_\rho(\theta,a_\rho(\theta))=1$ gives

$$
a_\rho'=-\frac{\partial_\theta h_\rho}{\partial_a h_\rho}
\tag{9}
$$

and the same identity with $\rho=0$. By (4), $h_\rho\to h_0$ in $C^2$ on $S^1\times[a_-,a_+]$; using (8), the right side of (9) and its denominator converge uniformly to the corresponding quantities for $a_0$, so $a_\rho'\to a_0'$ uniformly. Differentiating once more,

$$
a_\rho''=
-\frac{
\partial_{\theta\theta}h_\rho
+2\partial_{\theta a}h_\rho\,a_\rho'
+\partial_{aa}h_\rho\,(a_\rho')^2
}{\partial_a h_\rho},
$$

with all derivatives evaluated at $(\theta,a_\rho(\theta))$, and similarly for $a_0$. The $C^2$-convergence of $h_\rho$, the uniform convergence $a_\rho\to a_0$, and the already proved $a_\rho'\to a_0'$ imply $a_\rho''\to a_0''$ uniformly. Thus $a_\rho\to a_0$ in $C^2(S^1)$.

Therefore the positively oriented parametrizations

$$
\gamma_\rho(\theta):=a_\rho(\theta)e_\theta
$$

of $\partial\widehat C_\rho$ converge in $C^2$ to

$$
\gamma_0(\theta):=a_0(\theta)e_\theta,
$$

which parametrizes $\partial E$. For any sequence $\rho_k\downarrow0$, $\rho_k<\rho_0$ for all sufficiently large $k$; deleting finitely many terms and relabelling gives the claimed sequence convergence. Translating back by $O$ and replacing $x$ by $x-O$ in the last displays yields the statement.
<!-- hyra:end-body -->
