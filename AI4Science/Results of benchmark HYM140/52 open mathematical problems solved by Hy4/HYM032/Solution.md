# HYM032 · Two directed X-rays with a source line disjoint from the body

*HY4*

## Problem

For a planar convex body $K$, meaning a compact convex subset of $\mathbb R^2$ with nonempty interior, and a point $p\in\mathbb R^2$, define its directed point X-ray by

$$
D_pK(u)=\int_0^\infty\mathbf1_K(p+tu)\,dt,
\qquad u\in S^1.
$$

This records the length of the intersection with each ray issuing from $p$, retaining the distinction between $u$ and $-u$.

Let $p_1,p_2$ be distinct points such that the entire line through them is disjoint from $K$. Is $K$ determined among planar convex bodies by $D_{p_1}K$ and $D_{p_2}K$? Explicitly, if another planar convex body $L$ satisfies

$$
D_{p_j}L(u)=D_{p_j}K(u)
\quad\text{for almost every }u\in S^1,\qquad j=1,2,
$$

must $L=K$?

## Answer: no

We give two different convex bodies with the same two directed X-rays. The constructions are very small $C^2$ ovals near $(0,1)$. The reason they can exist is that an area-preserving composition of the two natural one-source rearrangements can have small invariant KAM curves.

### 1. Two elementary reformulations

By a similarity of the plane, put

$$
p_1=(0,0),\qquad p_2=(1,0).
$$

We shall use the non-linear but very convenient coordinates

$$
\Psi(s,q)=(sq,q),\qquad q>0.
$$

Thus $\Psi^{-1}(x,y)=(x/y,y)$. For a set $A\subset\{q>0\}$, write

$$
A_s=\{q:(s,q)\in A\},
\qquad
\ell_A(s)=\operatorname{length}(A_s).
$$

If $u_s=(s,1)/\sqrt{1+s^2}$, then the ray from $p_1$ with direction $u_s$ meets $\Psi(s,q)$ at $t=q\sqrt{1+s^2}$; hence

$$
D_{p_1}\Psi(A)(u_s)=\sqrt{1+s^2}\,\ell_A(s). \tag{1.1}
$$

For the other source put

$$
z=\frac{x-1}{y}=s-\frac1q.
$$

If $v_z=(z,1)/\sqrt{1+z^2}$, then $p_2+t v_z=\Psi(s,q)$ with $t=q\sqrt{1+z^2}$. Therefore

$$
D_{p_2}\Psi(A)(v_z)=\sqrt{1+z^2}\,
\operatorname{length}\{q:(s,q)\in A,\ s-1/q=z\}. \tag{1.2}
$$

Now fix two smooth real functions $c,d$ and define

$$
V(s,q)=(s,q+c(s)),
$$

and, writing $z=s-1/q$,

$$
H(s,q)=\left(z+\frac1{q+d(z)},\,q+d(z)\right). \tag{1.3}
$$

On a small simply connected neighborhood where these expressions are defined, both maps have Jacobian $1$: the change $(s,q)\mapsto(z,q)$ has Jacobian $1$, and in those variables $H$ is the shear $(z,q)\mapsto(z,q+d(z))$. Thus these area-preserving maps are exact symplectic.

Equations (1.1)–(1.3) immediately imply:

> If $\widetilde K,\widetilde L$ have the same vertical $q$-sections up to translation, $\widetilde L=V(\widetilde K)$, then $D_{p_1}\Psi(\widetilde K)=D_{p_1}\Psi(\widetilde L)$.  
> If $\widetilde L=H(\widetilde K)$, their $q$-sections in $(z,q)$-coordinates are translates, so their second directed X-rays agree as well.

We choose once and for all

$$
c(s)=-s,\qquad d(z)=\frac12(z+1),\qquad O=(0,1). \tag{1.4}
$$

Then $V(O)=H(O)=O$. We will find a small oval $\widetilde K$ with

$$
T\widetilde K=\widetilde K,\qquad T:=H^{-1}V. \tag{1.5}
$$

Then

$$
V(\widetilde K)=H(\widetilde K). \tag{1.6}
$$

Setting

$$
K=\Psi(\widetilde K),\qquad L=\Psi(V\widetilde K)=\Psi(H\widetilde K)
$$

would give the desired equal X-rays. It remains to ensure that $K,L$ are convex and that $K\ne L$.

### 2. The elliptic fixed point and its twist

Write $s=u,\ q=1+v$, and $w=v-u$. In the remainder of this section $T$ denotes its local representative $\mathbf w\mapsto T(O+\mathbf w)-O$. From $V(u,1+v)=(u,1+w)$, formulas (1.3)–(1.4) give

$$
Q=w-\frac12\left(u+1-\frac1{1+w}\right),
$$

$$
T(u,v)=\left(
u-\frac1{1+w}+\frac1{1+Q},\ Q
\right). \tag{2.1}
$$

Taylor expansion gives

$$
DT(0)=
\begin{pmatrix}
1&1/2\\
-1&1/2
\end{pmatrix}. \tag{2.2}
$$

Its eigenvalues are

$$
\lambda=\frac{3+i\sqrt7}{4},\qquad
\mu=\bar\lambda=\frac{3-i\sqrt7}{4}. \tag{2.3}
$$

In particular $\det DT(0)=1$, $\operatorname{tr}DT(0)=3/2$, and $DT(0)$ is elliptic.

Since $\lambda$ has degree two, if it were a root of unity its order would have Euler totient at most $2$, so its order would be $1,2,3,4$, or $6$; the corresponding traces $2,-2,-1,0,1$ do not equal $3/2$. Thus

$$
\lambda^k\ne1\qquad(k\ge1). \tag{2.4}
$$

We now calculate the first Birkhoff invariant in a **symplectic** eigen-coordinate. Let $\gamma=7^{1/4}$ and define

$$
X=\gamma^{-1}2\left(u+\frac v4\right),\qquad
Y=\frac{\gamma}{2}v,\qquad
\zeta=X+iY. \tag{2.5}
$$

The linear change has determinant $1$, and it conjugates (2.2) to multiplication by $\mu$.

Let $F$ denote (2.1) in the $\zeta$-coordinate, and write its quadratic and cubic terms as $f_2+f_3$. Direct substitution of (2.5) into (2.1) gives

$$
\begin{aligned}
f_2={}&\frac{\gamma}{28}(7-5i\sqrt7)\zeta^2
-\frac{\gamma}{7}(7-i\sqrt7)\zeta\bar\zeta
+\frac{\gamma}{112}(63+11i\sqrt7)\bar\zeta^2,\\
f_3={}&\frac{31\sqrt7-3i}{56}\zeta^3
-\frac{11(5\sqrt7+17i)}{56}\zeta^2\bar\zeta
-\frac{25\sqrt7-229i}{56}\zeta\bar\zeta^2
+\frac{119\sqrt7-107i}{224}\bar\zeta^3.
\end{aligned} \tag{2.6}
$$

For a symplectic normalizer $\phi=I+h_2+O_3$, the quadratic homological equation for
$\phi^{-1}F\phi$ is

$$
Mh_2+f_2-h_2(M\zeta)=0,
$$

where $M\zeta=\mu\zeta$. Hence

$$
h_{jk}=\frac{f_{jk}}{\mu^j\bar\mu^k-\mu}.
$$

Using (2.6), its first component simplifies to

$$
h_2^\zeta=
\frac{2i\gamma\sqrt7}{7}\zeta^2
+\frac{4i\gamma\sqrt7}{7}\zeta\bar\zeta
+\frac{\gamma(7-37i\sqrt7)}{280}\bar\zeta^2. \tag{2.7}
$$

The second component is the complex conjugate. One checks

$$
\partial_\zeta h_2^\zeta+\partial_{\bar\zeta}h_2^{\bar\zeta}=0,
$$

so this is precisely the quadratic part of a Hamiltonian vector field. A time-one Hamiltonian flow with Hamiltonian of degree three has the same quadratic part. If $h_3$ denotes its cubic part, its contribution $Mh_3-h_3\circ M$ has zero coefficient at the resonant monomial $\zeta^2\bar\zeta$. Thus the resonant cubic coefficient of the symplectic Birkhoff normal form is

$$
\beta=f_{21}
+[\zeta^2\bar\zeta]\left(
\partial_\zeta f_2\,h_2^\zeta
+\partial_{\bar\zeta}f_2\,h_2^{\bar\zeta}\right). \tag{2.8}
$$

Here $[\zeta^2\bar\zeta]$ denotes coefficient extraction, and $f_{21}=[\zeta^2\bar\zeta]f_3$. Substitution of (2.6)–(2.7) gives the simple value

$$
\beta=\frac{81}{140}(\sqrt7+3i).
$$

Since $\mu=(3-i\sqrt7)/4$,

$$
\frac{\beta}{\mu}=\frac{81i}{35}. \tag{2.9}
$$

Consequently the first Birkhoff twist is

$$
\tau:=\Im(\beta/\mu)=\frac{81}{35}\ne0. \tag{2.10}
$$

By (2.4), no resonance occurs at any finite order. We use the following standard consequence of Birkhoff normal form and the quantitative Moser twist theorem.

#### KAM oval lemma

**Lemma 2.1.** Suppose an analytic area-preserving map $T$ has an elliptic fixed point $O$, all its multipliers are nonresonant at every finite order, and its first Birkhoff twist is nonzero. Suppose also that the rotation number of the linear part is Diophantine of finite exponent. Then there are $C^2$ $T$-invariant Jordan curves $\Gamma_n$ enclosing $O$, with $\Gamma_n\to\{O\}$, such that after suitable scalar rescaling about $O$ their boundary parametrizations converge in $C^2$ to an ellipse.

More precisely, in sufficiently high finite-order symplectic Birkhoff coordinates $\zeta$, the curves can be written

$$
r=r_n(1+o_{C^2}(1)),\qquad r_n\downarrow0. \tag{2.11}
$$

**References and justification.** Finite-order symplectic Birkhoff normalization is described in [Siburg, §3](https://ems.press/content/serial-article-files/42884). The invariant-curve result is Moser's theorem, J. Moser, “On invariant curves of area-preserving mappings of an annulus,” Nachr. Akad. Wiss. Göttingen Math.-Phys. Kl. II (1962), 1--20; see also [de la Llave, §§5–6](https://monoceros.physics.muni.cz/~jancely/NLF/Texty/KAM/Tutorial_on_KAM_theory.pdf) for quantitative estimates and finite-regularity KAM theorems. We use its standard quantitative $C^r$ formulation: for a uniformly Diophantine rotation number and a uniformly nondegenerate twist, a sufficiently $C^r$-small exact-symplectic perturbation has a $C^2$ graph, and its $C^2$-distance from the unperturbed circle is bounded by a fixed positive power of the $C^r$-perturbation.

Here is why it yields (2.11). Fix a large integer $m$. Let $\Theta$ be the linear map (2.5) from the $(u,v)$-coordinates to the $\zeta$-coordinate, and let $\chi=I+O(|\zeta|^2)$ be a local analytic symplectic change of coordinates putting $\Theta T\Theta^{-1}$ into Birkhoff normal form through the required finite order. Put $\Upsilon=\Theta^{-1}\chi$. Thus $D\Upsilon(0)=\Theta^{-1}$, and

$$
N:=\Upsilon^{-1}T\Upsilon
$$

has, in symplectic polar coordinates $\zeta=re^{i\theta}$, $J=r^2/2$, the form

$$
r'=r+O(r^{m+2}),\qquad
\theta'=\theta+\Omega(J)+O(r^m), \tag{2.12}
$$

where $\Omega$ is a polynomial and

$$
\Omega(J)=\omega_0+2\tau J+O(J^2),\qquad \omega_0=\arg\mu. \tag{2.13}
$$

Choose uniformly Diophantine frequencies $\omega_n\to\omega_0$ in the range of $\Omega$, and let $J_n$ satisfy $\Omega(J_n)=\omega_n$. Apply the quantitative theorem in the strip $|J-J_n|<h_n$, with $h_n=J_n^{3/2}$. Since the map is exact and $\partial J'/\partial J=1+o(1)$, it has locally a type-two generating function $S(\theta,J')=\theta J'+F(J')+\psi(\theta,J')$, where $F'=\Omega$ and $\psi$ is periodic in $\theta$. Outside a slightly larger strip, the map is extended to a fixed-width strip by cutting off $\psi$ in that generating function. After translating $J_n$ to the origin, the strip width and the unperturbed twist bounds can be taken independent of $n$. Since each differentiation in $J$ costs $J_n^{-1}$ and the cutoff costs $h_n^{-1}=J_n^{-3/2}$, choosing $m$ larger than the finite constants in the $C^r$ Moser theorem gives an invariant graph $J=J_n+\Delta_n(\theta)$ with

$$
\|\Delta_n\|_{C^2}=o(J_n^{3/2}).
$$

It lies in the uncut region, hence is invariant for $N$. Moreover

$$
\frac{\zeta}{r_n}
=\sqrt{1+\Delta_n/J_n}\,e^{i\theta}
=e^{i\theta}+o_{C^2}(1),
$$

which is (2.11). Since $\Upsilon(\zeta)=\Theta^{-1}\zeta+O(|\zeta|^2)$, pulling back gives the asserted $C^2$ convergence to an ellipse.

It remains to supply the uniformly Diophantine frequencies for our particular multiplier.

#### A supply of uniformly Diophantine frequencies

Let $\alpha=\arccos(3/4)\in(0,\pi)$, so $\arg\mu=-\alpha$, and put

$$
\xi=-\frac{\alpha}{2\pi}.
$$

We use Baker's theorem on linear forms in logarithms of algebraic numbers (see [Evertse, Theorem 5.2](https://pub.math.leidenuniv.nl/~evertsejh/dio14-5.pdf)): if algebraic $\alpha_1,\ldots,\alpha_s\ne0$ have fixed logarithms linearly independent over $\mathbb Q$, then a nonzero integral linear form $\sum b_j\log\alpha_j$ is bounded below by $C\max|b_j|^{-\kappa}$.

Apply it to

$$
\alpha_1=\mu,\qquad \alpha_2=-1,\qquad
\log\mu=-i\alpha,\quad \log(-1)=i\pi.
$$

The two logarithms are $\mathbb Q$-independent: a relation
$q\log\mu-2p\log(-1)=0$ would exponentiate to $\mu^q=1$, contrary to (2.4). If $|\xi-p/q|\ge1$, a polynomial lower bound is trivial. Otherwise $|p|=O(q)$, so Baker's bound $C_0\max(|q|,|p|,3)^{-\kappa_0}$ gives constants $C>0$ and $K\ge1$ such that

$$
\left|\xi-\frac pq\right|\ge Cq^{-K}
\qquad(p\in\mathbb Z,\ q\ge1). \tag{2.14}
$$

Pick an integer

$$
\nu>\max\{2,K^2+K\} \tag{2.15}
$$

and set

$$
\eta_k=\xi+\frac1k.
$$

These are irrational numbers decreasing to $\xi$ from the side required by $\tau>0$.

We claim they are Diophantine with uniform constants $\Gamma,\nu$. Fix $p/q$ in lowest terms.

If $q\le(Ck/2)^{1/K}$, then $Cq^{-K}\ge2/k$, and (2.14) gives

$$
\left|\eta_k-\frac pq\right|
\ge\left|\xi-\frac pq\right|-\frac1k
\ge\frac C2q^{-K}
\ge\frac C2q^{-\nu}.
$$

If $q>(Ck/2)^{1/K}$, set $P=kp-q$, $Q=kq$. Then

$$
\eta_k-\frac pq=\xi-\frac{P}{Q}.
$$

Thus (2.14) gives

$$
\left|\eta_k-\frac pq\right|
\ge Ck^{-K}q^{-K}.
$$

Because $q>(C/2)^{1/K}k^{1/K}$ and

$$
\frac{\nu-K}{K}>K
$$

by (2.15), for all sufficiently large $k$ this lower bound is at least $\frac C2q^{-\nu}$. Hence, after discarding finitely many $k$, there is a fixed $\Gamma>0$ such that

$$
\left|\eta_k-\frac pq\right|\ge\frac{\Gamma}{q^\nu}
\qquad\text{for every }p,q. \tag{2.16}
$$

Because $\Omega'(0)=2\tau>0$, for each such $k$ there is $J_k>0$ with

$$
\Omega(J_k)=2\pi\eta_k,\qquad J_k\downarrow0.
$$

This supplies the frequencies required in Lemma 2.1. For negative twist, the same argument uses $\xi-1/k$. All hypotheses of Baker's theorem and the $C^r$ Moser theorem have now been checked explicitly.

### 3. Passing from invariant curves to convex bodies

Let $\Gamma_k$ denote the invariant curves in the Birkhoff coordinate provided by Lemma 2.1, and let $C_k$ be the closures of their bounded interiors. Since $N$ fixes the origin and preserves $\Gamma_k$, it preserves $C_k$. Recall that $\Upsilon$ maps the Birkhoff coordinate to the local $(u,v)$-coordinate centered at $O$. Thus set

$$
\widetilde K_k=O+\Upsilon(C_k)
$$

as a subset of $(s,q)$-coordinates. By $N(C_k)=C_k$ and the defining conjugacy, $T\widetilde K_k=\widetilde K_k$ for the map $T$ in (1.5). Since $D\Upsilon(0)=\Theta^{-1}$, equation (2.11) implies that the normalized sets

$$
\widehat C_k:=\frac{\widetilde K_k-O}{r_k}
$$

have $C^2$ boundaries converging to the boundary of the fixed ellipse

$$
E=\Theta^{-1}\{|\zeta|\le1\}.
$$

In particular $\widehat C_k$ is strictly convex with a uniform positive lower curvature bound for large $k$.

For $\rho=r_k$, move back to ordinary coordinates:

$$
\Psi(O+\rho(S,Q))
=(0,1)+\rho\,G_\rho^0(S,Q),
\qquad
G_\rho^0(S,Q)=(S+\rho SQ,Q).
$$

For the other two images,

$$
V(O+\rho(S,Q))=O+\rho(S,Q-S),
$$

so

$$
\Psi(V(O+\rho(S,Q)))
=(0,1)+\rho\,G_\rho^V(S,Q),
\qquad
G_\rho^V(S,Q)=G_\rho^0(S,Q-S).
$$

Also, from $d(z)=\frac12(z+1)$,

$$
\Psi(H(O+\rho(S,Q)))
=(0,1)+\rho\,G_\rho^H(S,Q),
$$

where $G_\rho^H$ is analytic near $(0,0)$ and

$$
DG_\rho^H(0)=
\begin{pmatrix}
1/2&-1/2\\
1/2&3/2
\end{pmatrix}
$$

for every $\rho$. Thus, on a fixed bounded neighborhood,

$$
G_\rho^0\to I,\qquad
G_\rho^V\to A_V:=
\begin{pmatrix}
1&0\\
-1&1
\end{pmatrix},\qquad
G_\rho^H\to A_H:=
\begin{pmatrix}
1/2&-1/2\\
1/2&3/2
\end{pmatrix}
$$

in $C^2$ as $\rho\downarrow0$. All three limiting maps are invertible.

The limiting curves are invertible linear images of an ellipse and therefore have strictly positive curvature. Positive curvature is stable under $C^2$ convergence of regular parametrized curves. Hence, for all sufficiently large $k$, the three curves

$$
G_\rho^0(\partial\widehat C_k),\qquad
G_\rho^V(\partial\widehat C_k),\qquad
G_\rho^H(\partial\widehat C_k)
$$

are strictly convex, positively oriented $C^2$ ovals. Rescaling and translating preserves convexity, so

$$
K_k:=\Psi(\widetilde K_k),\qquad
L_k:=\Psi(V\widetilde K_k)=\Psi(H\widetilde K_k)
$$

are planar convex bodies.

Also $y>1/2$ on both $K_k$ and $L_k$ for large $k$, so the line through $p_1,p_2$, namely $y=0$, is disjoint from both bodies.

Fix one such $k$, and write $\widetilde K=\widetilde K_k$, $K=K_k$, $L=L_k$.

For directions with nonpositive second coordinate, all relevant rays miss both bodies, so both directed X-rays vanish. For $u_y>0$, formula (1.1) and the vertical shear $V$ show

$$
D_{p_1}K(u)=D_{p_1}L(u).
$$

For the second source, formula (1.2) and the shear $H$ in $(z,q)$-coordinates show

$$
D_{p_2}K(u)=D_{p_2}L(u).
$$

These equalities hold for every $u$, not merely almost everywhere.

Finally $K\ne L$. Indeed, equality would imply $\widetilde K=V\widetilde K$ because $\Psi$ is injective. Choose a small $s\ne0$ for which the vertical section

$$
I_s=\{q:(s,q)\in\widetilde K\}
$$

is a nonempty bounded interval. On that section $V$ acts as $q\mapsto q-s$. Thus equality of the sets would force $I_s=I_s-s$, impossible for a nonempty bounded interval when $s\ne0$.

Therefore $K$ and $L$ are distinct convex bodies with the same two directed point X-rays. The answer to the question is **no**. ∎

## Source

Richard J. Gardner, *Geometric Tomography*, **second edition**, Encyclopedia of Mathematics and its Applications **58**, Cambridge University Press, **2006**, Chapter 5, “Point X-rays,” **Problem 5.1, p. 225**, referring to Theorem 5.3.15 and Note 5.2. Directed X-rays are defined in Definition 5.1.1, p. 195; determination by point X-rays is defined in Definition 5.1.6, p. 200. ISBN: **978-0-521-86680-4**.

[Publisher's book page](https://www.cambridge.org/9780521866804)
