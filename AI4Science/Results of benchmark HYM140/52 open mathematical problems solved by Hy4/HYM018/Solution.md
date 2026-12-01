# HYM018 · Direction-independent lens perimeter in a normed plane

*HY4*

## Problem

Let $M\subset\mathbb R^2$ be an origin-symmetric convex disk with nonempty interior, and let $\|\cdot\|_M$ be the norm whose unit ball is $M$. For $p,q\in\mathbb R^2$ satisfying $\|p-q\|_M=1$, define

$$
L_M(p,q)=\frac12\operatorname{perim}_M\bigl((p+M)\cap(q+M)\bigr),
$$

where $\operatorname{perim}_M$ is the length of the boundary measured in the norm $\|\cdot\|_M$.

Classify the disks $M$ for which $L_M(p,q)$ is independent of the choice of $p,q$ subject to $\|p-q\|_M=1$. Is this property equivalent to the existence of an invertible affine image of $M$ with sixfold rotational symmetry, that is, invariant under rotation through $\pi/3$ about its center?

## Solution

We prove that the required disks are exactly the affine images of centrally symmetric convex disks invariant under rotation by $\pi/3$. In particular the answer to the equivalence question is **yes**.

### 1. Two standard facts

We shall use two classical results from planar Minkowski geometry.

**Schäffer monotonicity lemma.** Let $S=\partial M$. For fixed $a\in S$, the function $x\mapsto \|x-a\|_M$ is monotone nondecreasing on each of the two boundary arcs from $a$ to $-a$. Its level set on the boundary at value $1$, at either end of the arc $\{x\in S:\|x-a\|\le1\}$, is either one point or a line segment. Moreover, if $0,u,v$ are three points with

$$
\|u\|_M=\|v\|_M=\|u-v\|_M=1,
$$

then the six points

$$
u,\ v,\ v-u,\ -u,\ -v,\ u-v
$$

occur on $S$ in this cyclic order. See H. Martini, K. J. Swanepoel and G. Weiss, *The geometry of Minkowski spaces—a survey. Part I*, Expositiones Math. **19** (2001), 97–142, especially Propositions 31 and 34.

**Gołąb–Schäffer perimeter bound.** For every normed plane,

$$
6\le \operatorname{perim}_M(M)\le 8.
$$

See S. Gołąb, *Quelques problèmes métriques de la géométrie de Minkowski*, Trav. Acad. Mines Cracovie **6** (1932), 1–79, and J. J. Schäffer, *The self-circumferences of unit circles in normed spaces*, Math. Ann. **173** (1967), 59–82; a modern statement is in the survey above. We shall only need the upper bound.

The hypotheses of both results are exactly that $M$ is the unit ball of a norm in $\mathbb R^2$, i.e. an origin-symmetric convex disk with nonempty interior, which is our situation.

The quantity in the problem is affine invariant: if $A\in GL(2)$, $K=AM$, then

$$
\|Ax\|_K=\|x\|_M,\qquad
A\bigl((p+M)\cap(q+M)\bigr)=(Ap+K)\cap(Aq+K),
$$

and $A$ carries $M$-length to $K$-length. Hence

$$
L_K(Ap,Aq)=L_M(p,q).
$$

So both the constancy property and the existence of an affine image with sixfold rotational symmetry depend only on the affine class of $M$.

### 2. Arclength notation and the correct boundary arcs

Let

$$
P=\operatorname{perim}_M(M),\qquad H=\frac P6 .
$$

Choose a positively oriented $P$-periodic parametrization $\gamma:\mathbb R\to S$ by $M$-arclength, with

$$
\gamma(s+P)=\gamma(s),\qquad
\gamma\!\left(s+\frac P2\right)=-\gamma(s),
\qquad
\|\gamma'(s)\|_M=1\quad\text{a.e.}
$$

In particular $\gamma'(s)\in S$ a.e.

By translation invariance it suffices to study

$$
L(d):=L_M(0,d),\qquad d\in S.
$$

Fix $d\in S$. By Schäffer monotonicity, $S\cap(d+M)$ is one closed boundary arc containing $d$. At its two ends, the equality set

$$
E(d):=S\cap(d+S)=\{x\in S:\|x-d\|_M=1\}
$$

consists of two components $E_-(d),E_+(d)$ (possibly degenerate), one before $d$ and one after $d$ in the chosen orientation. The map

$$
\Phi_d(x)=d-x
$$

is an isometry for $M$-length and sends $E_-(d)$ onto $E_+(d)$. Moreover, if these components are segments, then $\Phi_d$ preserves their positive arclength order. Indeed, at a common boundary segment of $M$ and $d+M$, the two bodies have the same outward normal; using central symmetry shows that the positive tangent of $E_+(d)$ is the image under $-I$ of the positive tangent of $E_-(d)$. Thus, for suitable parameters,

$$
E_-(d)=\gamma([a,a+\ell]),\qquad
E_+(d)=\gamma([c,c+\ell]),
$$

with $a<a+\ell<c<c+\ell<a+P$, and

$$
\Phi_d(\gamma(a+t))=\gamma(c+t),\qquad 0\le t\le\ell.
$$

Let

$$
T^{-1}(d):=\gamma\!\left(a+\frac\ell2\right),\qquad
T(d):=\gamma\!\left(c+\frac\ell2\right)
$$

be the arclength midpoints of these two components. Then

$$
T^{-1}(d)+T(d)=d. \tag{2.1}
$$

We also need the exact formula for $L(d)$ in this notation. Let

$$
D(d):=S\cap(d+M),\qquad U(d):=(d+S)\cap M.
$$

Then $U(d)=d-D(d)$, so $|U(d)|_M=|D(d)|_M$. The boundary of $M\cap(d+M)$ is $D(d)\cup U(d)$, and the common part is $E_-(d)\cup E_+(d)$. Hence

$$
\operatorname{perim}_M(M\cap(d+M))
=2|D(d)|_M-|E_-(d)|_M-|E_+(d)|_M.
$$

With the parameters above,

$$
D(d)=\gamma([a,c+\ell]),\qquad |E_\pm(d)|_M=\ell,
$$

so

$$
L(d)=c-a. \tag{2.2}
$$

Equivalently, $L(d)$ is exactly the oriented $M$-arclength from $T^{-1}(d)$ to $T(d)$.

We shall use the following consequence. If $y\in E_-(d)$ and $y'=d-y\in E_+(d)$, then

$$
\ell_M(y,y')=L(d). \tag{2.3}
$$

Indeed, the parameter of $y$ is $a+t$ and the parameter of $y'=\Phi_d(y)$ is $c+t$; their difference equals $c-a$. Thus any paired pair on the two equality components gives the same oriented arc length as the midpoints.

### 3. Constancy forces a fixed arclength step

Assume now that $L(d)$ is constant for all $d\in S$. Fix $d=\gamma(s)$. Write

$$
T^{-1}(d)=\gamma(s_-),\qquad T(d)=\gamma(s_+),
$$

with a lifted order

$$
s_-<s<s_+<s_-+\frac P2 .
$$

This order follows from the equilateral-order assertion quoted above applied to $0,T^{-1}(d),d$. Put

$$
A=s-s_-,\qquad B=s_+-s .
$$

By (2.2),

$$
L(d)=A+B. \tag{3.1}
$$

Let $u=T^{-1}(d)$ and $v=T(d)$. By (2.1), $u+v=d$. For the translate by $v$, the points $d$ and $-u$ are paired:

$$
d-v=u\in S,\qquad (-u)-v=-(u+v)=-d\in S.
$$

In the cyclic order $u,d,v,-u,-d,-v$, the point $d$ lies in $E_-(v)$ and $-u$ lies in $E_+(v)$. By (2.3),

$$
L(v)=\ell_M(d,-u)
      =\left(s_-+\frac P2\right)-s
      =\frac P2-A . \tag{3.2}
$$

Similarly, for the translate by $u$, the paired points are $-v$ and $d$, so

$$
L(u)=\ell_M(-v,d)
     =s-\left(s_+-\frac P2\right)
     =\frac P2-B . \tag{3.3}
$$

Since $L$ is constant on $S$, the three right-hand sides in (3.1), (3.2), (3.3) are equal:

$$
A+B=\frac P2-A=\frac P2-B.
$$

Subtracting gives $A=B$, and then $3A=P/2$. Thus

$$
A=B=H=\frac P6.
$$

Since $d$ was arbitrary, we have proved

$$
T(\gamma(s))=\gamma(s+H),\qquad
T^{-1}(\gamma(s))=\gamma(s-H)
\quad\text{for every }s. \tag{3.4}
$$

Using (2.1) now yields the fundamental difference equation

$$
\boxed{\ \gamma(s+H)+\gamma(s-H)=\gamma(s)\quad\text{for all }s.\ } \tag{3.5}
$$

Also the constant value is forced to be

$$
L(d)=2H=\frac P3. \tag{3.6}
$$

### 4. The derivative satisfies the same step

For a.e. $s$, $\gamma'(s)\in S$. Let $\sigma(s)$ be the unique parameter with

$$
\gamma'(s)=\gamma(\sigma(s)).
$$

We choose the lift so that $\sigma(s+P)=\sigma(s)+P$. Since tangent directions rotate monotonically along a convex curve, $\sigma$ is nondecreasing. Also, differentiating $\gamma(s+P/2)=-\gamma(s)$ gives

$$
\sigma\!\left(s+\frac P2\right)=\sigma(s)+\frac P2 \quad\text{a.e.} \tag{4.1}
$$

Differentiating (3.5) a.e. gives

$$
\gamma'(s+H)+\gamma'(s-H)=\gamma'(s). \tag{4.2}
$$

We claim that

$$
\sigma(s+H)=\sigma(s)+H\quad\text{a.e.} \tag{4.3}
$$

Fix an a.e. point $s$ and put $\tau=\sigma(s)$, $Y=\gamma(\tau)$. By (3.4), the two equality components for $Y$ have midpoints $\gamma(\tau-H)$ and $\gamma(\tau+H)$. On the other hand, (4.2) says that

$$
\gamma(\sigma(s+H))+\gamma(\sigma(s-H))=Y .
$$

Since $\sigma(s-H)\le \tau\le \sigma(s+H)$, these two points lie in the previous and next equality components for $Y$. Applying the same parameter calculation as in (2.3), the offsets from the midpoints are equal:

$$
\sigma(s+H)-(\tau+H)=\sigma(s-H)-(\tau-H). \tag{4.4}
$$

Define

$$
\Delta(s)=\sigma(s+H)-\sigma(s)-H.
$$

Equation (4.4) says $\Delta(s)=-\Delta(s-H)$, hence

$$
\Delta(s+H)=-\Delta(s). \tag{4.5}
$$

But $P/2=3H$, so by (4.1),

$$
\Delta(s+3H)=\Delta(s).
$$

Using (4.5) three times gives $\Delta(s+3H)=-\Delta(s)$. Therefore $\Delta(s)=0$, proving (4.3).

### 5. From the arclength shift to a linear symmetry

The vectors $\gamma(0)$ and $\gamma(H)$ are linearly independent. Define $A\in GL(2,\mathbb R)$ by

$$
A\gamma(0)=\gamma(H),\qquad A\gamma(H)=\gamma(2H).
$$

Because of (3.5),

$$
\gamma(2H)=\gamma(H)-\gamma(0),
$$

so on the basis $\gamma(0),\gamma(H)$,

$$
A^2=A-I.
$$

Indeed this holds on both basis vectors. Consequently

$$
A^3=-I,\qquad A^6=I. \tag{5.1}
$$

We prove that this $A$ realizes the shift by $H$ everywhere. Set

$$
R(s)=A\gamma(s)-\gamma(s+H).
$$

By the definition of $A$,

$$
R(0)=R(H)=0.
$$

Also, since $A$ is linear and $\gamma$ satisfies (3.5),

$$
R(s+H)+R(s-H)=R(s). \tag{5.2}
$$

For a.e. $s$, using (4.3),

$$
\begin{aligned}
R'(s)
&=A\gamma'(s)-\gamma'(s+H)\\
&=A\gamma(\sigma(s))-\gamma(\sigma(s)+H)\\
&=R(\sigma(s)).
\end{aligned} \tag{5.3}
$$

We now diagonalize the recurrence (5.2) on one fundamental interval. For $0\le t\le H$, write

$$
X(t)=R(t),\qquad Y(t)=R(t+H).
$$

Then (5.2) gives

$$
(R(t),R(t+H),R(t+2H),R(t+3H),R(t+4H),R(t+5H))
=(X,Y,Y-X,-X,-Y,X-Y).
$$

Let $\lambda=e^{i\pi/3}$. Regard the real vector values above as complex vector values and define, for $0\le t\le H$, the $\mathbb C^2$-valued functions

$$
Z(t)=\frac{Y(t)-\bar\lambda X(t)}{\lambda-\bar\lambda},
\qquad
\widetilde Z(t)=\frac{\lambda X(t)-Y(t)}{\lambda-\bar\lambda}.
$$

Then $X=Z+\widetilde Z$, $Y=\lambda Z+\bar\lambda\widetilde Z$, and thus for $n=0,\dots,5$,

$$
R(t+nH)=\lambda^n Z(t)+\bar\lambda^{\,n}\widetilde Z(t).
$$

The function $Z$ is the $\lambda$-eigencomponent of the recurrence. In particular $Z(0)=Z(H)=0$, because $R(0)=R(H)=0$, while $R(2H)=R(H)-R(0)=0$.

For a.e. $t\in(0,H)$, write

$$
\sigma(t)=N(t)H+\tau(t),\qquad N(t)\in\mathbb Z,\quad 0\le \tau(t)<H.
$$

Equation (5.3) implies that the pair $(X'(t),Y'(t))$ is obtained from $(X(\tau),Y(\tau))$ by applying the $N(t)$-th power of the recurrence matrix $(X,Y)\mapsto(Y,Y-X)$. Since $(1,\lambda)$ is an eigenvector with eigenvalue $\lambda$,

$$
Z'(t)=\lambda^{N(t)}Z(\tau(t)).
$$

Thus $|Z'(t)|=|Z(\tau(t))|$ a.e.

Let $M_0=\max_{[0,H]}|Z|$. Since $Z$ is absolutely continuous and $Z(0)=Z(H)=0$, for every $t\in[0,H]$,

$$
Z(t)=\int_0^t Z'(u)\,du
     =-\int_t^H Z'(u)\,du.
$$

Therefore

$$
|Z(t)|\le M_0\min\{t,H-t\}.
$$

Taking the maximum over $t$ gives

$$
M_0\le \frac H2\,M_0.
$$

By the Gołąb–Schäffer upper bound, $P\le8$, hence

$$
H=\frac P6\le \frac43<2.
$$

So $H/2<1$, and the inequality forces $M_0=0$. Thus $Z\equiv0$. The conjugate component vanishes by the same argument, so $X=Y=0$ on $[0,H]$. The recurrence then gives $R\equiv0$.

Thus

$$
\gamma(s+H)=A\gamma(s)\qquad\text{for all }s.\tag{5.4}
$$

In particular $A(M)=M$. Since $A^3=-I$ and $A\neq -I$, $A$ has minimal polynomial $x^2-x+1$; its eigenvalues are $e^{\pm i\pi/3}$. Hence $A$ is conjugate in $GL(2,\mathbb R)$ to the Euclidean rotation through $\pm\pi/3$. Replacing the conjugating map by its inverse if necessary, an invertible linear image of $M$ is invariant under rotation through $\pi/3$.

This proves the necessity.

### 6. Sufficiency

Conversely, suppose that an affine image of $M$ is invariant under rotation by $\pi/3$. By affine invariance of $L$, we may assume that $M$ itself is invariant under a linear map $S$ conjugate to that rotation, so

$$
S^2-S+I=0,\qquad S^3=-I.
$$

Replacing $S$ by $S^{-1}$ if necessary, $S$ acts on the positively oriented boundary as $+H$. More precisely, if

$$
S\gamma(s)=\gamma(\theta(s)),
$$

then $\theta$ is increasing and, a.e.,

$$
\gamma'(\theta(s))\theta'(s)=S\gamma'(s).
$$

Taking $M$-norms gives $|\theta'(s)|=1$; since $\theta$ is increasing, $\theta'=1$. Hence $\theta(s)=s+\alpha$. From $S^3=-I$ and $\gamma(s+P/2)=-\gamma(s)$ we get $3\alpha\equiv P/2\pmod P$; the choice of orientation gives $\alpha=H=P/6$. Thus

$$
S\gamma(s)=\gamma(s+H). \tag{6.1}
$$

Fix $d=\gamma(s)$. Then $S^{-1}d=\gamma(s-H)$ and $Sd=\gamma(s+H)$. Also

$$
d-S^{-1}d=S d,\qquad d-Sd=S^{-1}d,
$$

so these two points belong to the previous and next equality components for $d$. By (2.3), their oriented arc length equals $L(d)$:

$$
L(d)=\ell_M(S^{-1}d,Sd)=2H=\frac P3.
$$

Therefore $L(d)$ is independent of $d$. The sufficiency is proved.

### 7. Conclusion

The following are equivalent for an origin-symmetric planar convex disk $M$:

1. $L_M(p,q)$ is independent of the pair $p,q$ with $\|p-q\|_M=1$.
2. There is an invertible affine image of $M$ invariant under rotation about its centre through $\pi/3$.

When these conditions hold, the common value is

$$
L_M(p,q)=\frac13\,\operatorname{perim}_M(M).
$$

This resolves the problem asked in Zs. Lángi and S. Lengyel, *Curves with increasing chords in normed planes*, arXiv:2509.02312 (2025), Problem 1, where the sufficiency was noted and the converse was left open.

## Source

Zsolt Lángi and Sára Lengyel, *Curves with increasing chords in normed planes*, **arXiv:2509.02312v1**, Problem 1, p. 16. The definition of $L_M$ appears on p. 2.

[Problem 1 (PDF, p. 16)](https://arxiv.org/pdf/2509.02312v1#page=16) · [arXiv:2509.02312v1](https://arxiv.org/abs/2509.02312v1)
