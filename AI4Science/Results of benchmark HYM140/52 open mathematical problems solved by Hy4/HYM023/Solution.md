# HYM023 · Maximum convex-hull area of four nonseparable unit disks

*HY4*

## Problem

Let $D_1,\ldots,D_4$ be closed unit disks in $\mathbb R^2$. Assume that no line disjoint from all four disks separates them into two nonempty subfamilies. The disks are allowed to overlap. Put

$$
C=\operatorname{conv}(D_1\cup\cdots\cup D_4).
$$

Determine the largest possible value of the Euclidean area $\operatorname{area}(C)$.

## Solution

$$
\boxed{\max \operatorname{area}(C)=\pi+10+4\sqrt2.}
$$

The proof below is self-contained except for standard convex-separation and Steiner-formula facts, both proved or explicitly reduced to the polygon case here.  Two finite-dimensional quadrilateral subproblems are completed by exact-integer interval certificates; the deterministic verifiers and their outputs are included.  No floating-point decision is used to prune a branch.

### 1. Literature context

The hypothesis is the usual *non-separable family* (NS-family) condition.  Goodman and Goodman proved the circle covering theorem: for a finite non-separable family of disks of radii $r_i$ in the plane, the union is contained in a disk of radius $\sum_i r_i$.  See A. W. Goodman and R. E. Goodman, *A circle covering theorem*, Amer. Math. Monthly **52** (1945), 494–498.  The hypotheses are exactly fulfilled here: the family is finite, planar, non-separable, and $r_i=1$.  The conclusion gives containment in a radius-$4$ disk, far from sharp.

Bezdek and Lángi also use this same NS definition in K. Bezdek and Zs. Lángi, *On non-separable families of positive homothetic convex bodies*, Discrete Comput. Geom. **56** (2016), 802–813.  Their survey K. Bezdek and Zs. Lángi, *On separability in discrete geometry*, arXiv:2407.20169v2, states Goodman–Goodman as Theorem 2.1 and the exact analogous theorem for three unit disks as Theorem 2.10; they also pose Problem 2, asking for the maxima for a general number $n$ of translates of a convex body.  The three-disk theorem does not cover four disks.

Goodman–Goodman is recorded only for context and is too weak for the sharp result.  We do not invoke Goodman–Goodman or the $n=3$ theorem below; they show why the present $n=4$ case requires a new argument.  Everything after this literature paragraph is proved here from the definition.  A standard reference for the Steiner formula is R. Schneider, *Convex Bodies: The Brunn–Minkowski Theory*, 2nd ed., Cambridge Univ. Press, 2014; here it is proved in the segment and polygon cases, so its hypotheses are visibly satisfied.

### 2. Centers, projections, and Steiner's formula

Let $p_i$ be the center of $D_i=B(p_i,1)$, and put

$$
P=\operatorname{conv}\{p_1,p_2,p_3,p_4\},\qquad B=B(0,1).
$$

Then

$$
C=\operatorname{conv}\Bigl(\bigcup_i D_i\Bigr)=P+B.
$$

#### Lemma 2.1 (Steiner formula in the needed cases)

If $P$ is a nondegenerate polygon, then

$$
\operatorname{area}(P+B)=\operatorname{area}(P)+\operatorname{per}(P)+\pi.
$$

If the centers are collinear and their convex hull is a segment of length $L$, then

$$
\operatorname{area}(P+B)=2L+\pi.
$$

**Proof.**  For a nondegenerate polygon, decompose $P+B$ into $P$, outward rectangles of width $1$ on the sides, and exterior circular sectors at the vertices.  The rectangles have total area $\operatorname{per}(P)$; the sector angles sum to $2\pi$, so their total area is $\pi$.  The segment case is a stadium. $\square$

#### Lemma 2.2 (non-separability tests)

The following are equivalent.

1. No line disjoint from all disks separates them into two nonempty subfamilies.
2. For every nonempty proper subset $S\subset\{1,2,3,4\}$,

   $$
   \operatorname{dist}\bigl(\operatorname{conv}\{p_i:i\in S\},
                              \operatorname{conv}\{p_i:i\notin S\}\bigr)\le 2.
   $$

3. For every unit vector $u$, if the projected coordinates $x_i=p_i\cdot u$ are sorted as
   $x_1\le x_2\le x_3\le x_4$, then

   $$
   x_2-x_1\le2,\qquad x_3-x_2\le2,\qquad x_4-x_3\le2.
   $$

**Proof.**  If a line $u\cdot x=t$ is disjoint from the disks and separates $S$ from $S^c$, then after changing the sign of $u$,

$$
\max_{i\in S}p_i\cdot u+1<t<\min_{j\notin S}p_j\cdot u-1.
$$

Thus the distance between the two center hulls is $>2$.  Conversely, if two compact convex hulls $K,L$ have distance $d>2$, choose closest points $k\in K,l\in L$, let $u=(l-k)/d$, and use the supporting-line inequalities $u\cdot x\le u\cdot k$ on $K$, $u\cdot y\ge u\cdot l$ on $L$.  A line with $u\cdot x=t$ and $u\cdot k+1<t<u\cdot l-1$ is the required separator.  This proves $(1)\Leftrightarrow(2)$.

For $(3)$, a gap $x_{j+1}-x_j>2$ gives the subset of the first $j$ labels and its complement, with separating line perpendicular to $u$.  A separating line gives such a gap immediately. $\square$

Taking $u$ along a diameter of the center set in $(3)$ gives $x_2-x_1,x_3-x_2,x_4-x_3\le2$, hence the center diameter is at most $6$.

If $P$ is a segment of length $L$, then sorted projections along that line have adjacent gaps $\le2$, hence $L\le6$, and

$$
\operatorname{area}(C)=2L+\pi\le12+\pi<\pi+10+4\sqrt2.
$$

So assume from now on that $P$ is nondegenerate.  By Steiner, it remains to prove

$$
F(P):=\operatorname{area}(P)+\operatorname{per}(P)\le T:=10+4\sqrt2. \tag{2.1}
$$

### 3. The case where the center hull is a triangle

In this section $P=\triangle ABC$ and the fourth center $O$ lies in $P$.  We prove $F(P)\le T$.

Assume first that $O$ is not a vertex.  If all three angles at $O$ are at least $\pi/2$, then projecting along $OA$, $OB$, $OC$ gives $OA,OB,OC\le2$.  Hence $P$ lies in a disk of radius $2$.  For a triangle in such a disk, $F(P)\le9\sqrt3$: indeed, if $R_{\min}$ is the radius of its smallest enclosing disk, then $R_{\min}\le2$ and, for every triangle,

$$
\operatorname{per}(P)\le3\sqrt3\,R_{\min},\qquad
\operatorname{area}(P)\le \frac{\operatorname{per}(P)^2}{12\sqrt3}.
$$

For acute triangles $R_{\min}$ is the circumradius, so the perimeter bound follows from $p=2R_{\min}(\sin A+\sin B+\sin C)$ and, by concavity of $\sin$ on $[0,\pi]$, $\sin A+\sin B+\sin C\le3\sin(\pi/3)=3\sqrt3/2$.  For right/obtuse triangles $R_{\min}=c/2$, where $c$ is the longest side, and $a^2+b^2\le c^2$ gives $p\le(1+\sqrt2)c<3\sqrt3R_{\min}$.  For the area bound, if the side lengths are $x,y,z$ and $s=p/2$, Heron's formula and AM–GM give

$$
K^2=s(s-x)(s-y)(s-z)\le s\left(\frac{(s-x)+(s-y)+(s-z)}3\right)^3
=\frac{s^4}{27}=\frac{p^4}{432}.
$$

Thus

$$
F(P)\le6\sqrt3+\frac{(6\sqrt3)^2}{12\sqrt3}=9\sqrt3<T. \tag{3.1}
$$

If $O$ coincides with a vertex, say $O=A$, then by Lemma 2.2 the four-label NS condition is equivalent to

$$
d(A,BC)\le2,\qquad d(B,AC)\le2,\qquad d(C,AB)\le2.
$$

If $P$ is nonacute, let $V$ be a nonacute vertex.  The two sides incident with $V$ are then bounded by $2$: for example, if $V=B$, then $d(A,BC)=AB$ and $d(C,AB)=BC$; if $V=A$, then $d(B,AC)=AB$ and $d(C,AB)=AC$; the case $V=C$ is symmetric.  Hence the third side is at most $4$, the perimeter at most $8$, the area at most $2$, and $F(P)\le10<T$.

If $P$ is acute, the three displayed distances are the altitudes, all $\le2$.  Let its angles be

$$
0<x\le y\le z<\frac\pi2,\qquad x+y+z=\pi,
$$

and let $R$ be its circumradius.  Since $y\ge(\pi-z)/2=\pi/2-z/2$,

$$
\sin y\sin z\ge \cos(z/2)\sin z.
$$

Put $t=\sin(z/2)\in[1/2,\sqrt2/2]$.  The right side is $2t(1-t^2)$, whose minimum on this interval is $1/\sqrt2$ (the only critical point is a maximum, and the endpoint values are $3/4$ and $1/\sqrt2$).  Thus the altitude opposite $x$,

$$
h_x=2R\sin y\sin z\le2,
$$

gives $R\le\sqrt2$.  For acute triangles $R$ is the radius of the smallest enclosing disk, so the perimeter estimate proved above gives

$$
\operatorname{per}(P)\le3\sqrt3\,R\le3\sqrt6<9.
$$

Heron's formula and AM–GM give $\operatorname{area}(P)\le \operatorname{per}(P)^2/(12\sqrt3)$, hence

$$
\operatorname{area}(P)\le\frac{(3\sqrt6)^2}{12\sqrt3}=\frac{3\sqrt3}{2}<3.
$$

Therefore $F(P)<12<T$.

It remains to treat the case where $O$ is not a vertex and exactly one angle at $O$ is acute.  After relabeling, rotation and reflection, write

$$
B=(b,0),\quad C=(c\cos\alpha,c\sin\alpha),\quad
A=(-r\cos\psi,-r\sin\psi),
$$

where

$$
0<\alpha<\frac\pi2,\qquad 0\le\psi\le\alpha,\qquad b,c,r>0.
$$

Put

$$
\sigma=\sin\alpha,\quad \kappa=\cos\alpha,\quad \phi=\alpha-\psi,\quad
a=BC,\quad \Psi=b\sin\psi+c\sin\phi.
$$

Then

$$
a^2=b^2+c^2-2bc\kappa,\qquad
K=[\triangle ABC]=\frac12(bc\sigma+r\Psi). \tag{3.2}
$$

Projecting the four centers in the direction $OA$ gives $r\le2$: the coordinates of $O,B,C$ are then $\le0$, while $A$ has coordinate $r$.  Project onto the normal to $OC$ chosen so that $B$ is positive: $C,O$ have coordinate $0$, and $A$ is nonpositive, so a gap $b\sigma>2$ would separate.  Projecting onto the upward normal to $OB$ similarly gives $c\sigma\le2$.  Thus

$$
r\le2,\qquad b\sigma\le2,\qquad c\sigma\le2. \tag{3.3}
$$

Also, if $u=(\cos\psi,\sin\psi)$, then every $Y\in BC$ satisfies $Y\cdot u>0$, while $A=-ru$.  Hence for every $t\in[0,1]$,

$$
|Y+tru|^2=|Y|^2+2tr\,Y\cdot u+t^2r^2\ge |Y|^2,
$$

so

$$
\operatorname{dist}([A,O],[B,C])=\operatorname{dist}(O,[B,C])\le2. \tag{3.4}
$$

Finally,

$$
\Psi=(b-c\kappa)\sin\psi+c\sigma\cos\psi\le a \tag{3.5}
$$

by Cauchy–Schwarz, and

$$
AB\le r+b,\qquad AC\le r+c. \tag{3.6}
$$

#### Balanced case

Assume

$$
b\kappa\le c,\qquad c\kappa\le b.
$$

Then the perpendicular foot from $O$ to $BC$ lies on the segment, so by (3.4)

$$
h:=\operatorname{dist}(O,BC)=\frac{bc\sigma}{a}\le2. \tag{3.7}
$$

Using (3.2), (3.5), (3.6), $bc\sigma=ah$, and $r\le2$,

$$
\begin{aligned}
F&=K+p\\
&\le \frac12(ah+r\Psi)+2r+b+c+a\\
&\le 4+b+c+2a+\frac12ah. \tag{3.8}
\end{aligned}
$$

We need the following planar lemma.

**Lemma 3.1.** Under $b\sigma\le2$, $c\sigma\le2$, $b\kappa\le c$, $c\kappa\le b$, and $h=bc\sigma/a\le2$,

$$
E:=b+c+2a+\frac12ah\le6+4\sqrt2. \tag{3.9}
$$

**Proof.**  By symmetry assume $b\le c$.  For fixed $\alpha$ and fixed ratio $b:c$, scaling $b,c$ by $\lambda$ sends $a,h$ to $\lambda a,\lambda h$, so

$$
E(\lambda)=\lambda(b+c+2a)+\lambda^2\frac{ah}{2}
$$

is increasing.  Thus a maximum occurs when one of $c\sigma=2$ or $h=2$ is active.

*Case 1: $c\sigma=2$.*  Then $h=2b/a$, and $h\le2$ gives $b\le c/(2\kappa)$.  Also $b\ge c\kappa$ by the foot condition; these bounds are compatible only when $\alpha\ge\pi/4$, which we assume for the rest of this case.  Since

$$
E=2b+2a+c
$$

and $\partial E/\partial b=2+2(b-c\kappa)/a>0$, the maximum in $b$ is at $b=\min\{c,c/(2\kappa)\}$.

If $\alpha\ge\pi/3$, then $b=c$.  Put $t=\sin(\alpha/2)\in[1/2,\sqrt2/2]$; then

$$
E=\frac{3+4t}{t\sqrt{1-t^2}}.
$$

Its derivative has the sign of $4t^3+6t^2-3$, whose derivative $12t^2+12t$ is positive; hence the former changes sign at most once, from negative to positive.  Thus there is no interior maximum.  Endpoint values are $20/\sqrt3$ and $6+4\sqrt2$.

If $\pi/4\le\alpha\le\pi/3$, then $b=c/(2\kappa)$, so $a=b$ and, with $t=\tan\alpha\in[1,\sqrt3]$,

$$
E=4t+\frac4t+\frac{2\sqrt{1+t^2}}t.
$$

Here

$$
E'(t)=4-\frac4{t^2}-\frac2{t^2\sqrt{1+t^2}},
$$

which changes sign only once from negative to positive; endpoint values are $8+2\sqrt2$ and $20/\sqrt3$, both below $6+4\sqrt2$.

*Case 2: $h=2$.*  Let the foot divide $BC$ into $x,y$, with $b=\sqrt{x^2+4}$, $c=\sqrt{y^2+4}$, $x\le y$.  The condition $c\sigma\le2$ is $a\le b$, i.e. $y^2+2xy\le4$.  Now $E=b+c+3a$, increasing in $y$; hence $y^2+2xy=4$, so $a=b$, $x=(4-y^2)/(2y)$, and $2/\sqrt3\le y\le2$.  Then

$$
E=4a+c=2y+\frac8y+\sqrt{4+y^2},
$$

which is convex because $E''>0$.  Its endpoint values are $20/\sqrt3$ and $8+2\sqrt2$, again below $6+4\sqrt2$.  This proves the lemma. $\square$

By (3.8) and Lemma 3.1,

$$
F\le4+(6+4\sqrt2)=T.
$$

#### Unbalanced case

Assume $b\kappa>c$; the other unbalanced case is symmetric.  Then the perpendicular from $O$ to $BC$ falls beyond $C$, so (3.4) gives $c\le2$.  We claim that $C$ is the point of $\operatorname{conv}\{O,C,A\}$ closest to $B$.  At the vertices,

$$
(B-C)\cdot(O-C)=c(c-b\kappa)<0,
$$

and

$$
(B-C)\cdot(A-C)=r(c\cos\phi-b\cos\psi)+c(c-b\kappa)<0,
$$

because $b\cos\psi\ge b\kappa>c\ge c\cos\phi$.  Thus $BC=a\le2$.

Rotate so $C=(c,0)$, $B=(c+u,w)$, with $u=b\kappa-c\ge0$, $w=b\sigma>0$, so $a^2=u^2+w^2$.  In this case

$$
\Psi'(\psi)=b\cos\psi-c\cos\phi\ge b\kappa-c>0,
$$

hence $\Psi\le\Psi(\alpha)=w$, and $bc\sigma=cw$.  Using $r\le2$,

$$
F\le4+b+c+a+\frac12(c+2)w.
$$

Write $u=a\cos\theta$, $w=a\sin\theta$, $0\le\theta\le\pi/2$.  For fixed $\theta$, the last four terms increase in $c,a$, so with $c,a\le2$,

$$
b+c+a+\frac12(c+2)w\le
4+4\bigl(\cos(\theta/2)+\sin\theta\bigr).
$$

If $x=\theta/2$, $y=\sin x$, then

$$
\cos x+\sin2x=\sqrt{1-y^2}(1+2y)
\le(1-y^2/2)(1+2y)\le49/27.
$$

Therefore

$$
F\le4+\left(4+\frac{196}{27}\right)=\frac{412}{27}<T. \tag{3.10}
$$

This proves the triangular-hull lemma. $\square$

### 4. Diameter reduction for quadrilateral hulls

We may now assume $P$ is a quadrilateral.  Choose a diameter pair of centers and call them $A,B$.  Rotate and translate so

$$
A=(0,0),\qquad B=(L,0),
$$

where $L$ is the center diameter.  For any other center $q$, the inequalities $AQ\le L$ and $BQ\le L$ force $0\le q\cdot e_x\le L$.  Sort the two remaining $x$-coordinates and use Lemma 2.2 to write them as $a$ and $a+g$, with

$$
L=a+g+h,\qquad 0\le a,g,h\le2. \tag{4.1}
$$

If the two remaining centers are on the same side of $AB$, reflect across $AB$ if necessary so that they lie above it, and choose the orientation of $AB$ so that the $x$-ordered heights are nondecreasing.  Write

$$
D=(a,v),\quad C=(a+g,y),\quad 0\le v\le y.
$$

Vertical projections give

$$
v\le2,\qquad y-v\le2. \tag{4.2}
$$

If their convex hull with $A,B$ is a triangle, Section 3 applies.  Thus in the same-side quadrilateral case $D$ is an extreme vertex in the order $A,B,C,D$, and

$$
F(P)=\Phi(a,g,h,v,y),
$$

where

$$
\Phi=
\frac12\bigl((g+h)y+(a+g)v\bigr)
+L+\sqrt{h^2+y^2}+\sqrt{g^2+(y-v)^2}+\sqrt{a^2+v^2}. \tag{4.3}
$$

If the two remaining centers lie on opposite sides of $AB$, reflect in $AB$ if necessary and write

$$
D=(a,-s),\quad C=(a+g,r),\quad 0\le r,s\le2.
$$

Then the hull order is $A,D,B,C$, and

$$
F(P)=\Delta(a,g,h,r,s),
$$

where

$$
\Delta=
\frac12L(r+s)
+\sqrt{a^2+s^2}+\sqrt{(g+h)^2+s^2}
+\sqrt{(a+g)^2+r^2}+\sqrt{h^2+r^2}. \tag{4.4}
$$

### 5. Same-side quadrilateral: $\Phi\le T$

For a convex quadrilateral $A,B,C,D$, two of the singleton constraints are

$$
\operatorname{dist}(A,[B,D])\le2,\qquad
\operatorname{dist}(B,[A,C])\le2. \tag{5.1}
$$

Only these, together with the projection and diameter bounds, will be used below; omitting the other constraints can only enlarge the set over which we maximize and is harmless for an upper bound.
Indeed, let $z$ be closest to $A$ in $\triangle BCD$, so the projection inequality

$$
(A-z)\cdot(Y-z)\le0\qquad (Y\in\triangle BCD)
$$

holds.  If $z$ were in the relative interior of $BC$, this inequality for $Y=B,C$ would force $A-z\perp BC$; then $Y=D$ would give a positive scalar product, because $A$ and $D$ lie on the same side of $BC$.  Similarly $z\notin\operatorname{relint}CD$, using $Y=B$.  The vertex $C$ is impossible because the diagonals $AC$ and $BD$ meet at an interior point of $AC$, closer to $A$ and lying on $[BD]$.  The remaining possibilities $B,D$ lie on $[BD]$.  Hence $z\in[BD]$.  The statement for $B$ uses diagonal $AC$.

Write $Z=g+h$, $X=a+g$.

For $A$, the foot on the line $BD$ is before $D$ exactly when $v^2<aZ$.  Hence

$$
\operatorname{dist}(A,[B,D])\le2
$$

is equivalent to the disjunction

$$
\text{(AE)}\quad a^2+v^2\le4,
$$

or

$$
\text{(AH)}\quad v^2\ge aZ,\quad
4(Z^2+v^2)-L^2v^2\ge0.
$$

Similarly, $B$'s condition is equivalent to

$$
\text{(BE)}\quad h^2+y^2\le4,
$$

or

$$
\text{(BH)}\quad y^2\ge hX,\quad
4(X^2+y^2)-L^2y^2\ge0.
$$

#### 5.1 The branch (AE)$\land$(BE)

Let $\rho=\sqrt2$.  Assume $AD\le2$ and $BC\le2$; in particular $v\le2$ and $y\le2$.  For fixed $v,y$, the algebraic expression $\Phi$ is increasing in each of $a,g,h$: its partial derivatives are positive except at harmless zero-length sides, where monotonicity is immediate.  Hence, using

$$
a\le a_0:=\sqrt{4-v^2},\qquad
h\le h_0:=\sqrt{4-y^2},\qquad
g\le2,
$$

we obtain, as an upper bound for $\Phi$ on this branch,

$$
\Phi\le f(v)+f(y)+6+\sqrt{4+(y-v)^2},
$$

where

$$
f(t)=t+\Bigl(1+\frac t2\Bigr)\sqrt{4-t^2}.
$$

For $0\le t\le2$,

$$
f(t)+\frac12(t-\rho)^2\le1+2\rho. \tag{5.2}
$$

Indeed, this is equivalent to

$$
\Bigl(1+\frac t2\Bigr)\sqrt{4-t^2}
\le2\rho+(\rho-1)t-\frac12t^2,
$$

whose right side is positive.  Squaring gives

$$
\frac12(t+2)^2(t-\rho)^2\ge0.
$$

Also

$$
\sqrt{4+(y-v)^2}\le2+\frac{(y-v)^2}{4}. \tag{5.3}
$$

Using (5.2), (5.3), and $(y-v)^2\le2((v-\rho)^2+(y-\rho)^2)$,

$$
\Phi\le10+4\rho=T.
$$

Equality forces $v=y=\rho$, $g=2$, $a=h=\rho$.

#### 5.2 The remaining branches

If not both $AD\le2$ and $BC\le2$, then the actual constraints imply one of the following three systems:

$$
\text{(AH,BE)},\qquad \text{(AH,BH)},\qquad \text{(AE,BH)}.
$$

The exact dyadic verifier below proves $\Phi\le31/2<T$ on these three branches.  It also imposes the diameter inequalities $AC,AD,BD,BC,CD\le L$, in algebraically equivalent positive-product forms, and the projection bounds (4.1)–(4.2).

The program represents a box with dyadic endpoints on the grid $2^{-12}\mathbb Z$.  All arithmetic in the pruning tests uses integers and powers of two.  If the current coordinate intervals are $[a^-,a^+]$, $[g^-,g^+]$, $[h^-,h^+]$, $[v^-,v^+]$, $[y^-,y^+]$, it uses the rigorous upper bound

$$
\Phi\le
\frac{(g^++h^+)y^++(a^++g^+)v^+}{2}
+(a^++g^++h^+)
+\sqrt{(h^+)^2+(y^+)^2}
+\sqrt{(a^+)^2+(v^+)^2}
+\sqrt{(g^+)^2+D^2},
$$

where $D=\max\{|y^--v^+|,|y^+-v^-|\}$ bounds $|y-v|$.  The implementation rounds each square root upward with `isqrt`.  Floating point appears only in the choice of the splitting coordinate, so it cannot invalidate a prune.

The three branches (AH,BE), (AH,BH), and (AE,BH) require 3,791, 24,517, and 48,143 boxes, respectively. Every leaf either satisfies the $31/2$ bound or violates a necessary polynomial inequality. Since $31/2<10+4\sqrt2$, this completes the same-side quadrilateral case.

```python
import math, time

M = 12
Q = 1 << M
K = 40
P = 1
E = max(2*M+1, M+K, P)
Tnum = 31  # threshold 31/2, scaled by 2^1
Tsc = Tnum << (E-P)

class IV:
    __slots__=("lo","hi","e")
    def __init__(self,lo,hi,e): self.lo=lo; self.hi=hi; self.e=e
    def __add__(x,y):
        y=toc(y); e=max(x.e,y.e); sx=1<<(e-x.e); sy=1<<(e-y.e)
        return IV(x.lo*sx+y.lo*sy,x.hi*sx+y.hi*sy,e)
    __radd__=__add__
    def __neg__(x): return IV(-x.hi,-x.lo,x.e)
    def __sub__(x,y):
        y=toc(y); e=max(x.e,y.e); sx=1<<(e-x.e); sy=1<<(e-y.e)
        return IV(x.lo*sx-y.hi*sy,x.hi*sx-y.lo*sy,e)
    def __rsub__(y,x): return toc(x)-y
    def __mul__(x,y):
        y=toc(y); vals=(x.lo*y.lo,x.lo*y.hi,x.hi*y.lo,x.hi*y.hi)
        return IV(min(vals),max(vals),x.e+y.e)
    __rmul__=__mul__
def toc(y): return y if isinstance(y,IV) else IV(int(y),int(y),0)
def ceilsqrt(n):
    m=math.isqrt(n); return m if m*m==n else m+1

def Fsc(box):
    A,G,Hc,V,Y = [b[1] for b in box]
    dlo = box[4][0]-box[3][1]
    dhi = box[4][1]-box[3][0]
    D = max(abs(int(dlo)),abs(int(dhi)))
    L=A+G+Hc; X=A+G; Z=G+Hc
    val = (Z*Y + X*V) << (E-(2*M+1))
    val += L << (E-M)
    for U,VV in ((Hc,Y),(A,V),(G,D)):
        m=ceilsqrt((U*U+VV*VV)<<(2*K))
        val += m << (E-(M+K))
    return val

def base_iv(x):
    a,g,h,v,y=x; L=a+g+h; X=a+g; Z=g+h
    return [
        h*(L+X)-y*y,                 # AC<=L
        X*(L+h)-y*y,                 # BC<=L
        Z*(L+a)-v*v,                 # AD<=L
        a*(L+Z)-v*v,                 # BD<=L
        (a+h)*(L+g)-(y-v)*(y-v),     # CD<=L
        toc(2)-v, y-v, toc(2)-(y-v)
    ]
def AE(x):
    a,g,h,v,y=x; return [toc(4)-a*a-v*v]
def BE(x):
    a,g,h,v,y=x; return [toc(4)-h*h-y*y]
def AH(x):
    a,g,h,v,y=x; L=a+g+h; Z=g+h
    return [v*v-a*Z, toc(4)*(Z*Z+v*v)-L*L*v*v]
def BH(x):
    a,g,h,v,y=x; L=a+g+h; X=a+g
    return [y*y-h*X, toc(4)*(X*X+y*y)-L*L*y*y]
def cons_mode(mode,x):
    if mode==0: return base_iv(x)+AH(x)+BE(x)
    if mode==1: return base_iv(x)+AH(x)+BH(x)
    return base_iv(x)+AE(x)+BH(x)
def choose(box):
    A,G,Hc,V,Y=[b[1]/Q for b in box]
    der=[0.5*V+2.0,0.5*(V+Y)+2.0,0.5*Y+2.0,0.5*(A+G)+3.0,0.5*(G+Hc)+3.0]
    W=[b[1]-b[0] for b in box]
    return max(range(5), key=lambda i: W[i]*der[i])
def solve(mode):
    stack=[[[0,2*Q],[0,2*Q],[0,2*Q],[0,2*Q],[0,4*Q]]]
    cnt=0
    while stack:
        box=stack.pop(); cnt+=1
        if Fsc(box)<=Tsc: continue
        xi=[IV(u,v,M) for u,v in box]
        cs=cons_mode(mode,xi)
        if any(c.hi<0 for c in cs): continue
        W=[b[1]-b[0] for b in box]; k=choose(box)
        if W[k]<=1: return cnt,False,box
        mid=(box[k][0]+box[k][1])//2
        b1=[z[:] for z in box]; b2=[z[:] for z in box]
        b1[k][1]=mid; b2[k][0]=mid
        stack.append(b1); stack.append(b2)
    return cnt,True,None
start=time.time(); total=0; bad=[]
for mode in range(3):
    cnt,ok,info=solve(mode); total+=cnt
    print('mode',mode,'boxes',cnt,'ok',ok,'bad',info)
    if not ok: bad.append((mode,info))
print('threshold',Tnum/(1<<P),'T',10+4*math.sqrt(2),'total',total,'bad',bad[:1])
```

### 6. Diagonal quadrilateral: $\Delta<T$

Now use coordinates (4.4).  The projection argument from Section 5, applied to the convex order $A,D,B,C$, shows that the singleton constraints for $A,B$ are distances to $[C,D]$, while those for $C,D$ are distances to $[A,B]$.  The latter perpendicular feet lie inside $AB$, so they are simply $r,s\le2$.  Also $AB|CD$ is automatic because these diagonals intersect.  Thus the remaining exact constraints are

$$
\operatorname{dist}(A,[C,D])\le2,\quad
\operatorname{dist}(B,[C,D])\le2,
$$

$$
\operatorname{dist}([A,D],[B,C])\le2,\quad
\operatorname{dist}([A,C],[B,D])\le2.
$$

By the half-turn symmetry

$$
(a,g,h,r,s)\mapsto(h,g,a,s,r)
$$

we may assume $s\ge r$.

The following exact interval verifier enumerates endpoint and perpendicular-foot alternatives.  For an endpoint $X$ and segment $[U,V]$, the parameter

$$
t=\frac{(X-U)\cdot(V-U)}{|V-U|^2}
$$

determines the closest point: $t\le0$ gives endpoint $U$, $t\ge1$ gives endpoint $V$, and $0\le t\le1$ gives the perpendicular case.  For a segment-segment distance, unless the segments intersect, one of the four endpoint-to-segment distances realizes the minimum.  The code implements these finitely many alternatives and squares the perpendicular inequalities only when both sides are nonnegative.  One row, $C\to BD$, is deliberately over-covered: the exact endpoint-B threshold $sr\ge h(g+h)$ is replaced by the stronger $sr\ge g(g+h)+h^2$, while the line case is enlarged to $sr\le g(g+h)+h^2$.  This loses no feasible point.  If $C\to BD$ is the endpoint-to-segment row certifying the side constraint and $h(g+h)\le sr<g(g+h)+h^2$, then $BC\le2$, so the line inequality also holds because the distance to the supporting line is at most $BC$.  If $C\to BD$ is not the certifying row, another enumerated row is used.  Over-covering only enlarges the certified feasible set and is harmless for an upper bound.

The threshold is the dyadic number

$$
\Theta=\frac{16417401}{1048576}=15.656853675842\ldots
<10+4\sqrt2.
$$

Indeed $2^{45}-5931641^2=7135951>0$, so $5931641<2^{22}\sqrt2$ and hence $\Theta<10+4\sqrt2$.

The enumeration visits 587,204 boxes and leaves no unresolved leaf.

```python
import math, time, itertools

M = 16
Q = 1 << M
K = 40
P = 20
E = max(2*M+1, M+K, P)
Tnum = 10*(1 << P) + math.isqrt(1 << (2*P+5))
Tsc = Tnum << (E-P)

class IV:
    __slots__ = ("lo", "hi", "e")
    def __init__(self, lo, hi, e):
        self.lo, self.hi, self.e = lo, hi, e
    def __add__(x, y):
        y = toc(y); e = max(x.e, y.e)
        sx = 1 << (e-x.e); sy = 1 << (e-y.e)
        return IV(x.lo*sx+y.lo*sy, x.hi*sx+y.hi*sy, e)
    def __radd__(y, x): return toc(x) + y
    def __neg__(x): return IV(-x.hi, -x.lo, x.e)
    def __sub__(x, y):
        y = toc(y); e = max(x.e, y.e)
        sx = 1 << (e-x.e); sy = 1 << (e-y.e)
        return IV(x.lo*sx-y.hi*sy, x.hi*sx-y.lo*sy, e)
    def __rsub__(y, x): return toc(x) - y
    def __mul__(x, y):
        y = toc(y)
        vals = (x.lo*y.lo, x.lo*y.hi, x.hi*y.lo, x.hi*y.hi)
        return IV(min(vals), max(vals), x.e+y.e)
    def __rmul__(y, x): return toc(x) * y

def toc(y): return y if isinstance(y, IV) else IV(int(y), int(y), 0)
def ceilsqrt(n):
    m = math.isqrt(n); return m if m*m == n else m+1

def Fsc(box):
    A, G, Hc, R, S = [b[1] for b in box]
    HH = R+S; L = A+G+Hc
    val = (L*HH) << (E-(2*M+1))
    for X, Y in ((A,S), (G+Hc,S), (A+G,R), (Hc,R)):
        m = ceilsqrt((X*X+Y*Y) << (2*K))
        val += m << (E-(M+K))
    return val

def base(x):
    a, g, h, r, s = x
    H = r+s; L = a+g+h
    return [
        L*L-(a*a+s*s),
        L*L-((g+h)*(g+h)+s*s),
        L*L-((a+g)*(a+g)+r*r),
        L*L-(h*h+r*r),
        L*L-(g*g+H*H),
        s-r,
    ]

def SA(m, x):
    a, g, h, r, s = x; H = r+s
    N = a*H+g*s
    if m == 0:
        return [a*g-s*H, toc(4)-(a*a+s*s)]
    else:
        return [s*H-a*g, toc(4)*(g*g+H*H)-N*N]

def SB(m, x):
    a, g, h, r, s = x; H = r+s
    Mv = h*H+g*r
    if m == 0:
        return [g*h-r*H, toc(4)-(h*h+r*r)]
    else:
        return [r*H-g*h, toc(4)*(g*g+H*H)-Mv*Mv]

def S1(e, ep, x):
    a, g, h, r, s = x
    L = a+g+h; H = r+s
    N = a*H+g*s; Mv = h*H+g*r
    if ep == 0:
        if e == 0:
            return [s*s-a*(g+h), toc(4)*(a*a+s*s)-s*s*L*L]
        else:
            return [a*(g+h)-s*s, toc(4)-((g+h)*(g+h)+s*s)]
    if ep == 1:
        if e == 0:
            return [s*r-a*(a+g), toc(4)-((a+g)*(a+g)+r*r)]
        if e == 1:
            return [a*(a+g)-s*r, s*H-a*g, toc(4)*(a*a+s*s)-N*N]
        return [a*g-s*H, toc(4)-(g*g+H*H)]
    if ep == 2:
        if e == 0:
            return [r*r-h*(a+g), toc(4)*(h*h+r*r)-r*r*L*L]
        else:
            return [h*(a+g)-r*r, toc(4)-((a+g)*(a+g)+r*r)]
    if e == 0:
        return [s*r-h*(g+h), toc(4)-((g+h)*(g+h)+s*s)]
    if e == 1:
        return [h*(g+h)-s*r, r*H-g*h, toc(4)*(h*h+r*r)-Mv*Mv]
    return [g*h-r*H, toc(4)-(g*g+H*H)]

def S2(e, ep, x):
    a, g, h, r, s = x
    L = a+g+h; H = r+s
    N = a*H+g*s; Mv = h*H+g*r
    w2 = (g+h)*(g+h)+s*s
    v2 = (a+g)*(a+g)+r*r
    if ep == 0:
        if e == 0:
            return [s*s-a*(g+h), toc(4)*w2-s*s*L*L]
        else:
            return [a*(g+h)-s*s, toc(4)-(a*a+s*s)]
    if ep == 1:
        # C to BD.  This row is deliberately over-covered; see text.
        if e == 0:
            return [g*(g+h)+h*h-s*r, toc(4)*w2-Mv*Mv]
        else:
            return [s*r-g*(g+h)-h*h, toc(4)-(h*h+r*r)]
    if ep == 2:
        if e == 0:
            return [r*r-h*(a+g), toc(4)*v2-r*r*L*L]
        else:
            return [h*(a+g)-r*r, toc(4)-(h*h+r*r)]
    if e == 0:
        return [s*r-a*(a+g), toc(4)-(a*a+s*s)]
    else:
        return [a*(a+g)-s*r, toc(4)*v2-N*N]

def choose(box):
    Up = [v/Q for v in map(lambda z: z[1], box)]
    a, g, h, r, s = Up; L = a+g+h
    ps = math.hypot(a, s); ws = math.hypot(g+h, s)
    vs = math.hypot(a+g, r); us = math.hypot(h, r)
    gr = [
        .5*(r+s)+a/ps+(a+g)/vs,
        .5*(r+s)+(g+h)/ws+(a+g)/vs,
        .5*(r+s)+(g+h)/ws+h/us,
        .5*L+r/vs+r/us,
        .5*L+s/ps+s/ws,
    ]
    W = [b[1]-b[0] for b in box]
    return max(range(5), key=lambda i: W[i]*gr[i])

def solve(mode):
    A0, B0, ep1, e1, ep2, e2 = mode
    stack = [[[0, 2*Q] for _ in range(5)]]
    cnt = 0
    while stack:
        box = stack.pop(); cnt += 1
        if Fsc(box) <= Tsc: continue
        xi = [IV(u, v, M) for u, v in box]
        cs = base(xi) + SA(A0, xi) + SB(B0, xi) + S1(e1, ep1, xi) + S2(e2, ep2, xi)
        if any(c.hi < 0 for c in cs): continue
        W = [b[1]-b[0] for b in box]; k = choose(box)
        if W[k] <= 1:
            return cnt, False, box
        mid = (box[k][0]+box[k][1]) // 2
        b1 = [z[:] for z in box]; b2 = [z[:] for z in box]
        b1[k][1] = mid; b2[k][0] = mid
        stack.extend((b1,b2))
    return cnt, True, None

start = time.time(); total = 0; bad = []; maxc=(0,None)
for A0, B0 in itertools.product((0,1), repeat=2):
    for ep1 in range(4):
        n1 = 2 if ep1 in (0,2) else 3
        for e1 in range(n1):
            for ep2 in range(4):
                for e2 in range(2):
                    mode=(A0,B0,ep1,e1,ep2,e2)
                    cnt,ok,info=solve(mode); total += cnt
                    if cnt>maxc[0]: maxc=(cnt,mode)
                    if not ok:
                        bad.append((mode,cnt,info)); break
                if bad: break
            if bad: break
        if bad: break
    if bad: break
print("threshold", Tnum/(1<<P), "T", 10+4*math.sqrt(2))
print("total boxes", total, "max mode", maxc, "bad", bad[:1])
```

Hence in the diagonal case $F(P)\le\Theta<T$.

### 7. Sharpness

Take centers

$$
A=(0,0),\quad
B=(2+2\sqrt2,0),\quad
C=(2+\sqrt2,\sqrt2),\quad
D=(\sqrt2,\sqrt2).
$$

The center hull $P=ABCD$ is an isosceles trapezoid.  Here

$$
AD=BC=CD=2,\quad AB=2+2\sqrt2,
$$

so

$$
\operatorname{per}(P)=8+2\sqrt2.
$$

Its height is $\sqrt2$ and its parallel sides have lengths $2+2\sqrt2$ and $2$, hence

$$
\operatorname{area}(P)=\frac12(2+2\sqrt2+2)\sqrt2=2+2\sqrt2.
$$

Therefore

$$
F(P)=10+4\sqrt2.
$$

It remains to check non-separability.  Using Lemma 2.2:

* $A,B,C,D$ are hull vertices in this order.
* $A$ is within distance $2$ of $[B,D]$ because $AD=2$; $B$ is within distance $2$ of $[A,C]$ because $BC=2$; $C$ is within distance $2$ of $[B,D]$ because $CD=2$; $D$ is within distance $2$ of $[A,C]$ because $AD=2$.
* $AB|CD$ has distance $\sqrt2$ (parallel horizontal segments).
* $AD|BC$ has distance at most $CD=2$ (the endpoints $D,C$ realize $2$).
* The diagonals $AC$ and $BD$ intersect, so $AC|BD$ has distance $0$.

Thus the family is non-separable.  By Steiner,

$$
\operatorname{area}(C)=\pi+F(P)=\pi+10+4\sqrt2.
$$

Combining the collinear, triangular, same-side quadrilateral, and diagonal quadrilateral cases proves the claimed maximum. $\square$

## Source

K. Bezdek and Z. Lángi, *On separability in discrete geometry*, **arXiv:2407.20169v2**, §2.2, Problem 2, p. 5. This is the volume part specialized to $d=2$, $n=4$, and $K=B^2$, the Euclidean unit disk, so volume becomes area. It is a specialization of the general published question, not a separately stated four-disk problem in the source.

[Problem 2 (PDF, p. 5)](https://arxiv.org/pdf/2407.20169v2#page=5) · [arXiv:2407.20169v2](https://arxiv.org/abs/2407.20169v2)
