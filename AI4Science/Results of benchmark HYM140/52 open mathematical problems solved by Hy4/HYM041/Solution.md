# HYM041 · A bifocal geodesic net on the doubled regular dodecagon

*HY4*

## Problem

Let $P$ be a regular Euclidean dodecagon. Form the doubled polygon $D(P)$ by taking two identical copies of $P$ and identifying corresponding boundary points. Equip $D(P)$ with its intrinsic length metric. It is a topological two-sphere, flat away from the cone points corresponding to the polygon's vertices.

A **bifocal graph** has two vertices $v_1,v_2$, one loop based at each vertex, and one edge joining the vertices. Each vertex has degree three, counting the two ends of its loop separately.

Does $D(P)$ admit an embedded geodesic net modeled on this graph? Every edge must be geodesic away from its graph endpoints, the graph must be embedded without crossings other than its prescribed incidences, and at each vertex the three unit outgoing tangent vectors must sum to zero:

$$
u_1+u_2+u_3=0.
$$

Equivalently, the three incident directions at each vertex must make pairwise angles of $2\pi/3$.

## Solution

**Answer: Yes.**  The doubled regular dodecagon admits an embedded geodesic net of the required bifocal type.

### 1. Literature context

This exact question appears as Question 4.4 in

> Ian Adelstein, Elijah Fromm, Rajiv Nelakanti, Faren Roth, and Supriya Weiss, *Geodesic nets on flat spheres*, **Involve** 18 (2025), 539–546; arXiv:2201.04761; DOI: 10.2140/involve.2025.18.539.

Using Gauss–Bonnet, those authors prove that an embedded bifocal graph on the double of a regular $N$-gon can exist only when $12\mid N$; for $N=12$ the loop faces would have to contain $5,5$ cone points and the remaining face $2$.  They explicitly leave the $12$-gon case open.  The proof below gives the missing construction.  The only general fact used below is the elementary unfolding criterion for geodesics on a doubled convex polygon, which I state and prove.

### 2. Coordinates and the unfolding criterion

Scale $P$ so that its vertices are

$$
a_j=\left(\cos \frac{j\pi}{6},\sin\frac{j\pi}{6}\right),\qquad j=0,\dots,11,
$$

and let $E_j=[a_j,a_{j+1}]$ (indices modulo $12$).  Write $P_+$ and $P_-$ for the two copies of $P$ in $D(P)$.  Points of $P_\pm$ will often be denoted by their coordinates in $P$.

We use the following elementary fact.  Let $\rho_j$ be the Euclidean reflection in the line supporting $E_j$.  Suppose a straight segment in the plane has itinerary $E_{i_1},\dots,E_{i_m}$: its initial point is $x\in P$, its terminal point is $H_m(y)$ where $y\in P$ and

$$
H_0=\mathrm{id},\qquad H_r=\rho_{i_1}\circ\cdots\circ\rho_{i_r},
$$

and the segment crosses $H_{r-1}(E_{i_r})$ in this order, at points lying in the relative interiors of those sides.  Then folding the successive pieces back by $H_{r-1}^{-1}$ gives a geodesic in $D(P)$ from $x\in P_+$ to $y\in P_{(-1)^m}$.  Indeed, each folded piece is a chord of the convex polygon $P$, and across each side the two unfolded copies are mirror images, so the unfolded straight segment becomes locally straight in the glued metric.  Conversely, this is exactly the usual billiard unfolding.

Let

$$
s=\sqrt3,\qquad L=2+s,\qquad d=\frac{1+s}{2}.
$$

The reflections relevant to us are

$$
\rho_4(x,y)=(y-d,x+d),\qquad
\rho_{10}(x,y)=(y+d,x-d),
$$

and a direct calculation gives

$$
F_A:=\rho_{11}\circ\rho_4(x,y)
=\left(\frac{x-sy}{2}+L,\ \frac{sx+y}{2}\right).
$$

In complex notation, $F_A(z)=\omega z+L$, where $\omega=e^{i\pi/3}$.

Let

$$
T(x,y)=(-y,-x),
$$

a reflection symmetry of $P$, and let $\tau$ be the sheet involution of $D(P)$.  Put $S=\tau\circ T$, an isometry of $D(P)$.  Define

$$
u=\frac{14+3s}{26},\qquad
p=(u,-\tfrac12),\qquad p'=T(p)=(\tfrac12,-u),
$$

and

$$
b=\left(\frac{1+s}{4},-\frac{1+s}{4}\right).
$$

The point $b$ is the midpoint of $E_{10}$.  Also

$$
p=\frac{1+3s}{26}a_0+(s-1)b+\frac{51-29s}{26}(0,0),
$$

and all three coefficients are positive (for the last one, $51^2>29^2\cdot3$).  Since the coefficient of the interior point $0$ is positive and $P$ is convex, $p\in\operatorname{int}P$; by the symmetry $T$, also $p'\in\operatorname{int}P$.

Now define two further boundary points

$$
q=\frac1{52}(43s-29,\ 5s-33),\qquad
r=\frac1{26}(2-9s,\ 15+4s),
$$

and let

$$
q'=T(q),\qquad r'=T(r).
$$

Explicitly,

$$
q'=\frac1{52}(33-5s,\ 29-43s),\qquad
r'=\frac1{26}(-15-4s,\ 9s-2).
$$

These lie in the relative interiors of the following sides:

$$
q\in E_{11},\quad r\in E_4,\quad q'\in E_9,\quad r'\in E_4,\quad b\in E_{10}.
$$

For example,

$$
q=(1-\alpha)a_{11}+\alpha a_0,\quad \alpha=\frac{5s-7}{26}\in(0,1),
$$

$$
r=(1-\beta)a_4+\beta a_5,\quad \beta=\frac{6-3s}{13}\in(0,1),
$$

and $T$ sends $E_{11}$ to $E_9$ and reverses the orientation of $E_4$, so $q'\in E_9$ and $r'\in E_4$ have side parameters $1-\alpha$ and $1-\beta$, respectively.  In particular $r\ne r'$.

### 3. The three edges

We now define the graph.

* Let $\alpha$ be the loop based at $p_+$ whose three folded pieces are

$$
p\to q\quad(P_+),\qquad q\to r\quad(P_-),\qquad r\to p\quad(P_+).
$$

* Let $\beta$ be the image $S(\alpha)$, traversed backwards.  Equivalently, its folded pieces are

$$
p'\to r'\quad(P_-),\qquad r'\to q'\quad(P_+),\qquad q'\to p'\quad(P_-).
$$

* Let $\gamma$ be the edge from $p_+$ to $p'_-$ whose folded pieces are

$$
p\to b\quad(P_+),\qquad b\to p'\quad(P_-).
$$

#### Geodesy of the pieces

First consider $\alpha$.  Put

$$
a:=F_A(p)-p=\frac1{26}(45+31s,\ 11+7s).
$$

Let $\rho_j^0$ denote the linear part of $\rho_j$.  A direct substitution gives

$$
q=p+t_1a,\qquad
r=q+t_2\,\rho_{11}^0a,\qquad
p=r+t_3\,\rho_4^0\rho_{11}^0a,
$$

where

$$
t_1=\frac72-2s,\qquad
t_2=\frac{68s-105}{26},\qquad
t_3=\frac{20-8s}{13}.
$$

Each $t_i$ is positive and $t_1+t_2+t_3=1$.  Therefore the three folded pieces above come from one straight segment unfolded with itinerary $E_{11},E_4$, crossing those sides in their relative interiors.  By the unfolding criterion, $\alpha$ is geodesic away from its basepoint.

The edge $\beta$ is geodesic because it is the image of $\alpha$ under the isometry $S$, followed by reversing the orientation of the loop.

For $\gamma$, use $\rho_{10}(x,y)=(y+d,x-d)$.  If $\tilde p'=\rho_{10}(p')$, then

$$
\tilde p'=\left(\frac{-1+10s}{26},-\frac{s}{2}\right),
\qquad
\tilde p'-p=\left(\frac{-15+7s}{26},\frac{1-s}{2}\right),
$$

and

$$
p+\frac12(\tilde p'-p)=b.
$$

Thus the segment from $p$ to $\tilde p'$ crosses $E_{10}$ at its midpoint $b$, and the folded path is $p\to b\to p'$.  Again the unfolding criterion shows that $\gamma$ is geodesic.

All side crossings lie in relative interiors of sides.  Each folded piece is a chord of the strictly convex polygon $P$, and no chord has both endpoints on the same side.  Hence the relative interior of each chord lies in $\operatorname{int}P$; together with the preceding sentence this shows that no edge passes through a cone point.  The two graph vertices $p_+$ and $p'_-$ are interior points, so they are not cone points.

### 4. The balancing condition

Let

$$
C_A=L\omega
$$

be the fixed point of $F_A$.  Since $F_A(z)=\omega z+L$,

$$
F_A(z)=C_A+\omega(z-C_A).
$$

For the second loop, $F_B:=\rho_4\circ\rho_9$.  Because $T\rho_{11}T=\rho_9$, $T\rho_4T=\rho_4$, and $T=T^{-1}$,

$$
F_B=T F_A^{-1}T.
$$

Thus $F_B$ is rotation by $+\pi/3$ about

$$
C_B=T(C_A)=L\,e^{-5\pi i/6}.
$$

Let $G=\rho_{10}$, and let $\sigma(x,y)=(y,x)$ be its linear part.  A direct calculation gives, with

$$
\lambda=\frac{3s-5}{2}>0,
$$

the two identities

$$
G(p')-p=\lambda(p-C_A), \tag{1}
$$

$$
-\sigma\bigl(G(p')-p\bigr)=\lambda(p'-C_B). \tag{2}
$$

Indeed,

$$
G(p')-p=\left(\frac{-15+7s}{26},\frac{1-s}{2}\right),
$$

while

$$
p-C_A=\left(-\frac{6+5s}{13},-(2+s)\right),
$$

and multiplying by $\lambda=(3s-5)/2$ gives exactly the same vector.  Applying $-\sigma$ to that vector and comparing with

$$
p'-C_B=\left(2+s,\frac{6+5s}{13}\right)
$$

gives (2).

At $p$, write $R=(p-C_A)/|p-C_A|$.  Since

$$
\omega-1=\omega^2,\qquad -\omega^{-1}(\omega-1)=\omega^4,
$$

the two outgoing unit vectors of the loop $\alpha$ at $p$ are

$$
\omega^2R,\qquad \omega^4R.
$$

By (1), the outgoing unit vector of $\gamma$ at $p$ is $R$.  Therefore

$$
R+\omega^2R+\omega^4R=(1+\omega^2+\omega^4)R=0.
$$

At $p'$, write $R'=(p'-C_B)/|p'-C_B|$.  The loop $\beta$ has outgoing unit vectors $\omega^2R'$ and $\omega^4R'$.  The outgoing unit vector of $\gamma$ from $p'$ back toward $p$ is the linear part $\sigma$ applied to the terminal reverse vector, namely

$$
\frac{-\sigma(G(p')-p)}{|G(p')-p|}=R'
$$

by (2).  Hence again the three unit vectors sum to

$$
R'+\omega^2R'+\omega^4R'=0.
$$

So the net is balanced at both graph vertices.

### 5. Embeddedness

The balance just proved implies that the three incident segments at $p$ are pairwise at angle $2\pi/3$; by symmetry the same is true at $p'$.  Thus incident segments meet only at the corresponding graph vertex.

It remains to exclude non-prescribed intersections.  First look at the positive sheet.  Its four relevant planar segments are

$$
[p,q],\quad [p,r],\quad [q',r'],\quad [p,b].
$$

Their $x$-coordinates satisfy

$$
x(q')<x(b)<x(p)<x(q),
$$

namely

$$
\frac{33-5s}{52}<\frac{13+13s}{52}<\frac{28+6s}{52}<\frac{43s-29}{52}.
$$

Hence $[q',r']$ is disjoint from both $[p,b]$ and $[p,q]$, since its $x$-range ends at $x(q')$ while those two $x$-ranges begin at $x(b)$.

The remaining positive-sheet pair $[p,r]$ and $[q',r']$ is parallel.  Both lines have slope

$$
\frac23-s,
$$

and their intercepts are

$$
c_{pr}=\frac{18s-20}{39},\qquad
c_{q'r'}=\frac{-6-5s}{39}.
$$

Their difference is

$$
c_{pr}-c_{q'r'}=\frac{23s-14}{39}>0,
$$

so these two segments are distinct parallel segments and do not meet.

This proves that there are no unintended intersections on $P_+$.  The isometry $S=\tau T$ carries the positive-sheet configuration to the negative-sheet configuration, interchanging the two loops and the two halves of the bridge; hence there are no unintended intersections on $P_-$ either.

Finally, the two sheets meet only over $\partial P$.  Each folded planar piece is a chord of the strictly convex polygon $P$.  Such a chord meets $\partial P$ only at its listed endpoint or endpoints, unless the whole chord lies in a side; none of our chords does.  The boundary points $q,r,q',r',b$ are all distinct; for instance $r$ and $r'$ have parameters $\beta$ and $1-\beta$ on $E_4$, with $\beta\ne\frac12$.  Hence the only common points of a positive-sheet piece and a negative-sheet piece are the points where the sheet label changes along a single edge: $q,r$ for $\alpha$, $r',q'$ for $\beta$, and $b$ for $\gamma$.  These correspond to single parameter values of those edges, not to crossings.  Therefore there are no further intersections between the sheets at the gluing circle.

Thus the three edges form an embedded graph homeomorphic to the bifocal graph: two loops based at $p_+$ and $p'_-$, joined by one edge $\gamma$.  The only graph vertices are $p_+$ and $p'_-$, and at each of them the three unit tangent vectors are $120^\circ$ apart and sum to zero.

Therefore $D(P)$ admits an embedded geodesic net modeled on the bifocal graph.  This answers the dodecagon question affirmatively.

## Source

Ian Adelstein, Elijah Fromm, Rajiv Nelakanti, Faren Roth, and Supriya Weiss, *Geodesic nets on flat spheres*, **arXiv:2201.04761v2**, **Question 4.4, p. 5**. A geodesic net is defined in Definition 1.1, p. 1; the doubled polygon and the bifocal graph are described on p. 2 and in Figure 3.

Published in **Involve 18(3) (2025), 539–546**. The question number and PDF page above refer to the cited arXiv version.

[Question 4.4 (PDF, p. 5)](https://arxiv.org/pdf/2201.04761v2#page=5) · [arXiv:2201.04761v2](https://arxiv.org/abs/2201.04761v2) · [Journal article](https://doi.org/10.2140/involve.2025.18.539)
