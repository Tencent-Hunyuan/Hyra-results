# HYM031 · From planar projection isoperimetric quotients to a spatial quotient

*HY4*

## Problem

Let $K\subset\mathbb R^3$ be a compact convex set with nonempty interior. For $u\in S^2$, write $K\mid u^\perp$ for the orthogonal projection of $K$ onto the plane $u^\perp$.

Suppose that a real constant $c$ satisfies

$$
\frac{4\pi\,\operatorname{area}(K\mid u^\perp)}
{\operatorname{perim}(K\mid u^\perp)^2}\ge c
\qquad\text{for every }u\in S^2.
$$

Must it follow that

$$
\frac{36\pi\,\operatorname{vol}_3(K)^2}
{\operatorname{area}(\partial K)^3}\ge c?
$$

Equivalently, in the intrinsic-volume notation of the source, the question asks whether

$$
\frac{\pi\lambda_2(K\mid u^\perp)}{V_1(K\mid u^\perp)^2}\ge c
\quad\text{for all }u\in S^2
\quad\Longrightarrow\quad
\frac{9\pi\lambda_3(K)^2}{2V_2(K)^3}\ge c.
$$

Here $\lambda_d$ is $d$-dimensional volume, $V_1$ of a planar convex body is half its perimeter, and $V_2(K)$ is half the surface area of $K$.

## Solution

**Answer: No.**

The argument below is self-contained: no external theorem is needed. The literature closest to the question (found by searching projection/isoperimetric-quotient, intrinsic-volume-ratio, section, and projection-body literature) concerns different questions; see the literature note at the end.

Let

$$
C=\left[-\frac12,\frac12\right]^3\subset\mathbb R^3
$$

be the unit cube. We shall show that with

$$
c=\frac{\pi}{5},
$$

every planar orthogonal projection of $C$ satisfies the hypothesis, while $C$ itself violates the desired conclusion.

For $u=(u_1,u_2,u_3)\in S^2$, let $P$ denote orthogonal projection onto $u^\perp$, write $v_i=Pe_i$, and set

$$
a_i=|u_i|,\qquad s=\sum_{i=1}^3a_i,\qquad T=\sum_{i=1}^3\sqrt{1-a_i^2}.
$$

Since $C$ is a translate of the Minkowski sum of the three centered coordinate segments,

$$
C\mid u^\perp=\sum_{i=1}^3\left[-\frac12v_i,\frac12v_i\right].
$$

We use two elementary identities for such a planar zonotope $Z=\sum_{i=1}^3[-\frac12v_i,\frac12v_i]$:

$$
\operatorname{area}(Z)=\sum_{1\le i<j\le3}|\det(v_i,v_j)|,
\qquad
\operatorname{perim}(Z)=2\sum_{i=1}^3\|v_i\|.
$$

For completeness: the perimeter formula follows by first combining collinear generators (centered collinear intervals add, and their lengths add) and then, after replacing generators by their negatives if necessary and ordering by angle, observing that the boundary edge vectors are $v_1,v_2,v_3,-v_1,-v_2,-v_3$. The area formula follows by adding one segment at a time: if $v_m=\ell e_1$, then adding $[-\frac12v_m,\frac12v_m]$ increases area by

$$
\ell\cdot \operatorname{length}\bigl(\operatorname{proj}_{e_2} Z'\bigr)
=\sum_{i<m}|\det(v_i,v_m)|.
$$

Now compute the relevant invariants of $C\mid u^\perp$. We have

$$
\|v_i\|^2=1-u_i^2=1-a_i^2.
$$

Also $v_i\cdot v_j=-u_i u_j$ for $i\ne j$. Hence, for $\{i,j,k\}=\{1,2,3\}$,

$$
\begin{aligned}
|\det(v_i,v_j)|^2
&=\|v_i\|^2\|v_j\|^2-(v_i\cdot v_j)^2\\
&=(1-u_i^2)(1-u_j^2)-u_i^2u_j^2\\
&=1-u_i^2-u_j^2=u_k^2.
\end{aligned}
$$

Thus

$$
\operatorname{area}(C\mid u^\perp)=a_1+a_2+a_3=s,
\qquad
\operatorname{perim}(C\mid u^\perp)=2T.
$$

Therefore the planar quotient is

$$
Q_2(u):=\frac{4\pi\operatorname{area}(C\mid u^\perp)}
{\operatorname{perim}(C\mid u^\perp)^2}
=\frac{\pi s}{T^2}.
$$

We now prove a uniform lower bound for $Q_2(u)$. Since $\sum a_i^2=1$,

$$
1\le s\le \sqrt3.
$$

Moreover,

$$
\begin{aligned}
T^2
&=\left(\sum_i\sqrt{1-a_i^2}\right)^2\\
&=2+2\sum_{1\le i<j\le3}\sqrt{(1-a_i^2)(1-a_j^2)}.
\end{aligned}
$$

For $\{i,j,k\}=\{1,2,3\}$,

$$
\sqrt{(1-a_i^2)(1-a_j^2)}
=\sqrt{a_k^2+a_i^2a_j^2}
\le a_k+a_i a_j.
$$

Let $p=\sum_{i<j}a_i a_j$. Summing the preceding inequality gives

$$
T^2\le 2+2(s+p).
$$

Since $s^2=\sum a_i^2+2p=1+2p$, we get

$$
T^2\le 2+2s+2p=(s+1)^2.
$$

For $1\le s\le\sqrt3$, one has $(s+1)^2\le 5s$: equivalently $s^2-3s+1\le0$, whose roots are $(3\pm\sqrt5)/2$, lying on either side of $[1,\sqrt3]$. Consequently,

$$
T^2\le 5s.
$$

Hence, for every $u\in S^2$,

$$
Q_2(u)=\frac{\pi s}{T^2}\ge \frac{\pi}{5}=c.
$$

So the hypothesis holds for $K=C$ and $c=\pi/5$.

On the other hand,

$$
\operatorname{vol}_3(C)=1,\qquad \operatorname{area}(\partial C)=6,
$$

so

$$
Q_3(C):=\frac{36\pi\operatorname{vol}_3(C)^2}
{\operatorname{area}(\partial C)^3}
=\frac{36\pi}{6^3}
=\frac{\pi}{6}.
$$

But

$$
\frac{\pi}{6}<\frac{\pi}{5}=c.
$$

Thus the conclusion fails. Therefore the stated implication is false.

Equivalently, in the intrinsic-volume notation of the question, for the cube $\lambda_3(C)=1$ and $V_2(C)=3$, so

$$
\frac{9\pi\lambda_3(C)^2}{2V_2(C)^3}=\frac{\pi}{6},
$$

while for every $u$,

$$
V_1(C\mid u^\perp)=T,\qquad \lambda_2(C\mid u^\perp)=s,
$$

and the computation above gives

$$
\frac{\pi\lambda_2(C\mid u^\perp)}{V_1(C\mid u^\perp)^2}
=\frac{\pi s}{T^2}\ge \frac{\pi}{5}.
$$

So the intrinsic-volume version is also refuted.

### Literature note (context only)

The closest sources located were G. D. Chakerian, “Is a Body Spherical if all its Projections have the Same I.Q.?”, *Amer. Math. Monthly* 77 (1970), 989–992, DOI 10.1080/00029890.1970.11992647, and H. T. Croft, K. J. Falconer and R. K. Guy, *Unsolved Problems in Geometry*, Springer, 1991, DOI 10.1007/978-1-4612-0963-8. They discuss related but different projection/section isoperimetric-quotient questions. No result from these references is used above; the counterexample is verified directly from the definitions.

## Source

Richard J. Gardner, *Geometric Tomography*, **second edition**, Encyclopedia of Mathematics and its Applications **58**, Cambridge University Press, **2006**, Chapter 4, “Projection bodies and volume inequalities,” **Problem 4.3, p. 180**, referring to Theorem 4.3.11 and Notes 4.11 and 7.11. ISBN: **978-0-521-86680-4**.

[Publisher's book page](https://www.cambridge.org/9780521866804)
