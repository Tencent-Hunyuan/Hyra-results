# HYM022 · Maximum minimum width of four nonseparable unit disks

*HY4*

## Problem

Let $D_1,\ldots,D_4$ be closed unit disks in $\mathbb R^2$. Assume that no line disjoint from all four disks separates them into two nonempty subfamilies. The disks are allowed to overlap. Put

$$
C=\operatorname{conv}(D_1\cup\cdots\cup D_4).
$$

Determine the largest possible minimum width of $C$, namely the largest possible value of

$$
w(C)=\min_{u\in S^1}\left(
\max_{z\in C}\langle z,u\rangle-
\min_{z\in C}\langle z,u\rangle
\right),
$$

where $S^1$ is the Euclidean unit circle.

## Solution

The largest possible value is

$$
\boxed{5}.
$$

**Literature note.** The hypothesis is Hadwiger's non-separability condition for a finite family of convex sets; see H. Hadwiger, *Nonseparable Convex Systems*, Amer. Math. Monthly **54** (1947), 583–585, and the recent discussion by K. Bezdek and Zs. Lángi, *On separability in discrete geometry*, arXiv:2407.20169. Those references are useful context, but the proof below is self-contained and does not invoke any theorem from them.

---

### 1. Reduction to the four centers

Let $x_i$ be the center of $D_i$, and let $B$ denote the closed unit disk centered at the origin. Put

$$
K=\operatorname{conv}\{x_1,x_2,x_3,x_4\}.
$$

Since Minkowski sum with a convex set commutes with taking convex hulls,

$$
C=\operatorname{conv}\bigcup_{i=1}^4 (x_i+B)=K+B.
$$

For every $u\in S^1$,

$$
h_{K+B}(u)=h_K(u)+h_B(u)=h_K(u)+1,
$$

and similarly the minimum of $\langle\cdot,u\rangle$ on $K+B$ equals the minimum on $K$ minus $1$. Hence

$$
w(C)=w(K)+2. \tag{1}
$$

It remains to prove that $w(K)\le 3$, and that equality is attainable.

We shall use the following elementary reformulation of the hypothesis. For $u\in S^1$, write

$$
p_i=\langle x_i,u\rangle,\qquad p_{(1)}\le p_{(2)}\le p_{(3)}\le p_{(4)}.
$$

Then the hypothesis is equivalent to

$$
p_{(j+1)}-p_{(j)}\le 2\qquad (j=1,2,3), \tag{2}
$$

for every $u\in S^1$.

Indeed, the projection of $D_i$ onto the $u$-axis is the interval
$[p_i-1,p_i+1]$. A line $\langle z,u\rangle=t$ disjoint from all four disks and separating them exists exactly when $t$ lies in a gap between two consecutive such intervals and is between the projections of the disks; this is possible exactly when some consecutive center projections differ by $>2$. A gap of exactly $2$ only allows a common tangent, which meets the closed disks, so it is allowed. Thus (2) holds.

---

### 2. Upper bound for $K$

If $K$ is not two-dimensional, then $w(K)=0$, so assume that $K$ is a polygon. It has either $3$ or $4$ vertices.

#### Case 1: $K$ has three vertices

Let its vertices be $A_1,A_2,A_3$, and let the remaining center be

$$
P=\lambda_1A_1+\lambda_2A_2+\lambda_3A_3,
\qquad \lambda_i\ge0,\quad \lambda_1+\lambda_2+\lambda_3=1.
$$

Let $h_i$ be the altitude from $A_i$ to the opposite side. Suppose, for contradiction, that $w(K)>3$. Then in particular $h_i>3$ for each $i$, because the width in the direction perpendicular to the side opposite $A_i$ equals $h_i$.

Consider the direction perpendicular to $A_2A_3$, oriented toward $A_1$. The four projected centers have values

$$
0,\ 0,\ \lambda_1h_1,\ h_1.
$$

By (2),

$$
(1-\lambda_1)h_1\le2.
$$

Since $h_1>3$, this gives $\lambda_1>1/3$. Similarly,

$$
\lambda_2>1/3,\qquad \lambda_3>1/3.
$$

This contradicts $\lambda_1+\lambda_2+\lambda_3=1$. Hence $w(K)\le3$ in this case.

#### Case 2: $K$ has four vertices

Label the vertices in cyclic order as $V_1,V_2,V_3,V_4$. Let $O$ be the intersection point of the diagonals $V_1V_3$ and $V_2V_4$. Translate so that $O=0$. There are positive numbers $a,b,c,d$ and unit vectors $p,q$ such that

$$
V_1=-ap,\qquad V_3=cp,\qquad V_2=-bq,\qquad V_4=dq.
$$

Let $\theta\in(0,\pi)$ be the angle between $p$ and $q$, and put $s=\sin\theta$.

Apply (2) in the direction perpendicular to $V_1V_3$, oriented so that $q$ has positive projection. The projected values are

$$
-bs,\ 0,\ 0,\ ds,
$$

so

$$
bs\le2,\qquad ds\le2.
$$

Applying (2) in the direction perpendicular to $V_2V_4$ similarly gives

$$
as\le2,\qquad cs\le2.
$$

Thus

$$
a,b,c,d\le \frac2s. \tag{3}
$$

Now set

$$
\sigma=\sin\frac\theta2,\qquad \tau=\cos\frac\theta2.
$$

Consider the two unit directions

$$
u_+=\frac{p+q}{2\tau},\qquad u_-=\frac{p-q}{2\sigma}.
$$

For $u_+$, the four projections are

$$
-a\tau,\ -b\tau,\ c\tau,\ d\tau,
$$

and hence

$$
w(K,u_+)=\tau\bigl(\max(a,b)+\max(c,d)\bigr)
 \le \tau\left(\frac2s+\frac2s\right)
 =\frac{4\tau}{s}
 =\frac{2}{\sigma}. \tag{4}
$$

For $u_-$, the projections are

$$
-a\sigma,\ b\sigma,\ c\sigma,\ -d\sigma,
$$

so

$$
w(K,u_-)=\sigma\bigl(\max(b,c)+\max(a,d)\bigr)
 \le \frac{4\sigma}{s}
 =\frac{2}{\tau}. \tag{5}
$$

At least one of $\sigma,\tau$ is at least $1/\sqrt2$. Therefore, from (4) and (5),

$$
w(K)\le \min\left\{\frac2\sigma,\frac2\tau\right\}\le2\sqrt2<3.
$$

So the quadrilateral case is strictly below $3$.

Combining the two cases, we have proved

$$
w(K)\le3. \tag{6}
$$

By (1),

$$
w(C)\le5.
$$

---

### 3. Sharpness

Take the four centers

$$
v_1=(-2,0),\qquad
v_2=(1,\sqrt3),\qquad
v_3=(1,-\sqrt3),\qquad
v_4=(0,0).
$$

Thus $v_1,v_2,v_3$ form an equilateral triangle of side length $2\sqrt3$, altitude $3$, and $v_4$ is its centroid.

First verify the non-separation hypothesis. Fix $u\in S^1$, and write

$$
a_i=\langle v_i,u\rangle\qquad (i=1,2,3).
$$

Because $v_1+v_2+v_3=0$ and

$$
v_1v_1^{T}+v_2v_2^{T}+v_3v_3^{T}=6I,
$$

we have

$$
a_1+a_2+a_3=0,\qquad a_1^2+a_2^2+a_3^2=6. \tag{7}
$$

Let $a\le b\le c$ be the ordered triple $a_1,a_2,a_3$. The fourth projection is $0$. From $a+b=-c$,

$$
a^2+b^2\ge \frac{(a+b)^2}{2}=\frac{c^2}{2},
$$

so $6\ge \frac32c^2$, hence $c\le2$. Similarly, using $b+c=-a$, we get $-a\le2$.

If $b\le0$, the four ordered projections are $a,b,0,c$. Their consecutive gaps are at most $2$, because

$$
b-a\le -a-b=c\le2,\qquad
-b\le \frac c2\le1,\qquad
c\le2.
$$

If $b\ge0$, the ordered projections are $a,0,b,c$. Their consecutive gaps are at most $2$, because

$$
-a\le2,\qquad
b\le \frac{-a}{2}\le1,\qquad
c-b\le c+b=-a\le2.
$$

Thus (2) holds for every $u$, so by the equivalence proved in Section 1 the four unit disks satisfy the hypothesis.

It remains to compute $w(K)$ for this configuration, where $K=\operatorname{conv}\{v_1,v_2,v_3\}$. In the notation above, the width in direction $u$ is $c-a$, since $0$ lies between $a$ and $c$. We show $c-a\ge3$. Put

$$
x=-a,\qquad z=c,\qquad R=x+z=c-a.
$$

Then $b=x-z$, and the inequalities $a\le b\le c$ give $z\le2x$ and $x\le2z$. Hence $x,z\in[R/3,2R/3]$, so $xz\ge 2R^2/9$. Using (7),

$$
6=x^2+z^2+(x-z)^2
  =2R^2-6xz
  \le 2R^2-6\cdot\frac{2R^2}{9}
  =\frac23R^2.
$$

Therefore $R\ge3$ for every direction. In the horizontal direction $u=(1,0)$, the projections are $-2,1,1,0$, so the width is $3$. Hence

$$
w(K)=3.
$$

Finally, by (1),

$$
w(C)=w(K)+2=3+2=5.
$$

Together with the upper bound $w(C)\le5$, this proves that the largest possible minimum width is

$$
\boxed{5}.
$$

---

### References cited for context

1. H. Hadwiger, *Nonseparable Convex Systems*, Amer. Math. Monthly **54** (1947), 583–585.
2. K. Bezdek and Zs. Lángi, *On separability in discrete geometry*, arXiv:2407.20169 (2024; revised 2025).

## Source

K. Bezdek and Z. Lángi, *On separability in discrete geometry*, **arXiv:2407.20169v2**, §2.2, Problem 2, p. 5. This is the minimum-width part specialized to $d=2$, $n=4$, and $K=B^2$, the Euclidean unit disk. It is a specialization of the general published question, not a separately stated four-disk problem in the source.

[Problem 2 (PDF, p. 5)](https://arxiv.org/pdf/2407.20169v2#page=5) · [arXiv:2407.20169v2](https://arxiv.org/abs/2407.20169v2)
