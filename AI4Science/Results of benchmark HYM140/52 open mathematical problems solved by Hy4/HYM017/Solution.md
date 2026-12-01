# HYM017 · Banach–Mazur distances from a parallelogram to regular even-gons

*HY4*

## Problem

For origin-symmetric convex bodies $K,L\subset\mathbb R^2$, use the multiplicative Banach–Mazur distance

$$
\delta_{BM}(K,L)=\inf\{\lambda\ge1:A(K)\subseteq L\subseteq\lambda A(K),\ A\text{ invertible linear}\}.
$$

Let $P_n$ be a regular $n$-gon centered at the origin. Prove or disprove the following two identities, for every integer $j\ge1$:

**(a) Regular $(8j+2)$-gons:**

$$
\delta_{BM}(P_4,P_{8j+2})
=\frac12\sec\!\left(\frac{2j\pi}{8j+2}\right)
+\cos\!\left(\frac{2j\pi}{8j+2}\right).
$$

**(b) Regular $(8j+6)$-gons:**

$$
\delta_{BM}(P_4,P_{8j+6})
=\sin\!\left(\frac{(2j+2)\pi}{8j+6}\right)
\csc\!\left(\frac{(4j+2)\pi}{8j+6}\right)
+\cos\!\left(\frac{(2j+2)\pi}{8j+6}\right).
$$

## Solution

The two proposed identities are true.

For context, M. Lassak, *Banach–Mazur Distance from the Parallelogram to the Affine-Regular Hexagon and Other Affine-Regular Even-Gons*, Results Math. **76** (2021), Paper No. 62, DOI `10.1007/s00025-021-01368-8`, proved the upper inequalities in the two cases below and stated equality as a conjecture. The argument below is self-contained; in particular, it proves the missing lower bounds.

### 1. Notation and a uniform form of the claimed value

All centered regular $n$-gons of a fixed $n$ are related by rotations, and the Banach–Mazur distance is unchanged if either argument is replaced by an invertible linear image. We shall therefore choose convenient orientations. Put

$$
Q=P_4=\operatorname{conv}\{\pm e_1,\pm e_2\}.
$$

For the main orientation used in Sections 2–3, let

$$
K=P_n=\{x:\ |u_\theta\cdot x|\le c\ \text{for all }\theta\in \mathcal O\},\qquad
u_\theta=(\cos\theta,\sin\theta),
$$

where

$$
\beta=\frac{\pi}{n},\qquad c=\cos\beta,\qquad s=\sin\beta,\qquad
\mathcal O=\{(2\ell+1)\beta:\ell=0,\dots,n-1\}.
$$

Thus the vertices of $K$ are $u_{2\ell\beta}$.

We only need $n=8j+2$ or $n=8j+6$, with $j\ge1$. Define

$$
a=\begin{cases}
\dfrac{2j\pi}{8j+2}=2j\beta,& n=8j+2,\\[1ex]
\dfrac{(2j+2)\pi}{8j+6}=(2j+2)\beta,& n=8j+6.
\end{cases}
$$

In both cases

$$
\sin 2a=c. \tag{1.1}
$$

Indeed, if $n=8j+2$, then $2a=\pi/2-\beta$, while if $n=8j+6$, then $2a=\pi/2+\beta$.

Set

$$
C_n:=\cos a+\frac1{2\cos a}. \tag{1.2}
$$

This is exactly the right-hand side in both parts of the problem. For $n=8j+2$, this is immediate. For $n=8j+6$,

$$
\frac{(4j+2)\pi}{8j+6}=(4j+2)\beta=\frac\pi2-\beta,
$$

so

$$
\sin a\,\csc\!\left(\frac{(4j+2)\pi}{8j+6}\right)
=\frac{\sin a}{\cos\beta}
=\frac{\sin a}{\sin2a}
=\frac1{2\cos a}
$$

by (1.1).

We also define the “other” adjacent angle

$$
b=\begin{cases}
a+2\beta,& n=8j+2,\\
a-2\beta,& n=8j+6.
\end{cases} \tag{1.3}
$$

Equivalently, for $\varepsilon=1$ when $n=8j+2$ and $\varepsilon=-1$ when $n=8j+6$,

$$
b=a+2\varepsilon\beta,\qquad 2\cos^2a=1+\varepsilon s. \tag{1.4}
$$

Both $a$ and $b$ lie in $(0,\pi/2)$, and

$$
\max(a,b)+\beta\le \frac\pi2. \tag{1.5}
$$

Also, since $j\ge1$,

$$
s<\frac13\quad(n=8j+2),\qquad s<\frac14\quad(n=8j+6). \tag{1.6}
$$

### 2. Duality reduction

Because $n/2$ is odd, rotating $K$ by $\pi/2$ sends vertices to side directions and conversely. Hence

$$
K^\circ=\frac1c\,R_{\pi/2}K, \tag{2.1}
$$

where $R_{\pi/2}(x,y)=(-y,x)$.

Let $p,q\in K$ be linearly independent, and set

$$
P=\operatorname{conv}\{\pm p,\pm q\}=A(Q),
$$

where $A$ has columns $p,q$. Write $D=|\det(p,q)|$. We compute the smallest $\lambda$ for which $K\subset \lambda P$.

Put $d=\det(p,q)$, so $D=|d|$. Let $p^*,q^*$ be the dual basis of $p,q$. Then

$$
p^*=-\frac{R_{\pi/2}q}{d},\qquad q^*=\frac{R_{\pi/2}p}{d}.
$$

The polar of $P$ is the parallelogram with vertices $\pm p^*\pm q^*$. Therefore

$$
K\subset\lambda P
\iff
P^\circ\subset \lambda K^\circ
\iff
\lambda\ge
\max\{h_K(p^*+q^*),h_K(p^*-q^*)\}.
$$

Since

$$
p^*+q^*=\frac{R_{\pi/2}(p-q)}d,\qquad
p^*-q^*=-\frac{R_{\pi/2}(p+q)}d,
$$

the identity $h_K(-v)=h_K(v)$ gives

$$
\lambda(P)=
\frac{\max\{h_K(R_{\pi/2}(p-q)),h_K(R_{\pi/2}(p+q))\}}D.
$$

By (2.1),

$$
h_K(R_{\pi/2}z)=\|R_{\pi/2}z\|_{K^\circ}
=c\,\|R_{\pi/2}z\|_{R_{\pi/2}K}
=c\,\|z\|_K
=\max_{\eta\in\mathcal O}|u_\eta\cdot z|.
$$

Using $\max(|A-B|,|A+B|)=|A|+|B|$, we obtain the exact formula

$$
\lambda(P)=
\Lambda(p,q):=
\frac{\max_{\eta\in\mathcal O}\bigl(|u_\eta\cdot p|+|u_\eta\cdot q|\bigr)}
{|\det(p,q)|}. \tag{2.2}
$$

Consequently,

$$
\delta_{BM}(P_4,K)=\inf_{\substack{p,q\in K\\ \det(p,q)\ne0}}\Lambda(p,q). \tag{2.3}
$$

Finally note the following monotonicity. For $\alpha,\gamma\ge1$,

$$
\Lambda(\alpha p,\gamma q)
=
\max_{\eta\in\mathcal O}
\left(
\frac{|u_\eta\cdot p|}{\gamma}
+
\frac{|u_\eta\cdot q|}{\alpha}
\right)\frac1{|\det(p,q)|}
\le \Lambda(p,q). \tag{2.4}
$$

Thus, in proving a lower bound, we may radially enlarge $p$ until it reaches $\partial K$.

### 3. The key lower-bound lemma

After enlarging $p$ and rotating the whole configuration by a symmetry of $K$, we may assume that $p$ lies on the side with outward normal $(1,0)$. In these new coordinates the side normals are $2\beta\mathbb Z$, and

$$
K=\{(x,y):\ |x\cos\theta+y\sin\theta|\le c\ \text{for all }\theta\in2\beta\mathbb Z\}.
$$

By the definitions of $a,b$, both $a$ and $b$ belong to $2\beta\mathbb Z$. We write

$$
p=(c,t),\qquad |t|\le s.
$$

Replacing $q$ by $-q$ does not change $\Lambda$, so write $q=(x,y)$ with $x\ge0$. Then $x\le c$. Since $\pi/2-\beta\in2\beta\mathbb Z$, we also have the top-side inequality

$$
sx+cy\le c. \tag{3.1}
$$

The next lemma proves the desired lower bound.

#### Lemma 3.1

With the notation above,

$$
\max_{\theta\in\{\pm a,\pm b\}}
\bigl(|u_\theta\cdot p|+|u_\theta\cdot q|\bigr)
\ge C_n\,|\det(p,q)|. \tag{3.2}
$$

#### Proof

Inside this proof write

$$
A=\cos a,\quad U=\sin a,\quad B=\cos b,\quad V=\sin b,\quad \Gamma=C_n.
$$

Let $\varepsilon=1$ for $n=8j+2$ and $\varepsilon=-1$ for $n=8j+6$, so $b=a+2\varepsilon\beta$. From (1.1) and (1.4),

$$
c=2AU,\qquad \Gamma c=U+cA, \tag{3.3}
$$

and a direct addition-formula computation gives

$$
B=A(1-2\varepsilon s),\qquad V=U(1+2\varepsilon s). \tag{3.4}
$$

Hence also

$$
\Gamma c-cB-V=2s^2U,\qquad
\Gamma-\frac Vc=\frac{U^2}{A}. \tag{3.5}
$$

We shall use the following two elementary consequences of (1.6):

$$
A-\Gamma s>0,\qquad A(1+s)-\Gamma s>0. \tag{3.6}
$$

Indeed, after multiplication by $2A>0$, these are respectively

$$
(1+\varepsilon s)(1-s)-s>0,
$$

and

$$
(1+\varepsilon s)(1+s)-s(2+\varepsilon s)>0.
$$

The first is $1-s-s^2>0$ if $\varepsilon=1$, and $1-3s+s^2>0$ if $\varepsilon=-1$; the second is $1>0$ if $\varepsilon=1$, and $1-2s>0$ if $\varepsilon=-1$. These hold by (1.6).

The assertion is invariant under reflection $(t,y)\mapsto(-t,-y)$, which keeps $x$ fixed and preserves both sides of (3.2). We may therefore assume

$$
y\ge0. \tag{3.7}
$$

Because of (1.5),

$$
u_{\pm\theta}\cdot p=c\cos\theta\pm t\sin\theta\ge c\cos\theta-s\sin\theta
=\cos(\theta+\beta)\ge0
$$

for $\theta=a,b$. Thus, for each $\theta\in\{a,b\}$,

$$
\max_{\sigma=\pm1}
\bigl(|u_{\sigma\theta}\cdot p|+|u_{\sigma\theta}\cdot q|\bigr)
=
\max_{r=\pm1}
\left\{(c+rx)\cos\theta+|t+ry|\sin\theta\right\}.
$$

Therefore the left-hand side of (3.2) equals

$$
M=\max_{\theta\in\{a,b\}}
\max\left\{
(c+x)\cos\theta+|t+y|\sin\theta,\,
(c-x)\cos\theta+|t-y|\sin\theta
\right\}. \tag{3.8}
$$

We prove $M\ge \Gamma|cy-tx|$.

---

##### Case 1: $t\ge0$

Then, since $x,y\ge0$,

$$
(c+x)\cos\theta+(t+y)\sin\theta
\ge
(c-x)\cos\theta+|t-y|\sin\theta,
$$

so $M\ge F_a$, where

$$
F_a=(c+x)A+(t+y)U.
$$

Let $D=cy-tx$.

If $D\ge0$, then by $y\le1$, which follows from (3.1),

$$
\begin{aligned}
F_a-\Gamma D
&=(c+x)A+(t+y)U-\Gamma(cy-tx)\\
&=A(c(1-y)+x)+t(U+\Gamma x)\ge0.
\end{aligned}
$$

Here we used $\Gamma c-U=cA$ from (3.3).

If $D<0$, then $x>0$ and $t\in[cy/x,s]$. Consider

$$
E(t)=F_a-\Gamma(tx-cy).
$$

This is affine in $t$. If its slope $U-\Gamma x$ is nonnegative, then $E(t)\ge E(cy/x)=F_a\ge0$. If its slope is negative, then $E(t)\ge E(s)$, and

$$
\begin{aligned}
E(s)
&=(c+x)A+(s+y)U-\Gamma(sx-cy)\\
&=(cA+sU)+x(A-\Gamma s)+y(U+\Gamma c)\ge0
\end{aligned}
$$

by (3.6). Thus Case 1 is proved.

---

##### Case 2: $t=-u$, $0\le u\le s$

Now

$$
|\det(p,q)|=cy+ux.
$$

For $\theta\in\{a,b\}$, set

$$
G_\theta=
\max\left\{
(c+x)\cos\theta+|y-u|\sin\theta,\,
(c-x)\cos\theta+|y+u|\sin\theta
\right\}.
$$

Since $y,u\ge0$, one checks directly that

$$
G_\theta
=
c\cos\theta+\max(y,u)\sin\theta
+\left|x\cos\theta-\min(y,u)\sin\theta\right|. \tag{3.9}
$$

From (3.3) and (3.5),

$$
\Gamma c>\sin\theta\qquad(\theta=a,b). \tag{3.10}
$$

Hence, for fixed $x,u$, the function

$$
G_\theta-\Gamma(cy+ux)
$$

is decreasing in $y\ge0$: on $0\le y<u$ its slope lies between $-\Gamma c-\sin\theta$ and $-\Gamma c+\sin\theta$, and on $y>u$ its slope is $\sin\theta-\Gamma c$.

By (3.1),

$$
y\le y_0:=1-\frac{s}{c}x.
$$

Since $x\le c$ and $s<1/2$,

$$
y_0\ge1-s>u.
$$

It is therefore enough to prove

$$
\max\{E_a,E_b\}\ge0,
$$

where

$$
E_\theta:=G_\theta(x,y_0)-\Gamma(cy_0+ux).
$$

Using $y_0=1-sx/c$, (3.3) and (3.5), we get

$$
E_a=|xA-uU|+x(As-\Gamma u), \tag{3.11}
$$

and, with

$$
R_0:=2s^2U,\qquad \kappa:=\frac{sU^2}{A},
$$

$$
E_b=|xB-uV|-R_0+x(\kappa-\Gamma u). \tag{3.12}
$$

If $E_a\ge0$, we are done. Suppose $E_a<0$. Then necessarily $x>0$ and

$$
u>u_0:=\frac{As}{\Gamma}
=\frac{s(1+\varepsilon s)}{2+\varepsilon s}. \tag{3.13}
$$

Moreover (3.11) gives

$$
r_-<x<r_+,
$$

where

$$
r_-=\frac{uU}{A(1-s)+\Gamma u},\qquad
r_+=\frac{uU}{A(1+s)-\Gamma u}. \tag{3.14}
$$

The denominator of $r_+$ is positive by (3.6).

We now separate the two congruences.

---

###### Subcase $n=8j+2$ ($\varepsilon=1$)

Here $B=A(1-2s)$ and $V=U(1+2s)$. For $u>u_0$,

$$
uV-R_0
=
U\bigl(u(1+2s)-2s^2\bigr)>0,
$$

because at $u=u_0=s(1+s)/(2+s)$ the bracket equals $s(1-s)/(2+s)>0$. Also

$$
B+\Gamma u-\kappa>0;
$$

indeed

$$
A(B-\kappa)
=A^2(1-2s)-sU^2
=\frac{1-2s-s^2}{2}>0
$$

by $s<1/3$.

A direct expansion gives

$$
\begin{aligned}
&\bigl(u(1+2s)-2s^2\bigr)\bigl(A(1+s)-\Gamma u\bigr)
-u\bigl(B+\Gamma u-\kappa\bigr)\\
&\qquad =
-2A(u-s)\bigl((2+s)u-s(1+s)\bigr)\ge0,
\end{aligned}
$$

because $u\le s$ and $u>u_0=s(1+s)/(2+s)$. Therefore

$$
r_+\le
\frac{uV-R_0}{B+\Gamma u-\kappa}. \tag{3.15}
$$

If $E_b<0$, then (3.12) implies

$$
uV-xB<R_0+x(\Gamma u-\kappa),
$$

hence

$$
x>\frac{uV-R_0}{B+\Gamma u-\kappa},
$$

contradicting $x<r_+$ and (3.15). Thus $E_b\ge0$.

---

###### Subcase $n=8j+6$ ($\varepsilon=-1$)

Here $B=A(1+2s)$ and $V=U(1-2s)$. We have

$$
B-\Gamma u+\kappa
\ge B-\Gamma s+\kappa
=A(1+s)+\frac{s^2}{2A}>0.
$$

A direct expansion gives

$$
\begin{aligned}
&u\bigl(B-\Gamma u+\kappa\bigr)
-\bigl(u(1-2s)+2s^2\bigr)\bigl(A(1-s)+\Gamma u\bigr)\\
&\qquad =
-2A(u-s)\bigl((2-s)u-s(1-s)\bigr)\ge0,
\end{aligned}
$$

because $u\le s$ and $u>u_0=s(1-s)/(2-s)$. Thus

$$
\frac{uV+R_0}{B-\Gamma u+\kappa}\le r_-. \tag{3.16}
$$

If $E_b<0$, then (3.12) implies

$$
xB-uV<R_0+x(\Gamma u-\kappa),
$$

so

$$
x<\frac{uV+R_0}{B-\Gamma u+\kappa}\le r_-,
$$

contradicting $x>r_-$. Hence again $E_b\ge0$.

---

Therefore $\max(E_a,E_b)\ge0$, and by the monotonicity in $y$,

$$
M\ge \Gamma(cy+ux)=\Gamma|\det(p,q)|.
$$

This completes the proof of Lemma 3.1. $\square$

Now the lower bound follows immediately. For arbitrary $p,q\in K$, use (2.4) to enlarge $p$ radially to $\partial K$. Rotate so that this boundary point lies on a side with outward normal $(1,0)$, and change the sign of $q$ if necessary. Lemma 3.1 applies to the four side normals $\pm a,\pm b$, so by (2.2),

$$
\Lambda(p,q)\ge \Lambda(p_0,q)\ge C_n.
$$

Taking the infimum in (2.3),

$$
\delta_{BM}(P_4,P_n)\ge C_n. \tag{3.17}
$$

### 4. The matching upper bound

We return to the original orientation with vertices $u_{2\ell\beta}$. Let

$$
p=e_1,\qquad q=c e_2.
$$

The point $p$ is a vertex of $P_n$. Since $n/2$ is odd, the positive $y$-axis meets $\partial P_n$ at the midpoint $ce_2$ of a side, so $q\in P_n$. Hence

$$
P=\operatorname{conv}\{\pm e_1,\pm ce_2\}\subset P_n.
$$

Using (2.2) with $D=c$,

$$
\Lambda(p,q)
=
\frac1c\max_{\eta\in\mathcal O}
\bigl(|\cos\eta|+c|\sin\eta|\bigr).
$$

By symmetry it is enough to maximize over odd $\eta\in[0,\pi/2]$. Put

$$
F(\eta)=\cos\eta+c\sin\eta
=\sqrt{1+c^2}\,\cos(\eta-\alpha),\qquad
\alpha:=\arctan c.
$$

We claim that the maximizing odd angle is

$$
\nu:=(2j+1)\beta=\frac\pi2-a.
$$

It suffices to show that $\alpha$ lies between the two midpoints adjacent to $\nu$, namely $\nu-\beta$ and $\nu+\beta$. Since $c<1$, $\alpha<\pi/4$. Also

$$
\nu+\beta\ge \frac\pi4
$$

in both congruences. For the lower midpoint, it is enough to prove

$$
\alpha>\frac\pi4-\frac\beta2,
$$

because $\nu-\beta\le\pi/4-\beta/2$. Let $z=\tan(\beta/2)\in(0,1)$. Then

$$
\cos\beta-\tan\!\left(\frac\pi4-\frac\beta2\right)
=
\frac{1-z^2}{1+z^2}-\frac{1-z}{1+z}
=
\frac{2z(1-z)}{(1+z)(1+z^2)}>0.
$$

Thus $\alpha>\pi/4-\beta/2$, as claimed. Therefore $\nu$ is the odd angle closest to $\alpha$, and $F$ is maximal there. Hence

$$
\begin{aligned}
\Lambda(p,q)
&=\frac{F(\nu)}c
=\frac{\cos(\pi/2-a)+c\sin(\pi/2-a)}c\\
&=\frac{\sin a+c\cos a}c
=\cos a+\frac{\sin a}{c}\\
&=\cos a+\frac1{2\cos a}=C_n,
\end{aligned}
$$

where (1.1) was used in the last step. Thus

$$
\delta_{BM}(P_4,P_n)\le C_n. \tag{4.1}
$$

### 5. Conclusion

Combining (3.17) and (4.1),

$$
\delta_{BM}(P_4,P_n)=C_n
=\cos a+\frac1{2\cos a}
$$

for every $n=8j+2$ and every $n=8j+6$, $j\ge1$.

As shown in Section 1, this uniform value equals

$$
\frac12\sec\!\left(\frac{2j\pi}{8j+2}\right)
+\cos\!\left(\frac{2j\pi}{8j+2}\right)
$$

for $n=8j+2$, and equals

$$
\sin\!\left(\frac{(2j+2)\pi}{8j+6}\right)
\csc\!\left(\frac{(4j+2)\pi}{8j+6}\right)
+\cos\!\left(\frac{(2j+2)\pi}{8j+6}\right)
$$

for $n=8j+6$. Therefore both proposed identities are proved. $\square$

## Source

Marek Lassak, *Banach-Mazur distances between parallelograms and other affinely regular even-gons*, **arXiv:2008.01653v2**, §4, p. 9, the single unnumbered conjectural sentence beginning “In connection with (II) and (IV) we conjecture that.” Both identities belong to that sentence.

Published as *Banach–Mazur Distance from the Parallelogram to the Affine-Regular Hexagon and Other Affine-Regular Even-Gons*, **Results in Mathematics 76, Article 62 (2021)**; the same conjectural sentence is on PDF p. 10.

[Original conjecture (PDF, p. 9)](https://arxiv.org/pdf/2008.01653v2#page=9) · [Journal article](https://doi.org/10.1007/s00025-021-01368-8)
