# HYM030 · A convex body determined by coordinate-plane X-rays but not additive

*HY4*

## Problem

Let $e_1,e_2,e_3$ be the standard basis of $\mathbb R^3$, and let $S=\{e_1^\perp,e_2^\perp,e_3^\perp\}$ be the three coordinate planes. For a bounded measurable set $E\subset\mathbb R^3$, define its two-dimensional X-ray parallel to $e_j^\perp$ by

$$
A_j^E(t)=\int_{e_j^\perp}\mathbf1_E(te_j+y)\,d\mathcal H^2(y),
\qquad t\in\mathbb R,
$$

where $\mathcal H^2$ measures area in the plane. These are section-area functions, not line X-rays or projection areas.

Does there exist a convex body $K\subset\mathbb R^3$, meaning a compact convex set with nonempty interior, with both of the following properties?

1. **Uniqueness among measurable sets:** every bounded measurable $E\subset\mathbb R^3$ with $A_j^E=A_j^K$ almost everywhere on $\mathbb R$, for $j=1,2,3$, satisfies $\operatorname{vol}_3(E\mathbin\triangle K)=0$.
2. **Failure of $S$-additivity:** there are no measurable functions $h_1,h_2,h_3:\mathbb R\to\mathbb R$, bounded on compact sets, for which $K$ agrees up to a set of volume zero with either

$$
\{(x_1,x_2,x_3):h_1(x_1)+h_2(x_2)+h_3(x_3)>0\}
$$

or the same set with $>0$ replaced by $\ge0$.

## Solution

**Answer: Yes.** We construct one explicitly:

$$
K=\left\{(x,y,z)\in[0,1]^3:\ z^3\le xy\right\}.
$$

All equalities of sets below are understood modulo null sets when used for X-rays.

### 1. $K$ is a convex body

On $[0,1]^2$ let $f(x,y)=(xy)^{1/3}$. For $x,y>0$,

$$
f_{xx}=-\frac{2}{9}x^{-5/3}y^{1/3},\qquad
f_{yy}=-\frac{2}{9}x^{1/3}y^{-5/3},\qquad
f_{xy}=\frac19x^{-2/3}y^{-2/3}.
$$

Thus

$$
f_{xx}<0,\qquad
f_{xx}f_{yy}-f_{xy}^2
=\frac{3}{81}x^{-4/3}y^{-4/3}>0,
$$

so $f$ is concave on the interior; by continuity it is concave on $[0,1]^2$. Hence

$$
K=\{(x,y,z):0\le x,y\le1,\ 0\le z\le f(x,y)\}
$$

is the intersection of the hypograph of a concave function with half-spaces, and is therefore compact convex. It has nonempty interior, for example a small ball around $(1/2,1/2,1/4)$ lies in $K$.

Also $K\subset[0,1]^3$, and each coordinate projection has closure $[0,1]$.

### 2. Two elementary lemmas

#### Lemma 1 (measurable Pexider equation)

Let $I,J\subset\mathbb R$ be open intervals. If $A\in L^\infty(I)$, $B\in L^\infty(J)$, $C\in L^\infty(I+J)$, and

$$
A(u)+B(v)=C(u+v)\quad\text{for a.e. }(u,v)\in I\times J,
$$

then there are constants $\lambda,\alpha,\beta$ such that

$$
A(u)=\lambda u+\alpha,\qquad B(v)=\lambda v+\beta,\qquad
C(w)=\lambda w+\alpha+\beta
$$

a.e. on their domains.

**Proof.** It suffices to work locally. Choose compactly supported smooth mollifiers $\varphi,\psi$ with supports so small that the convolutions below are defined on fixed smaller intervals. Convolving the a.e. equation gives, pointwise on those smaller intervals,

$$
(A*\varphi)(u)+(B*\psi)(v)=(C*(\varphi*\psi))(u+v).
$$

The three convolved functions are smooth. The continuous Pexider equation is elementary: fixing $u_0,v_0$ shows that all three functions are translates of one continuous solution of Cauchy’s equation, hence affine with a common slope. Therefore $A*\varphi$ is affine for every mollifier $\varphi$. Hence the distributional derivative $D^2A$ satisfies $(D^2A)*\varphi=D^2(A*\varphi)=0$ for all such $\varphi$, so $D^2A=0$ on every compact subinterval. Thus $A$ is affine a.e.; similarly $B$. Substitution gives the common slope and the formula for $C$. Patching on overlapping compact intervals gives the stated global form. $\square$

#### Lemma 2 (the product family cannot be produced by bounded ridge functions)

Let $a,b\in L^\infty(0,1)$, and set $U(x,y)=a(x)+b(y)$. In the next two displays all planar sets are understood as subsets of $(0,1)^2$. Then there is no measurable function $r\mapsto c(r)$ on $(0,1)$ such that either

$$
\{(x,y):U(x,y)>c(r)\}=\{(x,y):xy>r\}
\tag{2.1}
$$

for a.e. $r\in(0,1)$, or

$$
\{(x,y):U(x,y)>c(r)\}=\{(x,y):xy<r\}
\tag{2.2}
$$

for a.e. $r\in(0,1)$.

**Proof.** We prove the assertion for (2.1); the proof for (2.2) is the same with inequalities reversed.

Let $R\subset(0,1)$ be a full-measure set such that (2.1) holds for every $r\in R$. If $r_1<r_2$ are in $R$, then

$$
\{xy>r_2\}\subsetneq \{xy>r_1\}
$$

with positive-measure difference. Since these are the superlevel sets $\{U>c(r_i)\}$, we must have

$$
c(r_1)<c(r_2).
\tag{2.3}
$$

Thus $c$ is strictly increasing on $R$.

Choose a countable dense $R_0\subset R$. Discard a null set from $(0,1)^2$ so that (2.1) holds simultaneously for every $r\in R_0$. For a remaining point $(x,y)$, put $s=xy$. If $r<s$, then $(x,y)\in\{xy>r\}$, hence $U(x,y)>c(r)$; if $r>s$, then $U(x,y)\le c(r)$. Therefore

$$
\sup_{\substack{r\in R_0\\ r<s}} c(r)
\le U(x,y)\le
\inf_{\substack{r\in R_0\\ r>s}} c(r).
\tag{2.4}
$$

By (2.3), $c|_{R_0}$ extends to a monotone function on $(0,1)$, with at most countably many discontinuities. The monotone function is bounded: if $|U|\le M$ a.e., then choosing $s>r$ in (2.4) on the positive-measure set $\{xy>s\}$ gives $c(r)<M$, while choosing $s<r$ on the positive-measure set $\{xy<s\}$ gives $c(r)\ge -M$. For every $s$ which is not a discontinuity, the two sides of (2.4) coincide. The exceptional set $\{(x,y):xy=s\}$ has planar measure zero, and there are only countably many exceptional $s$. Hence there is a bounded measurable function $\theta$ such that

$$
U(x,y)=\theta(xy)\quad\text{for a.e. }(x,y)\in(0,1)^2.
\tag{2.5}
$$

Put $x=e^u,\ y=e^v$, and define

$$
\widetilde a(u)=a(e^u),\quad \widetilde b(v)=b(e^v),\quad
\widetilde\theta(w)=\theta(e^w)\qquad(u,v,w<0).
$$

Equation (2.5) becomes the measurable Pexider equation

$$
\widetilde a(u)+\widetilde b(v)=\widetilde\theta(u+v)
\quad\text{a.e. on }(-\infty,0)^2.
$$

Lemma 1 gives constants $\lambda,\alpha,\beta$ with

$$
a(x)=\lambda\log x+\alpha,\qquad b(y)=\lambda\log y+\beta
\quad\text{a.e. on }(0,1).
$$

Since $a,b$ are essentially bounded, $\lambda=0$. Then $U$ is constant a.e., which cannot have the non-trivial superlevel sets $\{xy>r\}$ in (2.1) for a.e. $r$. Contradiction.

For (2.2), the same argument applies with the order reversed. If $r_1<r_2$ are good parameters, then $\{xy<r_1\}\subsetneq\{xy<r_2\}$, so $c(r_1)>c(r_2)$; hence $c$ is strictly decreasing on the good parameter set. For a point with $xy=s$, inequalities with $r<s$ give $U(x,y)\le c(r)$, while inequalities with $r>s$ give $U(x,y)>c(r)$. Thus

$$
\sup_{\substack{r\in R_0\\ r>s}} c(r)
\le U(x,y)\le
\inf_{\substack{r\in R_0\\ r<s}} c(r),
$$

and, away from the countably many jumps of the decreasing extension and hence away from countably many product hyperbolas, we again get $U=\theta(xy)$ a.e. with bounded $\theta$. Lemma 1 then gives the same impossible conclusion. $\square$

### 3. Uniqueness among measurable sets

Let $E\subset\mathbb R^3$ be bounded and measurable, with

$$
A_j^E=A_j^K\quad\text{a.e.},\qquad j=1,2,3.
$$

Since $A_j^K(t)=0$ for a.e. $t\notin(0,1)$, Fubini gives $E\subset(0,1)^3$ a.e. after changing $E$ on a null set.

Let

$$
X=(0,1)^3,\qquad
K_0=\{(x,y,z)\in X:\ xy>z^3\}.
$$

The difference $K\triangle K_0$ lies in the boundary surface $xy=z^3$, together with the boundary faces of the unit cube, and hence has volume zero. Thus the X-rays of $K$ and $K_0$ agree a.e.

On $X$, define the integrable function

$$
F(x,y,z)=\log x+\log y-3\log z.
$$

Then

$$
K_0=\{F>0\}\quad\text{and}\quad X\setminus K_0=\{F<0\}
$$

a.e. in $X$. Put $d=\mathbf 1_E-\mathbf 1_{K_0}$. Then $d\in L^\infty(X)$, and

$$
Fd\le0\quad\text{a.e. on }X.
\tag{3.1}
$$

Indeed, on $K_0$ we have $F>0$ and $d\le0$, while on $X\setminus K_0$ we have $F<0$ and $d\ge0$.

The coordinate marginals of $d$ vanish a.e. Since $\log t\in L^1(0,1)$, Fubini gives

$$
\begin{aligned}
\int_X Fd
&=\int_0^1 \log x\left(\int_{(0,1)^2} d(x,y,z)\,dy\,dz\right)dx\\
&\quad+\int_0^1 \log y\left(\int_{(0,1)^2} d(x,y,z)\,dx\,dz\right)dy\\
&\quad-3\int_0^1 \log z\left(\int_{(0,1)^2} d(x,y,z)\,dx\,dy\right)dz\\
&=0.
\end{aligned}
$$

Together with (3.1), this forces $Fd=0$ a.e. Since $F\ne0$ a.e., $d=0$ a.e. Hence $E=K_0$ a.e., and therefore $E=K$ a.e. This proves property 1.

### 4. Failure of $S$-additivity in the required bounded sense

Suppose first that measurable, bounded-on-compacts $h_1,h_2,h_3:\mathbb R\to\mathbb R$ satisfied

$$
K=\{(x,y,z):h_1(x)+h_2(y)+h_3(z)>0\}
\quad\text{a.e.}
\tag{4.1}
$$

Restrict all three functions to $(0,1)$; they are bounded there. For a.e. $z\in(0,1)$, Fubini and (4.1) give

$$
\{(x,y)\in(0,1)^2:h_1(x)+h_2(y)>-h_3(z)\}
=\{(x,y)\in(0,1)^2:xy>z^3\}
\quad\text{a.e. in the plane}.
$$

Writing $r=z^3$ and $c(r)=-h_3(r^{1/3})$, this is exactly alternative (2.1) of Lemma 2 with

$$
U(x,y)=h_1(x)+h_2(y),
$$

contradicting the boundedness of $h_1,h_2$.

Now suppose instead that some measurable, bounded-on-compacts functions satisfy

$$
K=\{(x,y,z):h_1(x)+h_2(y)+h_3(z)\ge0\}
\quad\text{a.e.}
\tag{4.2}
$$

Then, inside $X=(0,1)^3$,

$$
X\setminus K=\{-h_1(x)-h_2(y)-h_3(z)>0\}
\quad\text{a.e.}
$$

But $X\setminus K=\{(x,y,z)\in X:xy<z^3\}$ a.e. For a.e. $z$,

$$
\{(x,y)\in(0,1)^2:-h_1(x)-h_2(y)>h_3(z)\}
=\{(x,y)\in(0,1)^2:xy<z^3\}
\quad\text{a.e.}
$$

With $r=z^3$, this is alternative (2.2) of Lemma 2 for

$$
U(x,y)=-h_1(x)-h_2(y),
$$

again a contradiction.

Therefore no representation of either type exists with functions bounded on compact sets. Property 2 holds.

### 5. Conclusion

The body

$$
\boxed{K=\{(x,y,z)\in[0,1]^3:\ z^3\le xy\}}
$$

is a convex body, is uniquely determined among bounded measurable sets by its three coordinate hyperplane X-rays, and is not $S$-additive in the sense required in the problem. Thus the answer to the question is **yes**.

#### Remark on sources

The proof above is self-contained. The two ingredients are Fubini’s theorem and the elementary measurable Pexider lemma proved in Lemma 1. The construction is motivated by Kellerer’s observation that an integrable but unbounded additive potential can certify uniqueness while bounded separators may fail to exist; here convexity is obtained by choosing the superlevel set of

$$
\log x+\log y-3\log z
$$

rather than a general sum of homeomorphisms. No external uniqueness theorem is needed, and hence no additional hypotheses have to be checked.

## Source

Richard J. Gardner, *Geometric Tomography*, **second edition**, Encyclopedia of Mathematics and its Applications **58**, Cambridge University Press, **2006**, Chapter 2, **Problem 2.9, p. 87**: “Is there a convex body with the properties of the polyhedron $P$ of Theorem 2.3.24?” Theorem 2.3.24, pp. 82–84, specifies uniqueness from the two-dimensional coordinate-plane X-rays together with failure of $S$-additivity. See also Definition 2.3.9, p. 74, and the boundedness convention in §2.3, p. 69. ISBN: **978-0-521-86680-4**.

[Publisher's book page](https://www.cambridge.org/9780521866804)
