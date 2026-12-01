# HYM021 · The geometric mean distance function outside a line segment

*HY4*

## Problem

Let $n\ge2$, let $u,v\in\mathbb R^n$ be distinct, and put

$$
G=\mathbb R^n\setminus[u,v],
$$

where $[u,v]$ is the closed line segment joining $u$ and $v$. For $x\in G$, let $d_G(x)=\operatorname{dist}(x,\partial G)$, measured in the Euclidean metric. For $c>0$, define

$$
h_{G,c}(x,y)=\log\!\left(1+\frac{c|x-y|}{\sqrt{d_G(x)d_G(y)}}\right),
\qquad x,y\in G.
$$

Prove or disprove that $h_{G,c}$ is a metric on $G$ if and only if $c\ge1$, for every such segment and every $n\ge2$.

## Solution

The assertion is **true**: for every $n\ge2$, every pair of distinct points $u,v\in\mathbb R^n$, and every $c>0$, $h_{G,c}$ is a metric on $G=\mathbb R^n\setminus[u,v]$ if and only if $c\ge1$.

### Literature context

The function $h_{G,c}$ is the geometric-mean distance metric studied by Dovgoshey, Hariri and Vuorinen and by Rainio. Dovgoshey–Hariri–Vuorinen proved that $h_{G,c}$ is a metric in every nonempty open subset of a metric space having nonempty boundary when $c\ge2$, and that $2$ is best possible in that generality; our $G$ satisfies these hypotheses, but this only gives the non-sharp range $c\ge2$. Rainio proved that $h_{G,c}$ is not a metric for $0<c<1$ in any Euclidean domain, and stated exactly the segment result proved here as Conjecture 3.7. For completeness, the short $c<1$ construction is included below, and the main new point is the proof for $c=1$. The standard projection fact for convex sets is proved inline rather than assumed.

References used for context:

- O. Dovgoshey, P. Hariri and M. Vuorinen, *Comparison theorems for hyperbolic type metrics*, Complex Var. Elliptic Equ. **61** (2016), 1464–1480, Theorem 1.1, DOI `10.1080/17476933.2016.1182517`.
- O. Rainio, *Inequalities for the Geometric-Mean Distance Metric*, Ukrainian Math. J. **76** (2025), 1718–1730, Lemma 3.1 and Conjecture 3.7, DOI `10.1007/s11253-025-02418-y`; also arXiv:2404.01017.

For $n\ge2$, the segment $K=[u,v]$ has empty interior and does not separate $\mathbb R^n$, so $G$ is a proper domain and $\partial G=K$. Thus $d_G(x)=\operatorname{dist}(x,K)$ for $x\in G$. The proof below uses only that $K$ is compact and convex.

### 1. Triangle-inequality criterion

Fix $c>0$. For $x,y,z\in G$, write

$$
\alpha=d_G(x),\qquad \beta=d_G(y),\qquad \sigma=d_G(z),
$$

$$
A=|x-y|,\qquad B=|x-z|,\qquad C=|z-y|.
$$

Positive-definiteness and symmetry are immediate. Also $d_G>0$ on $G$. Exponentiating the desired triangle inequality gives

$$
1+\frac{cA}{\sqrt{\alpha\beta}}
\le
\left(1+\frac{cB}{\sqrt{\alpha\sigma}}\right)
\left(1+\frac{cC}{\sqrt{\beta\sigma}}\right).
$$

Multiplying by $\sqrt{\alpha\beta}\,\sigma>0$ and dividing by $c>0$, this is equivalent to

$$
A\sigma\le B\sqrt{\beta\sigma}+C\sqrt{\alpha\sigma}+cBC. \tag{1}
$$

Hence, if (1) holds for $c=1$, then it automatically holds for every $c\ge1$. So it suffices to prove

$$
A\sigma\le B\sqrt{\beta\sigma}+C\sqrt{\alpha\sigma}+BC. \tag{2}
$$

### 2. Key inequality for convex obstacles

We prove (2) for $K=[u,v]$. Let $d=d_G=\operatorname{dist}(\cdot,K)$. The distance function is $1$-Lipschitz, so

$$
B\ge |\alpha-\sigma|,\qquad C\ge |\beta-\sigma|. \tag{3}
$$

Let

$$
R:=B\sqrt{\beta\sigma}+C\sqrt{\alpha\sigma}+BC .
$$

#### Easy cases

If $\sigma\le\alpha$ and $\sigma\le\beta$, then $\sqrt{\alpha\sigma}\ge\sigma$ and $\sqrt{\beta\sigma}\ge\sigma$, whence

$$
R\ge \sigma(B+C)\ge \sigma A .
$$

If $\alpha<\sigma\le\beta$, then, using $A\le B+C$,

$$
\begin{aligned}
R-\sigma A
&\ge R-\sigma(B+C)\\
&=B(\sqrt{\beta\sigma}-\sigma)+C(B+\sqrt{\alpha\sigma}-\sigma).
\end{aligned}
$$

Here $\sqrt{\beta\sigma}\ge\sigma$, while by (3), $B\ge\sigma-\alpha$, so

$$
B+\sqrt{\alpha\sigma}-\sigma
\ge
\sqrt{\alpha\sigma}-\alpha
=
\sqrt{\alpha}\,(\sqrt{\sigma}-\sqrt{\alpha})\ge0.
$$

Thus $R\ge\sigma A$. The case $\beta<\sigma\le\alpha$ is identical, with $x$ and $y$ interchanged.

Consequently, only the case

$$
\sigma>\alpha\quad\text{and}\quad \sigma>\beta \tag{4}
$$

remains.

#### The case where $z$ is farther from $K$ than both $x$ and $y$

Let $x_0,y_0,z_0\in K$ be nearest points to $x,y,z$, respectively. They exist because $K$ is compact. We first record the usual projection inequality at $z_0$. For $w\in K$ and $0<t<1$, convexity gives $z_0+t(w-z_0)\in K$. Since $z_0$ is nearest to $z$,

$$
|z-z_0|^2\le |z-z_0-t(w-z_0)|^2 .
$$

Expanding and letting $t\downarrow0^+$ gives

$$
(z-z_0)\cdot(w-z_0)\le0 \qquad (w\in K). \tag{5}
$$

Put

$$
\nu:=\frac{z_0-z}{\sigma},\qquad |\nu|=1.
$$

From (5),

$$
(w-z)\cdot\nu=(w-z_0)\cdot\nu+(z_0-z)\cdot\nu
\ge \sigma \qquad (w\in K). \tag{6}
$$

Now use the inversion centered at $z$,

$$
T(p):=z+\frac{\sigma(p-z)}{|p-z|^2}\qquad (p\ne z).
$$

For $p,q\ne z$, a direct calculation gives

$$
|T(p)-T(q)|=\frac{\sigma |p-q|}{|p-z|\,|q-z|}. \tag{7}
$$

Indeed, with $P=p-z$ and $Q=q-z$,

$$
\left|\frac{P}{|P|^2}-\frac{Q}{|Q|^2}\right|^2
=\frac{1}{|P|^2}+\frac{1}{|Q|^2}-\frac{2P\cdot Q}{|P|^2|Q|^2}
=\frac{|P-Q|^2}{|P|^2|Q|^2},
$$

and multiplying by $\sigma^2$ gives (7).

For $w\in K$, set $Y=T(w)-z$. By (6),

$$
Y\cdot\nu
=
\frac{\sigma (w-z)\cdot\nu}{|w-z|^2}
\ge
\frac{\sigma^2}{|w-z|^2}
=
|Y|^2.
$$

Therefore

$$
\left|Y-\frac{\nu}{2}\right|^2
=
|Y|^2-Y\cdot\nu+\frac14
\le \frac14.
$$

Thus $T(K)$ is contained in the closed ball of radius $1/2$ centered at $z+\nu/2$. In particular,

$$
|T(w_1)-T(w_2)|\le1 \qquad (w_1,w_2\in K). \tag{8}
$$

Since (4) implies $z\ne x,y$, we may apply (7) to $x$ and $y$. Using the intermediate points $x_0,y_0\in K$,

$$
\begin{aligned}
\frac{\sigma A}{BC}
&=|T(x)-T(y)|\\
&\le |T(x)-T(x_0)|+|T(x_0)-T(y_0)|+|T(y_0)-T(y)|\\
&\le \frac{\sigma\alpha}{B|x_0-z|}+1+\frac{\sigma\beta}{C|y_0-z|}.
\end{aligned}
$$

Because $z_0$ is a nearest point of $K$ to $z$,

$$
|x_0-z|\ge \sigma,\qquad |y_0-z|\ge \sigma.
$$

Using also $\alpha<\sigma$ and $\beta<\sigma$, we get

$$
\frac{\sigma\alpha}{B|x_0-z|}
\le \frac{\alpha}{B}
\le \frac{\sqrt{\alpha\sigma}}{B},
\qquad
\frac{\sigma\beta}{C|y_0-z|}
\le \frac{\beta}{C}
\le \frac{\sqrt{\beta\sigma}}{C}.
$$

Hence

$$
\frac{\sigma A}{BC}
\le
1+\frac{\sqrt{\alpha\sigma}}{B}
+\frac{\sqrt{\beta\sigma}}{C}.
$$

Multiplying by $BC>0$ yields exactly

$$
\sigma A\le BC+C\sqrt{\alpha\sigma}+B\sqrt{\beta\sigma},
$$

which is (2). Therefore (2) holds in all cases.

### 3. Sufficiency for $c\ge1$

By the previous section, (1) holds with $c=1$. Since $BC\ge0$, (1) then holds for every $c\ge1$. By the equivalence derived at the beginning, $h_{G,c}$ satisfies the triangle inequality. The other metric axioms are immediate for $c>0$. Thus $h_{G,c}$ is a metric on $G$ for every $c\ge1$.

### 4. Failure for $0<c<1$

Let $m=(u+v)/2$. Since $n\ge2$, choose a unit vector $\eta$ orthogonal to $v-u$. For $0<k<1$, define

$$
x=m+\eta,\qquad z=m+k\eta,\qquad y=m+k^2\eta .
$$

These points lie in $G$. Because the segment is contained in the affine line $m+\mathbb R(v-u)$ and $\eta\perp(v-u)$,

$$
d_G(x)=1,\qquad d_G(z)=k,\qquad d_G(y)=k^2.
$$

Also the three points are collinear, so

$$
|x-z|=1-k,\qquad |z-y|=k(1-k),\qquad |x-y|=1-k^2.
$$

Thus

$$
h_{G,c}(x,z)=h_{G,c}(z,y)
=
\log\!\left(1+\frac{c(1-k)}{\sqrt{k}}\right),
$$

while

$$
h_{G,c}(x,y)
=
\log\!\left(1+\frac{c(1-k^2)}{k}\right).
$$

Therefore

$$
\begin{aligned}
&h_{G,c}(x,z)+h_{G,c}(z,y)-h_{G,c}(x,y)\\
&=
\log\!\left(
\frac{\left(1+\frac{c(1-k)}{\sqrt{k}}\right)^2}
{1+\frac{c(1-k^2)}{k}}
\right)
=
\log\!\left(
\frac{(\sqrt{k}+c(1-k))^2}{k+c(1-k^2)}
\right).
\end{aligned}
$$

As $k\to0^+$, this tends to $\log c$. If $0<c<1$, then $\log c<0$, so for all sufficiently small $k>0$,

$$
h_{G,c}(x,y)>h_{G,c}(x,z)+h_{G,c}(z,y).
$$

Thus $h_{G,c}$ is not a metric.

### Conclusion

Combining Sections 3 and 4, for every $n\ge2$ and every closed segment $[u,v]\subset\mathbb R^n$ with $u\ne v$,

$$
\boxed{\;h_{G,c}\text{ is a metric on }G=\mathbb R^n\setminus[u,v]\iff c\ge1.\;}
$$

The sufficiency proof used only compactness and convexity of the removed segment; the crucial step was the inversion centered at the point $z$ of largest boundary distance, which maps the convex obstacle into a ball of diameter $1$.

## Source

Oona Rainio, *Inequalities for geometric mean distance metric*, **arXiv:2404.01017v1**, Conjecture 3.7, p. 5. The assertion selected here is the segment-complement conjecture, not the more general convex-complement formulation.

Published as *Inequalities for the Geometric-Mean Distance Metric*, **Ukrainian Mathematical Journal 76 (2025), 1718–1730**. The conjecture label above refers to the cited arXiv version.

[Conjecture 3.7 (PDF, p. 5)](https://arxiv.org/pdf/2404.01017v1#page=5) · [Journal article](https://doi.org/10.1007/s11253-025-02418-y)
