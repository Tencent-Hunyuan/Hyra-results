# HYM009 · Improving the error term in an su(3) counting problem

*HY4*

## Problem

For real $x\ge1$, define

$$
A(x)=\#\left\{(m,n)\in\mathbb Z_{\ge1}^2:\frac{mn(m+n)}2\le x\right\}.
$$

The following asymptotic formula is known as $x\to\infty$:

$$
A(x)=\frac{2^{2/3}\sqrt3\,\Gamma(1/3)^3}{4\pi}x^{2/3}
+2^{3/2}\zeta(1/2)x^{1/2}+O(x^{1/3}),
$$

where $\Gamma$ is the gamma function and $\zeta$ is the Riemann zeta function.

Can the error term $O(x^{1/3})$ be improved, perhaps by a deeper study of the Witten zeta function

$$
\zeta_{\mathfrak{su}(3)}(s)
=\sum_{m,n\ge1}\left(\frac{mn(m+n)}2\right)^{-s},
\qquad\operatorname{Re}(s)>\frac23?
$$

The question does not require the improvement to be a power saving.

## Solution

**Theorem.** As $x\to\infty$,

$$
A(x)=\frac{2^{2/3}\sqrt3\,\Gamma(1/3)^3}{4\pi}x^{2/3}
+2^{3/2}\zeta(1/2)x^{1/2}
+O\!\left(x^{2/9}\right).
$$

Thus the error term can be improved, indeed by a power saving.

For context, the displayed two-term formula with $O(x^{1/3})$ was proved by Bridges, Bringmann and Franke, *On the number of irreducible representations of* $\mathfrak{su}(3)$, Acta Arith. 215 (2024), 65–71. The analytic continuation of the corresponding Witten zeta function was determined by Romik, *On the number of $n$-dimensional representations of* $\mathrm{SU}(3)$, Acta Arith. 180 (2017), 111–159: $\zeta_{\mathfrak{su}(3)}(s)$ has simple poles at $s=2/3$ and $s=1/2-k$, $k\ge0$. The proof below does not need that continuation; it identifies the $O(x^{1/3})$ loss as a centered fractional-part sum and estimates that sum directly.

### Standard results used

We use three classical tools.

1. **Euler–Maclaurin.** If $Y\in\mathbb Z_{\ge1}$ and $F\in C^2[0,Y]$, then

$$
\sum_{n\le Y}F(n)=\int_0^Y F(t)\,dt+\frac{F(Y)-F(0)}2
+O\!\left(\int_0^Y |F''(t)|\,dt+|F'(0)|+|F'(Y)|\right).
$$

Also, for $N\to\infty$,

$$
\sum_{n\le N}n^{-1/2}
=2N^{1/2}+\zeta(1/2)+\frac12N^{-1/2}+O(N^{-3/2}).
$$

The constant is $\zeta(1/2)$ by the Euler–Maclaurin continuation formula
$\zeta(s)=\lim_{N\to\infty}\bigl(\sum_{n\le N}n^{-s}-N^{1-s}/(1-s)-\frac12N^{-s}\bigr)$ at $s=1/2$. See Olver, *Asymptotics and Special Functions*, Ch. 8, and Titchmarsh, *The Theory of the Riemann Zeta-Function*, 2nd ed., Ch. I.

2. **Van der Corput's second-derivative estimate.** If $f\in C^2$ on an interval $I$ of length $L$, and for constants $A,\lambda>0$

$$
\lambda\le |f''(t)|\le A\lambda\qquad(t\in I),
$$

then

$$
\sum_{n\in I}e(f(n))\ll_A L\lambda^{1/2}+\lambda^{-1/2},
$$

where $e(u)=e^{2\pi i u}$. See Titchmarsh, 2nd ed., Theorem 5.9, or Graham–Kolesnik, *Van der Corput's Method of Exponential Sums*, Ch. 2. In our use $f''>0$, so the sign hypothesis is automatic once the two-sided bound is proved.

3. **Erdős–Turán–Koksma for the centered sawtooth.** Let $\psi(u)=\{u\}-1/2$. For real $y_1,\dots,y_M$ and $K\ge1$,

$$
\left|\sum_{j=1}^M\psi(y_j)\right|
\ll \frac{M}{K}+\sum_{h\le K}\frac1h
\left|\sum_{j=1}^M e(hy_j)\right|.
$$

This follows from Koksma's inequality for $u-1/2$ together with the Erdős–Turán discrepancy bound; see Kuipers–Niederreiter, *Uniform Distribution of Sequences*, Ch. 2. Some stated versions contain an additional term $\sum_{h\le K}K^{-1}|\sum e(hy_j)|$; since $K^{-1}\le h^{-1}$ for $h\le K$, those forms also imply the displayed bound.

### 1. Exact row reduction

Put

$$
s=x^{1/3},\qquad N=\lfloor s\rfloor,
$$

and define, for $0<t\le s$,

$$
r_x(t)=\frac{-t+\sqrt{t^2+8x/t}}2,\qquad H_x(t)=r_x(t)-t.
$$

For a fixed $n$, the inequality $mn(m+n)/2\le x$ is equivalent to
$m\le r_x(n)$. Moreover $r_x(n)\ge n$ exactly when $n^3\le x$, i.e. $n\le N$. Counting the half $m\ge n$ and using symmetry gives

$$
A(x)=2\sum_{n\le N}(\lfloor r_x(n)\rfloor-n+1)-N
=2\sum_{n\le N}\lfloor r_x(n)\rfloor-N^2.
$$

Since $\lfloor y\rfloor-y=-\{y\}$,

$$
\boxed{\quad
A(x)=2\sum_{n\le N}H_x(n)-2\sum_{n\le N}\psi(r_x(n)).
\quad}\tag{1}
$$

This identity is exact. The first sum is smooth after one singular subtraction; the second sum is the only source of the old $O(N)=O(x^{1/3})$ loss.

### 2. The smooth part

Write

$$
g(u)=\frac{-u+\sqrt{u^2+8/u}}2,\qquad 0<u\le1,
$$

so $r_x(t)=s\,g(t/s)$ and $H_x(t)=s(g(t/s)-t/s)$. Also set

$$
P(u)=g(u)-u-\sqrt2\,u^{-1/2}
=\sqrt2\,u^{-1/2}\left(\sqrt{1+u^3/8}-1\right)-\frac32u.
$$

The expansion at $u=0$ shows $P\in C^2[0,1]$ after defining $P(0)=0$. Therefore

$$
H_x(t)=\sqrt2\,s^{3/2}t^{-1/2}+sP(t/s).
$$

Let $\Phi_x(t)=sP(t/s)$. Since $\Phi_x(0)=0$, $\Phi_x'(t)=P'(t/s)$, and
$\Phi_x''(t)=s^{-1}P''(t/s)$, Euler–Maclaurin gives

$$
\sum_{n\le N}\Phi_x(n)
=\int_0^N\Phi_x(t)\,dt+\frac12\Phi_x(N)+O(1)
\tag{2}
$$

uniformly for $s\ge2$. Combined with the Euler–Maclaurin expansion for $\sum n^{-1/2}$,

$$
\sum_{n\le N}H_x(n)
=\int_0^N H_x(t)\,dt+\sqrt2\,s^{3/2}\zeta(1/2)
+\frac12H_x(N)+O(1).
\tag{3}
$$

Here the error $O(1)$ also absorbs $\sqrt2\,s^{3/2}O(N^{-3/2})$, because $N\asymp s$ for large $s$.

Since $H_x(s)=0$ and $H_x'$ is bounded uniformly on $[s/2,s]$ for $s\ge2$, while $0\le s-N<1$, we have

$$
H_x(N)=O(1),\qquad
\int_0^N H_x(t)\,dt=\int_0^sH_x(t)\,dt+O(1).
\tag{4}
$$

Hence

$$
2\sum_{n\le N}H_x(n)
=2\int_0^sH_x(t)\,dt
+2^{3/2}\zeta(1/2)x^{1/2}+O(1).
\tag{5}
$$

It remains to evaluate the integral. By scaling,

$$
2\int_0^sH_x(t)\,dt
=V s^2=Vx^{2/3},
$$

where

$$
V=\operatorname{area}\{(u,v)\in\mathbb R_{>0}^2:uv(u+v)/2\le1\}.
$$

Using $u=m/n$ in the half $m\ge n$ gives

$$
V=2^{2/3}\int_1^\infty \frac{dt}{(t(t+1))^{2/3}}.
$$

With $t=1/y$ and then $z=y/(1+y)$,

$$
\int_1^\infty \frac{dt}{(t(t+1))^{2/3}}
=\int_0^1 y^{-2/3}(1+y)^{-2/3}\,dy
=\int_0^{1/2} z^{-2/3}(1-z)^{-2/3}\,dz.
$$

The last integral is half of $B(1/3,1/3)$ by symmetry. Thus

$$
V
=2^{2/3}\cdot\frac12\,\frac{\Gamma(1/3)^2}{\Gamma(2/3)}
=\frac{2^{2/3}\sqrt3\,\Gamma(1/3)^3}{4\pi},
$$

using $\Gamma(1/3)\Gamma(2/3)=2\pi/\sqrt3$.

Therefore (1) and (5) yield

$$
A(x)=
\frac{2^{2/3}\sqrt3\,\Gamma(1/3)^3}{4\pi}x^{2/3}
+2^{3/2}\zeta(1/2)x^{1/2}
-2E(x)+O(1),
\tag{6}
$$

where

$$
E(x)=\sum_{n\le N}\psi(r_x(n)).
$$

### 3. The fractional-part sum

We prove

$$
E(x)=O(s^{2/3}).
\tag{7}
$$

First compute the needed derivatives. A direct differentiation gives

$$
g''(u)=\frac{12(u^3+2)}{u^{5/2}(u^3+8)^{3/2}},
$$

so, uniformly for $0<u\le1$,

$$
g''(u)\asymp u^{-5/2}.
\tag{8}
$$

Since $r_x(t)=s g(t/s)$,

$$
r_x''(t)=\frac1s g''(t/s).
$$

On a dyadic block

$$
I_R=\{n:R\le n<2R\}\cap[1,N],\qquad R=2^j,
$$

we have $t\asymp R$ and $t\le s$, hence by (8)

$$
r_x''(t)\asymp s^{3/2}R^{-5/2}
\qquad(t\in I_R).
\tag{9}
$$

The implied constants are absolute.

Let $C_2$ be the upper constant in (9). Choose $\eta>0$ so small that $C_2\eta\le1/2$, and choose $B$ so large that

$$
Q_R:=\left\lfloor \eta R^{5/6}s^{-1/2}\right\rfloor\ge1
\quad\text{and}\quad
Q_R\asymp R^{5/6}s^{-1/2}
$$

whenever $R\ge B s^{3/5}$. The constants below may depend on $\eta,B$ but not on $s,R$.

For $R<B s^{3/5}$, use the trivial bound on each block:

$$
\sum_{R<B s^{3/5}}\left|\sum_{n\in I_R}\psi(r_x(n))\right|
\ll \sum_{R<B s^{3/5}}R
\ll s^{3/5}.
\tag{10}
$$

Now fix $R\ge B s^{3/5}$. Put

$$
E_R=\sum_{n\in I_R}\psi(r_x(n)),\qquad
S_{h,R}=\sum_{n\in I_R}e(hr_x(n)).
$$

For $1\le h\le Q_R$, the function $f(t)=h r_x(t)$ satisfies on $I_R$

$$
f''(t)\asymp h s^{3/2}R^{-5/2},
$$

and by the choice of $Q_R$,

$$
C_2 h s^{3/2}R^{-5/2}
\le C_2Q_Rs^{3/2}R^{-5/2}
\le \frac12\,sR^{-5/3}
\le1.
$$

Thus van der Corput's estimate applies and gives

$$
S_{h,R}\ll
R\left(h s^{3/2}R^{-5/2}\right)^{1/2}
+\left(h s^{3/2}R^{-5/2}\right)^{-1/2},
$$

that is,

$$
S_{h,R}\ll
h^{1/2}s^{3/4}R^{-1/4}
+h^{-1/2}s^{-3/4}R^{5/4}.
\tag{11}
$$

Applying Erdős–Turán–Koksma on the block with $K=Q_R$, and using (11),

$$
\begin{aligned}
E_R
&\ll \frac{R}{Q_R}
+\sum_{h\le Q_R}\frac{|S_{h,R}|}{h} \\
&\ll \frac{R}{Q_R}
+s^{3/4}R^{-1/4}\sum_{h\le Q_R}h^{-1/2}
+s^{-3/4}R^{5/4}\sum_{h\le Q_R}h^{-3/2}.
\end{aligned}
$$

Since $Q_R\asymp R^{5/6}s^{-1/2}$,

$$
\frac{R}{Q_R}\ll s^{1/2}R^{1/6},\qquad
s^{3/4}R^{-1/4}Q_R^{1/2}\ll s^{1/2}R^{1/6},
$$

and

$$
s^{-3/4}R^{5/4}\ll s^{1/2}R^{1/6}
$$

for $R\le s$, because $R^{13/12}\le s^{13/12}<s^{5/4}$ when $s\ge2$. Hence

$$
E_R\ll s^{1/2}R^{1/6}.
\tag{12}
$$

Summing (12) over dyadic $R$ with $B s^{3/5}\le R\le N\le s$ gives

$$
\sum_{R\ge B s^{3/5}}E_R
\ll s^{1/2}\sum_{R\le s}R^{1/6}
\ll s^{1/2}s^{1/6}
=s^{2/3}.
\tag{13}
$$

Together with (10), this proves (7).

### 4. Conclusion

Insert (7) into (6). Since $s=x^{1/3}$,

$$
O(1)+O(s^{2/3})=O(x^{2/9}),
$$

and therefore

$$
A(x)=\frac{2^{2/3}\sqrt3\,\Gamma(1/3)^3}{4\pi}x^{2/3}
+2^{3/2}\zeta(1/2)x^{1/2}
+O\!\left(x^{2/9}\right).
$$

Because $2/9<1/3$, this is a genuine power-saving improvement over the previously known $O(x^{1/3})$. The argument shows that the improvement does not require any new analytic continuation of the Witten zeta function; the missing ingredient is cancellation in the centered fractional parts of the row roots.

## Source

Walter Bridges, Kathrin Bringmann, and Johann Franke, *On the number of irreducible representations of su(3)*, **arXiv:2308.02319v1**, Theorem 1.2 and the first sentence of Question (1) at the end of §1.

[arXiv:2308.02319v1](https://arxiv.org/abs/2308.02319v1)
