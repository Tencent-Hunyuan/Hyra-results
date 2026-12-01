# HYM052 · Propagation of Chebyshev–Faber equality to outer equipotential curves

*HY4*

## Problem

Let $K\subset\mathbb C$ be compact with positive logarithmic capacity, and let $\Omega$ be the unbounded component of $\mathbb C\setminus K$. Write $g_\Omega(\cdot,\infty)$ for the Green function with pole at infinity. For $r>1$, define the equipotential curve

$$
L_r=\{z\in\Omega:g_\Omega(z,\infty)=\log r\}.
$$

Choose the analytic germ at infinity

$$
\phi(z)=cz+c_0+c_{-1}z^{-1}+\cdots,
\qquad c=\operatorname{cap}(K)^{-1}>0,
\qquad \log|\phi(z)|=g_\Omega(z,\infty)
$$

near infinity. Let $\widehat F_n$ be $c^{-n}$ times the polynomial part of the Laurent expansion of $\phi^n$, so that $\widehat F_n$ is monic of degree $n$.

For a compact set $A\subset\mathbb C$ with infinitely many points, let $T_{n,A}$ be its monic degree-$n$ Chebyshev polynomial, minimizing the supremum norm on $A$ among monic complex polynomials of degree $n$.

For a fixed integer $n\ge1$, does

$$
T_{n,K}=\widehat F_n
$$

imply

$$
T_{n,L_r}=\widehat F_n\qquad\text{for every }r>1?
$$

Only the germ of $\phi$ at infinity is needed to define $\widehat F_n$; it may be multivalued when continued throughout $\Omega$.

## Solution

**Answer: no.** The implication fails already for $n=1$, even when $K$ is the boundary of an analytic Jordan domain, so that $\phi$ is single-valued and every $L_r$ is compact.

This question is Problem 2.2 of E. Miña-Díaz and O. Rubin, *Chebyshev polynomials on equipotential curves*, Bull. London Math. Soc. 57 (2025), 3857–3866 (arXiv:2505.03967). The construction below gives a negative answer.

We use the standard characterization of the Green function with pole at infinity: if $\psi(w)=\gamma w+O(1)$ maps $\{|w|>1\}$ conformally onto the unbounded component $\Omega$, then

$$
g_\Omega(\psi(w),\infty)=\log |w|,\qquad \gamma=\operatorname{cap}(K).
$$

This follows, for instance, from T. Ransford, *Potential Theory in the Complex Plane*, Cambridge Univ. Press, 1995, §4.4 (especially Thm. 4.4.2). In our example $\psi$ is an explicit conformal map of $\{|w|>1\}$ onto an exterior domain with analytic Jordan boundary, so the hypotheses of that result are satisfied.

Set

$$
\alpha=\frac1{10},\qquad \beta=\frac1{1000},
$$

and define

$$
\psi(w)=w+\frac{\alpha}{w}+\frac{\beta}{w^{2}}-\frac{\beta}{w^{4}}.
$$

### 1. The conformal model

First, $\psi$ is one-to-one on $|w|\ge 1$. Indeed, for $|u|,|v|\ge1$,

$$
|u^{-k}-v^{-k}|\le k\,|u-v|\qquad(k\ge1),
$$

so, with $h(w)=\psi(w)-w$,

$$
|h(u)-h(v)|
\le (\alpha+2\beta+4\beta)|u-v|
=\frac{53}{500}|u-v|<|u-v|
$$

whenever $u\ne v$. Hence $\psi(u)=\psi(v)$ forces $u=v$. Also

$$
|\psi'(w)-1|\le \alpha+2\beta+4\beta=\frac{53}{500}<1
\quad(|w|\ge1),
$$

so $\psi'$ has no zeros on $|w|\ge1$. Therefore $J=\psi(\{|w|=1\})$ is an analytic Jordan curve. Let $\Omega$ be its exterior and let $K$ be the compact set bounded by $J$. (Taking $K=J$ instead would change nothing: $\Omega$, $\phi$, all $L_r$, and all polynomial supremum norms are the same, the last by the maximum modulus principle.)

Thus $\Omega=\psi(\{|w|>1\})$. Since $\psi(w)=w+O(w^{-1})$ at infinity, the Green-function characterization gives

$$
g_\Omega(\psi(w),\infty)=\log |w|,
$$

and comparison of

$$
g_\Omega(z,\infty)-\log|z|\to-\log\operatorname{cap}(K)
$$

with $\log|\psi^{-1}(z)|-\log|z|\to0$ yields

$$
\operatorname{cap}(K)=1,\qquad c=1.
$$

Let $\phi=\psi^{-1}$ near infinity. Write $\phi(z)=z+\lambda_0+O(z^{-1})$. Substituting into $\psi(\phi(z))=z$ gives

$$
z=\phi(z)+\frac{\alpha}{\phi(z)}+\frac{\beta}{\phi(z)^2}-\frac{\beta}{\phi(z)^4}
=z+\lambda_0+O(z^{-1}),
$$

so $\lambda_0=0$. Hence

$$
\phi(z)=z+O(z^{-1}),
\qquad
\widehat F_1(z)=z.
$$

Also, for every $r>1$,

$$
L_r=\psi(\{|w|=r\}).
$$

### 2. The hypothesis holds for $K$ and $n=1$

For $s\ge1$, put $z_s(\theta)=\psi(se^{i\theta})$. A direct expansion gives, with $x=\cos\theta$,

$$
\begin{aligned}
|z_s(\theta)|^2
={}&s^2+\alpha^2s^{-2}+\beta^2s^{-4}+\beta^2s^{-8} \\
&+\bigl(2\alpha-2\beta^2s^{-6}\bigr)\cos2\theta
+\bigl(2\beta s^{-1}-2\alpha\beta s^{-5}\bigr)\cos3\theta \\
&-2\beta s^{-3}\cos5\theta
+2\alpha\beta s^{-3}\cos\theta .
\end{aligned}
\tag{1}
$$

For $s=1$, using $\cos2\theta=2x^2-1$, $\cos3\theta=4x^3-3x$, and $\cos5\theta=16x^5-20x^3+5x$, (1) simplifies to

$$
(1+\alpha)^2-|z_1(\theta)|^2
=
4(1-x^2)\Bigl(\alpha-\beta^2+2\beta(2-\alpha)x-8\beta x^3\Bigr).
\tag{2}
$$

For $x\in[-1,1]$, the bracket is positive, since

$$
\alpha-\beta^2+2\beta(2-\alpha)x-8\beta x^3
\ge
\alpha-\beta^2-2\beta(2-\alpha)-8\beta
=
\frac{88199}{10^6}>0.
$$

Hence $J\subset\{|z|\le R\}$, where

$$
R=1+\alpha=\frac{11}{10}.
$$

Moreover

$$
\psi(1)=1+\alpha+\beta-\beta=R,\qquad
\psi(-1)=-1-\alpha+\beta-\beta=-R.
$$

By the maximum modulus principle, $\|z\|_K=R$. For any monic linear polynomial $z-b$,

$$
\|z-b\|_K^2
\ge \max\{|R-b|^2,|-R-b|^2\}
\ge \frac{|R-b|^2+|-R-b|^2}{2}
=R^2+|b|^2\ge R^2.
$$

Equality can occur only for $b=0$. Thus

$$
T_{1,K}(z)=z=\widehat F_1(z).
\tag{3}
$$

### 3. The conclusion fails on $L_2$

Now take $r=2$. From (1), subtracting the value at $\theta=0$, and again writing $x=\cos\theta$, we obtain

$$
|\psi(2)|^2-|z_2(\theta)|^2=(1-x)Q(x),
\tag{4}
$$

where

$$
U(x)=16x^4+16x^3-4x^2-4x+1
$$

and

$$
Q(x)=
\left(\frac25-\frac1{16\,000\,000}\right)(1+x)
+\frac{159}{160\,000}(4x^2+4x+1)
-\frac1{4000}U(x)
+\frac1{40\,000}.
\tag{5}
$$

Here we used

$$
1-\cos\theta=1-x,\quad
1-\cos2\theta=2(1-x)(1+x),
$$

$$
1-\cos3\theta=(1-x)(4x^2+4x+1),
\quad
1-\cos5\theta=(1-x)U(x).
$$

We claim $Q>0$ on $[-1,1]$. First,

$$
Q(-1)=\frac{159}{160\,000}-\frac1{4000}+\frac1{40\,000}
=\frac{123}{160\,000}>0.
$$

Also, since

$$
U'(x)=64x^3+48x^2-8x-4,
$$

we have $|8x+4|\le12$ and $|U'(x)|\le124$ on $[-1,1]$. Differentiating (5) gives

$$
\begin{aligned}
Q'(x)
&\ge
\left(\frac25-\frac1{16\,000\,000}\right)
-\frac{159}{160\,000}\cdot 12
-\frac1{4000}\cdot124 \\
&=
\frac{5\,713\,199}{16\,000\,000}>0.
\end{aligned}
$$

Thus $Q$ is strictly increasing on $[-1,1]$, and since $Q(-1)>0$, indeed $Q(x)>0$ for every $x\in[-1,1]$.

By (4), $|z_2(\theta)|$ is strictly smaller than $|\psi(2)|$ unless $x=1$, i.e. unless $\theta\equiv0\pmod{2\pi}$. Hence on $L_2$ the polynomial $z$ has a unique point of maximum modulus,

$$
z_0=\psi(2)=2+\frac{\alpha}{2}+\frac{\beta}{4}-\frac{\beta}{16}>0.
$$

Let $R_2=|z_0|=\|z\|_{L_2}$.

We show that $z$ is not the Chebyshev polynomial on $L_2$. Let

$$
E=\{z\in L_2:\Re z\le R_2/2\}.
$$

This is compact and does not contain $z_0$, so

$$
\eta:=R_2-\max_{z\in E}|z|>0.
$$

Choose $0<\delta<\min\{R_2,\eta\}$. If $z\in E$, then

$$
|z-\delta|\le |z|+\delta\le R_2-\eta+\delta<R_2.
$$

If $z\in L_2\setminus E$, then $\Re z>R_2/2$, so

$$
|z-\delta|^2=|z|^2-2\delta\Re z+\delta^2
\le R_2^2-\delta R_2+\delta^2
=R_2^2-\delta(R_2-\delta)<R_2^2.
$$

Therefore

$$
\|z-\delta\|_{L_2}<R_2=\|z\|_{L_2}.
$$

So the monic linear polynomial $z-\delta$ has strictly smaller supremum norm on $L_2$ than $z$. Consequently

$$
T_{1,L_2}\ne z=\widehat F_1.
\tag{6}
$$

Equations (3) and (6) give the required counterexample. Therefore the proposed implication is false.

## Source

Erwin Miña-Díaz and Olof Rubin, *Chebyshev polynomials on equipotential curves*, **arXiv:2505.03967v1**, **Problem 2.2, PDF p. 5**. Published in **Bulletin of the London Mathematical Society 57 (2025), 3857–3866**.

Restated in Olof Rubin, *Chebyshev polynomials in the complex plane and on the real line*, **arXiv:2411.14175v2**, **Problem 5.6, PDF p. 54**.

[Original Problem 2.2 (PDF, p. 5)](https://arxiv.org/pdf/2505.03967v1#page=5) · [Survey Problem 5.6 (PDF, p. 54)](https://arxiv.org/pdf/2411.14175v2#page=54)
