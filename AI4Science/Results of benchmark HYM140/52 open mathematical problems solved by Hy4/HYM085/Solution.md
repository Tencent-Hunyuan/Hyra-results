# HYM085 · Exact multiplicity for the fractional interior Bernoulli problem on an interval

*HY4*

## Problem

Let $\alpha\in(0,2)$, $x_0\in\mathbb R$, $r>0$, and $D=(x_0-r,x_0+r)$. For a parameter $\lambda>0$, seek a pair $(u,K)$, where $u:\mathbb R\to[0,1]$ is continuous and $K$ is a nonempty open interval whose closure is contained in $D$, satisfying

$$
\begin{cases}
(-\Delta)^{\alpha/2}u=0&\text{in }D\setminus\overline K,\\
u=1&\text{on }\overline K,\\
u=0&\text{in }\mathbb R\setminus D,\\
D_n^{\alpha/2}u(x)=-\lambda&\text{for }x\in\partial K.
\end{cases}
$$

Here $(-\Delta)^{\alpha/2}$ is the one-dimensional fractional Laplacian, and the generalized normal derivative is

$$
D_n^{\alpha/2}u(x)
=\lim_{t\downarrow0}\frac{u(x+tn(x))-u(x)}{t^{\alpha/2}},
$$

where $n(x)$ is the outward unit normal to $K$ at either endpoint.

Prove or disprove that there exists a constant $\lambda_{\alpha,D}>0$ such that this problem has:

1. Exactly two solutions $(u,K)$ for every $\lambda>\lambda_{\alpha,D}$.
2. Exactly one solution for $\lambda=\lambda_{\alpha,D}$.
3. No solution for $0<\lambda<\lambda_{\alpha,D}$.

## Solution

Let $s=\alpha/2\in(0,1)$. We shall prove that the assertion is true; in fact the key one-dimensional curve is strictly convex.

We use the following standard facts.

1. **Dirichlet problem on finitely many intervals.** If $\Omega$ is a bounded finite union of intervals separated by positive distances and $h$ is bounded and continuous on $\mathbb R\setminus\Omega$, then the outer Dirichlet problem

$$
(-\Delta)^s v=0\quad\text{in }\Omega,\qquad v=h\quad\text{on }\mathbb R\setminus\Omega
$$

has a unique bounded solution, continuous on $\mathbb R$; the comparison principle also gives $0\le v\le1$ when $0\le h\le1$. See Kulczycki–Wszoła, Section 2, equations (2)–(3), and the references there to Riesz and Blumenthal–Getoor–Ray. Here $\Omega=D\setminus\overline K$ is such a set, and the exterior datum $h=1$ on $\overline K$, $h=0$ on $\mathbb R\setminus D$, is bounded and continuous on $\mathbb R\setminus\Omega$.

2. **Riesz Poisson kernel for an interval.** For an interval $I=(p,q)$,

$$
P_I(x,y)=\frac{\sin(\pi s)}{\pi}\,
\frac{((x-p)(q-x))^s}{ |(y-p)(y-q)|^s |x-y|},
\qquad x\in I,\ y\notin I.
$$

This is valid for $0<s<1$; see Kulczycki–Wszoła, equation (4), or Landkof, *Foundations of Modern Potential Theory*, formula (1.57). The kernel is normalized so that $\int_{\mathbb R\setminus I}P_I(x,y)\,dy=1$.

3. **Symmetry of any overdetermined solution.** Kulczycki and Wszoła prove that every solution of the present problem, with $D=(x_0-r,x_0+r)$ and $K$ an interval with $\overline K\subset D$, has $K$ symmetric with respect to $x_0$. This is Proposition 4.1 in
T. Kulczycki and J. Wszoła, *On the interior Bernoulli free boundary problem for the fractional Laplacian on an interval*, Collect. Math. **76** (2025), 11–34; arXiv:2307.00896; DOI 10.1007/s13348-023-00417-5. Their hypotheses are exactly the ones here: $0<\alpha<2$, an interval $D$, an interval $K\Subset D$, $u\in C(\mathbb R;[0,1])$, and the same generalized normal derivative.

Because of fact 1, for a fixed $K$ the function $u$ is unique. Because of fact 3, only intervals centered at $x_0$ can occur. It remains to count those centered intervals.

---

### 1. Reduction to one parameter

Normalize first to $D=(-1,1)$. For $a\in(0,1)$, let $f_a$ be the unique solution for $K=(-a,a)$, and put

$$
g_a=1-f_a .
$$

Then $g_a$ is even and satisfies

$$
g_a=0\quad\text{on }[-a,a],\qquad
g_a=1\quad\text{on }(-\infty,-1]\cup[1,\infty),
$$

and is $s$-harmonic in $(-1,-a)\cup(a,1)$. Define

$$
\Psi(a):=-\lim_{h\downarrow0}\frac{f_a(a+h)-f_a(a)}{h^s}
=\lim_{h\downarrow0}\frac{g_a(a+h)}{h^s}.
\tag{1}
$$

By evenness the same value is obtained at $-a$. Thus $(f_a,(-a,a))$ is a solution exactly for $\lambda=\Psi(a)$.

We shall prove that $\Psi$ is strictly convex and that

$$
\lim_{a\downarrow0}\Psi(a)=\lim_{a\uparrow1}\Psi(a)=+\infty.
\tag{2}
$$

To do this, set

$$
\ell=1-a,\qquad z=\frac{\ell}{2}=\frac{1-a}{2}\in(0,1/2),\qquad
c=\frac{2a}{\ell}=\frac1z-2,
$$

and define

$$
G(q):=g_a(a+\ell q),\qquad 0<q<1,\qquad
\omega(q):=[q(1-q)]^s .
$$

After the affine change of variables $x=a+\ell q$, the interval $(a,1)$ becomes $(0,1)$, while $[-a,a]$ becomes $[-c,0]$, the left gap becomes $[-c-1,-c]$, and $\mathbb R\setminus D$ becomes $\mathbb R\setminus[-c-1,1]$.

Using the interval Poisson kernel on $(0,1)$, we get

$$
G(q)
=C_s\omega(q)\left(R(q)+L_c(q)+
\int_0^1\frac{G(\eta)\,d\eta}
{(c+\eta)^s(c+1+\eta)^s(q+c+\eta)}
\right),
\tag{3}
$$

where

$$
C_s:=\frac{\sin(\pi s)}{\pi},
$$

$$
R(q):=\int_1^\infty \frac{d\eta}{\eta^s(\eta-1)^s(\eta-q)},
\qquad
L_c(q):=\int_{c+1}^\infty
\frac{dv}{v^s(v+1)^s(q+v)} .
$$

Let $\mathcal T_c$ denote the positive integral operator on $C[0,1]$ given by

$$
\mathcal T_c h(q):=
C_s\omega(q)\int_0^1
\frac{h(\eta)\,d\eta}
{(c+\eta)^s(c+1+\eta)^s(q+c+\eta)} .
\tag{4}
$$

For every fixed $c>0$, $\mathcal T_c1$ is continuous on $[0,1]$, vanishes at $0$ and $1$, and is strictly less than $1$ on $(0,1)$; hence

$$
\|\mathcal T_c\|_{\infty\to\infty}=\sup_{q\in(0,1)}\mathcal T_c1(q)<1.
\tag{5}
$$

Thus

$$
G=\sum_{n=1}^{\infty}\left(G_n^R+G_n^L\right)
$$

uniformly on $[0,1]$, where

$$
G_1^R=C_s\omega R,\qquad G_1^L=C_s\omega L_c,\qquad
G_{n+1}^{R,L}=\mathcal T_cG_n^{R,L}.
\tag{6}
$$

The boundary derivative follows by dividing the Poisson representation by $h^s=(\ell q)^s$ and letting $q\downarrow0$:

$$
\frac{\Psi(a)}{C_s}
=\ell^{-s}\left\{\mathcal B+L_c(0)+
\int_0^1 k_c(q)G(q)\,dq\right\},
\tag{7}
$$

where

$$
\mathcal B:=R(0)=B(2s,1-s),
\qquad
k_c(q):=(c+q)^{-s-1}(c+1+q)^{-s}.
$$

Indeed $R(0)=\int_1^\infty \eta^{-s-1}(\eta-1)^{-s}\,d\eta=B(2s,1-s)$.

Write

$$
\Phi_0(z):=(2z)^{-s}\bigl(\mathcal B+L_c(0)\bigr),
$$

and, for $n\ge1$,

$$
\Phi_n^{R,L}(z):=(2z)^{-s}\int_0^1 k_c(q)G_n^{R,L}(q)\,dq .
$$

Then (6)–(7) give

$$
\frac{\Psi(a)}{C_s}
=\Phi_0(z)+\sum_{n=1}^{\infty}\bigl(\Phi_n^R(z)+\Phi_n^L(z)\bigr).
\tag{8}
$$

Since $a=1-2z$, convexity in $a$ is equivalent to convexity in $z$.

---

### 2. Power-series expansion of the pieces

For $0\le\theta\le2$ and $p>0$,

$$
(c+\theta)^{-p}
=z^p\bigl(1-z(2-\theta)\bigr)^{-p}
=z^p\sum_{m=0}^{\infty}\frac{(p)_m}{m!}(2-\theta)^m z^m,
\tag{9}
$$

uniformly on compact subsets of $(0,1/2)$.

Also, substituting $v=(1-w)/w$ and then $w=zt$,

$$
L_c(q)
=z^{2s}\int_0^1
\frac{t^{2s-1}(1-zt)^{-s}}{1-zt(1-q)}\,dt
=\sum_{m=0}^{\infty}a_m(q)z^{2s+m},
\tag{10}
$$

with

$$
a_m(q)=\sum_{j+\ell=m}\frac{(s)_j}{j!}\,
\frac{(1-q)^\ell}{2s+m}\ge0,
\qquad
0\le a_m(q)\le \frac{(s+1)_m}{m!(2s+m)}.
\tag{10a}
$$

In particular,

$$
L_c(0)
=z^{2s}\int_0^1t^{2s-1}(1-zt)^{-s-1}\,dt
=\sum_{m=0}^{\infty}
\frac{(s+1)_m}{m!(2s+m)}z^{2s+m}.
\tag{11}
$$

#### The direct term

From (11),

$$
\Phi_0(z)
=2^{-s}\mathcal B z^{-s}
+2^{-s}\sum_{m=0}^{\infty}
\frac{(s+1)_m}{m!(2s+m)}z^{s+m}.
\tag{12}
$$

The first term is strictly convex. In the series, all terms with $m\ge1$ have exponent $s+m>1$, hence are convex; only the $m=0$ term can be concave. Since

$$
\mathcal B=B(2s,1-s)=\int_0^1t^{2s-1}(1-t)^{-s}\,dt>\frac1{2s},
$$

and $z<1/2$, we obtain

$$
\begin{aligned}
\Phi_0''(z)
&\ge
2^{-s}z^{s-2}
\left(\mathcal B\,s(s+1)z^{-2s}-\frac{1-s}{2}\right)\\
&>
2^{-s}z^{s-2}
\left(\frac{s+1}{2}-\frac{1-s}{2}\right)>0.
\end{aligned}
\tag{13}
$$

So $\Phi_0$ is strictly convex.

#### The coupled terms

Consider $\Phi_n^R$. Unrolling the $n-1$ operators in $G_n^R$, apart from the nonnegative factor

$$
C_s^n R(q_{n-1})\prod_{j=0}^{n-1}\omega(q_j)\,dq_0\cdots dq_{n-1},
$$

the $z$-dependent factors are $n$ blocks:

$$
(c+q_0)^{-s-1}(c+1+q_0)^{-s}
$$

and, for $i=1,\dots,n-1$,

$$
(c+q_i)^{-s}(c+1+q_i)^{-s}(c+q_{i-1}+q_i)^{-1}.
$$

Each block has total exponent $2s+1$. All shifts $q_i,1+q_i,q_{i-1}+q_i$ lie in $[0,2]$. By (9), $\Phi_n^R$ therefore has a nonnegative power-series expansion

$$
\Phi_n^R(z)
=2^{-s}\sum_{\mathbf m} A_{n,\mathbf m}
z^{\,n(2s+1)-s+|\mathbf m|},
\qquad A_{n,\mathbf m}\ge0.
\tag{14}
$$

The exponents are $n(2s+1)-s+|\mathbf m|\ge s+1>1$, because $n\ge1$. Hence $(\Phi_n^R)''\ge0$.

Similarly, $\Phi_n^L$ has the same $n$ blocks, and additionally contains $L_c(q_{n-1})$. Using (10), its expansion is

$$
\Phi_n^L(z)
=2^{-s}\sum_{m,\mathbf j} B_{n,m,\mathbf j}
z^{\,n(2s+1)+s+m+|\mathbf j|},
\qquad B_{n,m,\mathbf j}\ge0.
\tag{15}
$$

Every exponent is at least $3s+1>1$, so $(\Phi_n^L)''\ge0$.

The differentiations term by term are justified on compact subintervals of $(0,1/2)$. Indeed, if $z\le z_0<1/2$, then in every factor of (9) one has $|z(2-\theta)|\le 2z_0<1$, so the geometric/Pochhammer series and its first two $z$-derivatives converge uniformly. The series in (10) has radius at least $1$, and (10a) controls its coefficients uniformly in $q$. Finally, the coefficient integrals in (14)–(15) are finite because

$$
0\le C_s\omega R\le1,\qquad 0\le C_s\omega L_c\le1,\qquad 0\le\omega\le1,
\tag{16}
$$

and, in the $L$-terms, $\omega(q)a_m(q)$ is bounded by the integrable function $\omega(q)(s+1)_m/[m!(2s+m)]$.

By (8), the partial sums

$$
S_N:=\Phi_0+\sum_{n=1}^N(\Phi_n^R+\Phi_n^L)
$$

are strictly convex. They increase pointwise to $\Psi/C_s$. Write $R_N=S_N-\Phi_0$ and $R=\lim_N R_N$. Each $R_N$ is convex, hence the finite pointwise limit $R$ is convex. Therefore

$$
\frac{\Psi}{C_s}=\Phi_0+R
$$

is strictly convex, being the sum of a strictly convex function and a convex function. Hence $a\mapsto\Psi(a)$ is strictly convex on $(0,1)$.

---

### 3. Endpoint behavior

As $a\uparrow1$, $z\downarrow0$, and (12) shows

$$
\Psi(a)\ge C_s2^{-s}\mathcal B z^{-s}\to+\infty.
$$

As $a\downarrow0$, we have $z\uparrow1/2$, $\ell\uparrow1$, and $c\downarrow0$. From $G\ge G_1^R=C_s\omega R$ and $R(q)\ge R(0)=\mathcal B$, for $0<q<1/2$,

$$
G(q)\ge C_s\mathcal B\,2^{-s}q^s.
\tag{17}
$$

For $0<c<1/4$, using $q\in(2c,1/2)$,

$$
(c+q)^{-s-1}\ge \Bigl(\frac32\Bigr)^{-s-1}q^{-s-1},
\qquad
(c+1+q)^{-s}\ge 2^{-s}.
$$

Therefore, for some constant $c_0>0$ independent of small $c$,

$$
\int_0^1 k_c(q)G(q)\,dq
\ge c_0\int_{2c}^{1/2}\frac{dq}{q}\to+\infty
\qquad(c\downarrow0).
$$

By (7), $\Psi(a)\to+\infty$. Thus (2) holds.

---

### 4. Counting

Strict convexity and the two infinite endpoint limits imply that $\Psi$ has a unique minimizer $a_\alpha\in(0,1)$. Put

$$
m_\alpha:=\min_{0<a<1}\Psi(a)=\Psi(a_\alpha)>0.
$$

The function is strictly decreasing on $(0,a_\alpha)$ and strictly increasing on $(a_\alpha,1)$: for example, if $0<x<y<a_\alpha$, then $y$ is a nontrivial convex combination of $x$ and $a_\alpha$, so strict convexity and $\Psi(a_\alpha)\le\Psi(x)$ give $\Psi(y)<\Psi(x)$; the other side is identical. Consequently, for the normalized interval $D=(-1,1)$,

$$
\#\{a\in(0,1):\Psi(a)=\lambda\}
=
\begin{cases}
2,&\lambda>m_\alpha,\\
1,&\lambda=m_\alpha,\\
0,&0<\lambda<m_\alpha.
\end{cases}
\tag{18}
$$

Let now $D=(x_0-r,x_0+r)$. If $(f_a,(-a,a))$ is a normalized solution with parameter $\Psi(a)$, then

$$
K=(x_0-ra,x_0+ra),\qquad
u(x)=f_a\!\left(\frac{x-x_0}{r}\right)
$$

solves the original problem with

$$
D_n^s u(x)=r^{-s}D_n^s f_a\!\left(\frac{x-x_0}{r}\right),
$$

so its parameter is $r^{-s}\Psi(a)$. Conversely, if $(u,K)$ is any solution in the original interval, Kulczycki–Wszoła’s symmetry proposition makes $K$ centered, and after the above scaling it becomes one of the normalized solutions. Uniqueness for fixed $K$ gives exactly one $u$ for each $a$.

Therefore define

$$
\boxed{\ \lambda_{\alpha,D}:=r^{-s}m_\alpha=r^{-\alpha/2}\lambda_{\alpha,(-1,1)}\ }.
$$

Applying (18) to $r^s\lambda$ yields

$$
\#\{\text{solutions for }\lambda\}
=
\begin{cases}
2,&\lambda>\lambda_{\alpha,D},\\
1,&\lambda=\lambda_{\alpha,D},\\
0,&0<\lambda<\lambda_{\alpha,D}.
\end{cases}
$$

This proves the claimed trichotomy.

## Source

Tadeusz Kulczycki and Jacek Wszoła, *On the interior Bernoulli free boundary problem for the fractional Laplacian on an interval*, **arXiv:2307.00896v1**, **Conjecture 5.1, PDF p. 16**, referring to Problem 1, p. 1. Published in **Collectanea Mathematica 76 (2025), 11–34**.

[Conjecture 5.1 (PDF, p. 16)](https://arxiv.org/pdf/2307.00896v1#page=16) · [Problem 1 (PDF, p. 1)](https://arxiv.org/pdf/2307.00896v1#page=1) · [Journal article](https://doi.org/10.1007/s13348-023-00417-5)
