# HYM051 · Coefficient positivity for Karp polynomials with arbitrary positive shifts

*HY4*

## Problem

Let $n\ge3$ be an integer, let $\alpha,\beta>0$, and let $f_0,\ldots,f_n>0$ satisfy the strict log-concavity inequalities

$$
f_k^2>f_{k-1}f_{k+1},\qquad 1\le k\le n-1.
$$

Using the rising factorial

$$
(z)_0=1,\qquad (z)_k=z(z+1)\cdots(z+k-1)\quad(k\ge1),
$$

define

$$
Q_n^{\alpha,\beta}(z)
=\sum_{k=0}^{n}\binom{n}{k}f_kf_{n-k}
\left[(z+\alpha)_k(z+\beta)_{n-k}
-(z+\alpha+\beta)_k(z)_{n-k}\right].
$$

Is the coefficient of $z^j$ in $Q_n^{\alpha,\beta}(z)$ strictly positive for every $j=0,1,\ldots,n-2$? The shifts $\alpha,\beta$ may be arbitrary positive real numbers.

## Solution

**Answer: yes.** For every $n\ge3$, every $\alpha,\beta>0$, and every strictly log-concave positive sequence $f_0,\dots,f_n$, one has

$$
[z^j]Q_n^{\alpha,\beta}(z)>0\qquad (j=0,1,\dots,n-2).
$$

### Literature context

The problem is exactly Conjecture 1 of D. Karp, *Positivity of Toeplitz determinants formed by rising factorial series and properties of related polynomials*, J. Math. Sci. **193** (2013), 106–114; arXiv:1203.1482. Karp proved there the special case $\alpha=\beta=1$ for the shifted polynomial $Q_n^{1,1}(x-1)$; since $Q_n^{1,1}(z)=P_n(z+1)$ when $P_n(x)=Q_n^{1,1}(x-1)$, coefficient positivity for $P_n$ implies coefficient positivity for $Q_n^{1,1}$. Karp also records a theorem of Karp–Sitnik, *Log-convexity and log-concavity of hypergeometric-like functions*, J. Math. Anal. Appl. **364** (2010), 384–394, giving only the weaker value-positivity conclusion $Q_n^{\alpha,\beta}(x)\ge0$ for $x\ge0$; the present hypotheses satisfy its assumptions, but it does not imply coefficient positivity. The proof below is self-contained and uses no nontrivial external theorem. It only uses the Pochhammer–Vandermonde identity, which we state and prove below.

Write $a=\alpha$, $b=\beta$, $\gamma=a+b$, and, for $0\le k\le n$,

$$
D_k(z)=(z+a)_k(z+b)_{n-k}-(z+a+b)_k(z)_{n-k}.
$$

For a polynomial $R(z)$, write $R\succeq0$ if all coefficients of $R$ in the variable $z$ are nonnegative.

The coefficients of $z^n$ in the two products defining $D_k$ cancel termwise. Also,

$$
[z^{n-1}]D_k(z)=b(n-2k),
$$

so, using $f_kf_{n-k}=f_{n-k}f_k$ and $\binom nk=\binom n{n-k}$,

$$
[z^{n-1}]Q_n^{\alpha,\beta}(z)
=b\sum_{k=0}^n\binom nk f_kf_{n-k}(n-2k)=0.
$$

Thus $\deg Q_n^{\alpha,\beta}\le n-2$, which explains why $j=0,\dots,n-2$ is the natural range.

We prove strict positivity in that range.

### 1. Symmetrization and reduction to central truncations

Let

$$
m=\left\lfloor\frac n2\right\rfloor,\qquad g_k=f_kf_{n-k}.
$$

For each coefficient index $j$, set

$$
B_{k,j}=
\begin{cases}
\displaystyle \binom nk [z^j]\bigl(D_k(z)+D_{n-k}(z)\bigr),
   &0\le k<n/2,\\[1.2ex]
\displaystyle \binom nm [z^j]D_m(z),
   &\text{if }n\text{ is even and }k=m.
\end{cases}
$$

Then

$$
[z^j]Q_n^{\alpha,\beta}(z)=\sum_{k=0}^m B_{k,j}g_k. \tag{1}
$$

We shall use the Pochhammer–Vandermonde identity

$$
\sum_{k=0}^n\binom nk (x)_k(y)_{n-k}=(x+y)_n. \tag{V}
$$

For completeness, (V) follows by comparing the coefficient of $t^n$ in

$$
(1-t)^{-x}(1-t)^{-y}=(1-t)^{-(x+y)},
\qquad
(1-t)^{-x}=\sum_{r\ge0}(x)_r\frac{t^r}{r!},
$$

as a formal power-series identity.

Applying (V) twice gives

$$
\sum_{k=0}^n\binom nk(z+a)_k(z+b)_{n-k}
=(2z+a+b)_n
=\sum_{k=0}^n\binom nk(z+a+b)_k(z)_{n-k}.
$$

Hence

$$
\sum_{k=0}^m B_{k,j}=0 \qquad\text{for every }j. \tag{2}
$$

For $0\le i<m$, define the partial sums

$$
S_{i,j}=\sum_{k=0}^i B_{k,j}.
$$

From (2),

$$
-S_{i,j}
=[z^j]\sum_{k=i+1}^{n-i-1}\binom nkD_k(z). \tag{3}
$$

Indeed, the right-hand side is exactly the sum of the symmetrized blocks $B_{k,j}$ with $k>i$.

Thus the key point is the following lemma.

### 2. Central truncations have nonnegative coefficients

For $1\le r\le \lfloor n/2\rfloor$, define

$$
P_r(z)=\sum_{k=r}^{n-r}\binom nkD_k(z).
$$

#### Lemma
With the standing assumptions $a,b>0$, one has $P_r(z)\succeq0$ for every $r=1,\dots,\lfloor n/2\rfloor$.

#### Proof of the Lemma

Let

$$
\varepsilon_\ell=
\begin{cases}
1,&r\le \ell\le n-r,\\
0,&\text{otherwise},
\end{cases}
$$

so that $\varepsilon_\ell=\varepsilon_{n-\ell}$. For $h\ge0$, introduce the finite formal power series

$$
\Phi_h(x;t)=\sum_{\ell\ge0}\varepsilon_{\ell+h}(x)_\ell\frac{t^\ell}{\ell!}.
$$

Then

$$
P_r(z)=n![t^n]\left\{
\Phi_0(z+a;t)\Phi_0(z+b;t)
-\Phi_0(z+a+b;t)\Phi_0(z;t)
\right\}. \tag{4}
$$

We need a shifted form of Vandermonde:

$$
\Phi_0(x+a;t)=\sum_{s\ge0}\frac{(a)_s}{s!}t^s\Phi_s(x;t). \tag{5}
$$

This is immediate from (V):

$$
\Phi_0(x+a;t)
=\sum_{\ell\ge0}\varepsilon_\ell(x+a)_\ell\frac{t^\ell}{\ell!}
=\sum_{p,s\ge0}\varepsilon_{p+s}\frac{(x)_p(a)_s}{p!s!}t^{p+s}.
$$

Apply (5) with $x=z$ to $\Phi_0(z+a;t)$, and with $x=z+b$ to $\Phi_0(z+a+b;t)$. The terms with $s=0$ cancel in (4), so

$$
P_r(z)
=n![t^n]\sum_{s\ge1}\frac{(a)_s}{s!}t^s
\Bigl(
\Phi_s(z;t)\Phi_0(z+b;t)-\Phi_s(z+b;t)\Phi_0(z;t)
\Bigr). \tag{6}
$$

Fix $s\ge1$. Expanding the bracket and pairing the summands indexed by $(p,q)$ and $(q,p)$ gives

$$
\begin{aligned}
&\Phi_s(z;t)\Phi_0(z+b;t)-\Phi_s(z+b;t)\Phi_0(z;t)\\
&=\sum_{0\le p<q}\frac{t^{p+q}}{p!q!}\,
K_{p,q,s}\,
(z)_p(z+b)_p
\Bigl((z+p+b)_{q-p}-(z+p)_{q-p}\Bigr),
\end{aligned} \tag{7}
$$

where

$$
K_{p,q,s}
=\varepsilon_{p+s}\varepsilon_q-\varepsilon_p\varepsilon_{q+s}.
$$

The diagonal terms $p=q$ cancel.

Extracting the coefficient of $t^n$ from (6), we obtain

$$
P_r(z)=
\sum_{\substack{s\ge1,\ 0\le p<q\\ p+q+s=n}}
\frac{n!(a)_s}{s!p!q!}\,K_{p,q,s}\,
(z)_p(z+b)_p
\Bigl((z+p+b)_{q-p}-(z+p)_{q-p}\Bigr). \tag{8}
$$

We now check the signs in this expansion. Under the condition $p+q+s=n$, symmetry of $\varepsilon$ gives

$$
\varepsilon_q=\varepsilon_{p+s},
\qquad
\varepsilon_{q+s}=\varepsilon_p.
$$

Therefore

$$
K_{p,q,s}=\varepsilon_{p+s}-\varepsilon_p.
$$

If $\varepsilon_p=0$, then $K_{p,q,s}\ge0$. If $\varepsilon_p=1$, then $p\ge r$; since $p<q$,

$$
p+s<q+s=n-p.
$$

But $p\ge r$ implies $n-p\le n-r$, hence

$$
r<p+s\le n-r,
$$

so $\varepsilon_{p+s}=1$ and $K_{p,q,s}=0$. Thus always

$$
K_{p,q,s}\ge0. \tag{9}
$$

It remains to note that, for $d=q-p\ge1$,

$$
(z+p+b)_d-(z+p)_d
=b\sum_{\ell=0}^{d-1}(z+p+b)_\ell
(z+p+\ell+1)_{d-\ell-1}. \tag{10}
$$

This is the elementary telescoping identity

$$
\prod_{\nu=0}^{d-1}(X+b+\nu)-\prod_{\nu=0}^{d-1}(X+\nu)
=b\sum_{\ell=0}^{d-1}
\Bigl(\prod_{\nu=0}^{\ell-1}(X+b+\nu)\Bigr)
\Bigl(\prod_{\nu=\ell+1}^{d-1}(X+\nu)\Bigr),
$$

with $X=z+p$. Since $b>0$, the right-hand side of (10) has nonnegative coefficients in $z$. Also $(z)_p$ and $(z+b)_p$ have nonnegative coefficients in $z$, and $(a)_s>0$. Combining this with (9) shows that every summand in (8) lies in $\mathbb R_{\ge0}[z]$. Hence $P_r(z)\succeq0$. This proves the Lemma. $\square$

From the Lemma and (3), for every $0\le i<m$,

$$
S_{i,j}\le0. \tag{11}
$$

### 3. Strict log-concavity and Abel summation

Strict log-concavity of $f_0,\dots,f_n$ means that the ratios

$$
\rho_i=\frac{f_i}{f_{i-1}}\qquad (1\le i\le n)
$$

satisfy

$$
\rho_1>\rho_2>\cdots>\rho_n.
$$

For $0\le h<m$,

$$
\frac{g_{h+1}}{g_h}
=\frac{f_{h+1}f_{n-h-1}}{f_hf_{n-h}}
=\frac{\rho_{h+1}}{\rho_{n-h}}.
$$

Because $h<m$, we have $h+1<n-h$, so $\rho_{h+1}>\rho_{n-h}$. Thus

$$
\Delta_h:=g_{h+1}-g_h>0\qquad (0\le h<m). \tag{12}
$$

Using (2), Abel summation gives

$$
\begin{aligned}
[z^j]Q_n^{\alpha,\beta}(z)
&=\sum_{k=0}^m B_{k,j}g_k\\
&=\sum_{k=0}^{m-1}B_{k,j}(g_k-g_m)\\
&=-\sum_{h=0}^{m-1}\Delta_h\sum_{k=0}^hB_{k,j}\\
&=-\sum_{h=0}^{m-1}\Delta_hS_{h,j}.
\end{aligned} \tag{13}
$$

Since $\Delta_h>0$ and $S_{h,j}\le0$, this already proves nonnegativity:

$$
[z^j]Q_n^{\alpha,\beta}(z)\ge0.
$$

It remains to prove strictness. We isolate the first partial sum $S_{0,j}$. By (3) with $i=0$,

$$
S_{0,j}=-[z^j]P_1(z).
$$

Since $\sum_{k=0}^n\binom nkD_k(z)=0$,

$$
P_1(z)=\sum_{k=1}^{n-1}\binom nkD_k(z)=-D_0(z)-D_n(z),
$$

and therefore

$$
P_1(z)
=(z)_n+(z+a+b)_n-(z+a)_n-(z+b)_n. \tag{14}
$$

Fix $j\in\{0,\dots,n-2\}$ and put $d=n-j$, so $d\ge2$. Let

$$
G_d(x)=[z^j](z+x)_n=e_d(x,x+1,\dots,x+n-1).
$$

Expanding $(z+x)_n=\prod_{\nu=0}^{n-1}(x+z+\nu)$ shows that

$$
G_d(x)=\sum_{u=0}^d c_ux^u
$$

with $c_u\ge0$, and $c_d=\binom nd>0$. From (14),

$$
[z^j]P_1(z)
=G_d(0)+G_d(a+b)-G_d(a)-G_d(b).
$$

The terms with $u=0$ and $u=1$ cancel, while for every $u\ge2$,

$$
(a+b)^u-a^u-b^u
=\sum_{\ell=1}^{u-1}\binom u\ell a^\ell b^{u-\ell}>0.
$$

Because $d\ge2$ and $c_d>0$, it follows that

$$
[z^j]P_1(z)
=\sum_{u=2}^d c_u\bigl((a+b)^u-a^u-b^u\bigr)>0.
$$

Hence

$$
S_{0,j}<0 \qquad (j=0,\dots,n-2). \tag{15}
$$

Finally, $\Delta_0=g_1-g_0>0$, and all other summands in (13) are nonnegative. Therefore, using (15),

$$
[z^j]Q_n^{\alpha,\beta}(z)
=-\sum_{h=0}^{m-1}\Delta_hS_{h,j}
\ge -\Delta_0S_{0,j}
>0
$$

for every $j=0,\dots,n-2$.

This proves the conjecture.

### References

[1] D. Karp, *Positivity of Toeplitz determinants formed by rising factorial series and properties of related polynomials*, Journal of Mathematical Sciences **193** (2013), 106–114; arXiv:1203.1482.

[2] D. Karp and S. M. Sitnik, *Log-convexity and log-concavity of hypergeometric-like functions*, Journal of Mathematical Analysis and Applications **364** (2010), 384–394.

## Source

Dmitry Karp, *Positivity of Toeplitz determinants formed by rising factorial series and properties of related polynomials*, **arXiv:1203.1482v1**, **Conjecture 1 and Equation (3), PDF p. 2**. Published in **Journal of Mathematical Sciences 193 (2013), 106–114**.

[Conjecture 1 (PDF, p. 2)](https://arxiv.org/pdf/1203.1482v1#page=2) · [arXiv:1203.1482v1](https://arxiv.org/abs/1203.1482v1) · [Journal article](https://doi.org/10.1007/s10958-013-1438-y)
