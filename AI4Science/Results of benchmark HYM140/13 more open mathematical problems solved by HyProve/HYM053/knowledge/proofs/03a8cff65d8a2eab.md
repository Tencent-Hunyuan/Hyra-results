# Verified proof

[Back to knowledge](../../KNOWLEDGE.md#fact-03a8cff65d8a2eab)

<!-- hyra:body -->
Let

$$
\|p\|_{s,\mathbb T}:=\max_{|z|=1}|z-1|^s|p(z)|,\qquad
M_n^{(s)}:=\min_{\substack{p\ \mathrm{monic}\\ \deg p=n}}\|p\|_{s,\mathbb T}.
$$

Fix $s>0$ and $0<\alpha<1$. Put $\beta=1-\alpha$,

$$
d_n:=\lfloor \beta n\rfloor,\qquad m_n:=n-d_n,\qquad
r_n:=1-(n+1)^{-1/2},\qquad \varepsilon_n:=(n+1)^{-2}.
$$

Then $d_n\to\infty$, $d_n/n\to\beta$, and $m_n/n\to\alpha$.

For $k\ge0$ let $A_0:=1$ and $A_k:=s(s+1)\cdots(s+k-1)/k!$ for $k\ge1$. Thus $(1-w)^{-s}=\sum_{k\ge0}A_kw^k$ in $|w|<1$. Define

$$
T_n(w):=\sum_{k=0}^{d_n}A_kr_n^kw^k,\qquad
B_n(w):=(1-\varepsilon_n w)^{m_n},\qquad
G_n(w):=T_n(w)B_n(w),
$$

and

$$
p_n(z):=z^nG_n(1/z).
$$

Equivalently,

$$
p_n(z)=\left(\sum_{k=0}^{d_n}A_kr_n^kz^{d_n-k}\right)(z-\varepsilon_n)^{m_n}.
$$

Because $G_n(0)=1$, $p_n$ is monic of degree $n$. Also $G_n$ has degree $d_n+m_n=n$: if $d_n=0$ this comes from $B_n$, and otherwise from the nonzero product of the leading coefficients $A_{d_n}r_n^{d_n}$ and $(-\varepsilon_n)^{m_n}$. Since $\varepsilon_n>0$ and all coefficients in the first factor of the displayed expression for $p_n$ are positive, $p_n$ has exactly $m_n$ zeros equal to $\varepsilon_n$.

We first record the lower bound. If $p$ is monic of degree $n$, set $G(w):=w^np(1/w)$. Then $G(0)=1$, $\deg G\le n$, and for $z\in\mathbb T$, with $w=1/z$,

$$
|z-1|^s|p(z)|=|(1-w)^sG(w)|.
$$

Let $\phi(w):=(1-w)^s$, with the branch analytic in $|w|<1$ and $\phi(0)=1$. Then $F:=\phi G$ is holomorphic in the disk, continuous on the closed disk, and $F(0)=1$. By the maximum modulus principle,

$$
\|p\|_{s,\mathbb T}=\max_{|w|=1}|F(w)|\ge |F(0)|=1.
$$

Hence $M_n^{(s)}\ge1$.

Next we prove that the displayed $p_n$ have norms tending to $1$. For $0<r<1$,

$$
\left\|\phi(w)(1-rw)^{-s}\right\|_{\infty,\mathbb T}=\left(\frac2{1+r}\right)^s.
$$

Indeed, on $w=e^{i\theta}$ and $x=\cos\theta$, the square of the modulus before taking the $s/2$-power is

$$
R_r(x):=\frac{|1-w|^2}{|1-rw|^2}
=\frac{2(1-x)}{1+r^2-2rx}.
$$

Its derivative is

$$
R'_r(x)=\frac{-2(1-r)^2}{(1+r^2-2rx)^2}<0,
$$

so the maximum is at $x=-1$, giving $R_r(-1)=4/(1+r)^2$.

Let $L:=\lceil s\rceil$. For every $k\ge1$,

$$
A_k=\prod_{j=1}^k\frac{s+j-1}{j}
\le \prod_{j=1}^k\frac{L+j-1}{j}
=\binom{L+k-1}{k}\le (L+1)^L k^L .
$$

For $0<r<1$ and $d\ge1$,

$$
\sum_{k>d}A_kr^k
\le C_L r^d\left(d^L(1-r)^{-1}+(1-r)^{-L-1}\right),
$$

where $C_L$ depends only on $L$. To see this, write $k=d+j$, use
$(d+j)^L\le2^{L-1}(d^L+j^L)$, $\sum_{j\ge1}r^j\le(1-r)^{-1}$, and

$$
\sum_{j\ge1}j^Lr^j\le L!\sum_{j\ge1}\binom{j+L}{L}r^j\le L!(1-r)^{-L-1}.
$$

For our $d_n,r_n$, for all large $n$ we have $d_n\ge\beta n/2$, while $1-r_n=(n+1)^{-1/2}$ and

$$
r_n^{d_n}\le \exp(-d_n(1-r_n))\le \exp\!\left(-\frac{\beta n}{2\sqrt{n+1}}\right).
$$

The bracketed polynomial factor grows at most like a fixed power of $n$, so

$$
\sum_{k>d_n}A_kr_n^k\longrightarrow0.
$$

On $\mathbb T$, $|\phi(w)|\le2^s$. Therefore

$$
\|\phi T_n\|_{\infty,\mathbb T}
\le \left\|\phi(1-r_nw)^{-s}\right\|_{\infty,\mathbb T}
+2^s\sum_{k>d_n}A_kr_n^k
=\left(\frac2{1+r_n}\right)^s+o(1)\longrightarrow1.
$$

Also

$$
\|B_n\|_{\infty,\mathbb T}=(1+\varepsilon_n)^{m_n}
\le \exp(m_n\varepsilon_n)\le \exp\!\left(\frac n{(n+1)^2}\right)\longrightarrow1.
$$

Thus

$$
\|p_n\|_{s,\mathbb T}=\|\phi G_n\|_{\infty,\mathbb T}
\le \|\phi T_n\|_{\infty,\mathbb T}\|B_n\|_{\infty,\mathbb T}
\longrightarrow1.
$$

Since every monic polynomial has norm at least $1$, $\|p_n\|_{s,\mathbb T}\to1$. Since $1\le M_n^{(s)}\le\|p_n\|_{s,\mathbb T}$, also $M_n^{(s)}\to1$, and consequently $\|p_n\|_{s,\mathbb T}/M_n^{(s)}\to1$.

We now check coefficientwise convergence of the reversed polynomials $G_n$. The coefficient of $w^j$ in $B_n$ is $b_{j,n}=\binom{m_n}{j}(-\varepsilon_n)^j$ for $0\le j\le m_n$. For each fixed $j\ge1$,

$$
|b_{j,n}|\le \frac{m_n^j\varepsilon_n^j}{j!}
\le \frac{n^j}{j!(n+1)^{2j}}\longrightarrow0,
$$

and $b_{0,n}=1$. For each fixed $k$, the coefficient of $w^k$ in $T_n$ is $A_kr_n^k$ for all large $n$, hence tends to $A_k$. The coefficient of $w^k$ in $G_n=T_nB_n$ is the finite sum of the convolutions of these fixed-order coefficients, so it tends to $A_k$. Hence $G_n\to(1-w)^{-s}$ coefficientwise.

Finally, choose $\varphi\in C_c(\mathbb C)$ with $0\le\varphi\le1$, $\varphi=1$ on $|z|\le1/2$, and $\operatorname{supp}\varphi\subset\{|z|<3/4\}$. For all large $n$, $\varepsilon_n<1/2$. If $\nu_n$ is the normalized zero-counting measure of $p_n$, then the $m_n$ roots at $\varepsilon_n$ give

$$
\int\varphi\,d\nu_n\ge \frac{m_n}{n}\longrightarrow\alpha>0.
$$

On the other hand, $\int\varphi\,dm_{\mathbb T}=0$, because $\varphi$ vanishes in a neighborhood of $\mathbb T$. Thus $(\nu_n)$ does not converge weak-* to $m_{\mathbb T}$, even though the polynomials have degree $n$, have norms asymptotic to the true minimum, and their reversed polynomials converge coefficientwise to $(1-w)^{-s}$.
<!-- hyra:end-body -->
