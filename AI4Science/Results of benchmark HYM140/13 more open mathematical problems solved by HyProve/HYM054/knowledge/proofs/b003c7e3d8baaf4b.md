# Verified proof

[Back to knowledge](../../KNOWLEDGE.md#fact-b003c7e3d8baaf4b)

<!-- hyra:body -->
Proof. Throughout use the convention $0^\alpha=0$ for $\alpha>0$. We also record one elementary compactification fact. If $y\in\mathbb C$, $e>0$, then

$$
\lim_{|X|\to\infty}\frac{|1-iyX|}{(1+X^2)^{1/2}}=|y|,
$$

because, writing $y=p+iq$, the square of the left-hand side is

$$
\frac{(1+qX)^2+p^2X^2}{1+X^2}\longrightarrow p^2+q^2=|y|^2.
$$

Thus every finite product of such factors with positive exponents extends continuously to the one-point compactification $\widehat{\mathbb R}=\mathbb R\cup\{\infty\}$ by assigning at $\infty$ the corresponding product of the limiting absolute values; the convention $0^\alpha=0$ makes positive real powers continuous at $0$. For such an extended continuous function $P$,

$$
\sup_{X\in\mathbb R}P(X)=\max_{X\in\widehat{\mathbb R}}P(X):
$$

one inequality is immediate, and if the maximum is attained only at $\infty$, then $P(\infty)=\lim_{n\to\infty}P(X_n)\le\sup_{\mathbb R}P$ for any $X_n\to\infty$.

First assume that every $p_k=0$, so $x_k=iq_k$. Put $n_k=ms_k\in\mathbb Z_{>0}$, let $\lambda=\min_k s_k$, and choose $k_0$ with $s_{k_0}=\lambda$. Then

$$
M:=m\lambda=ms_{k_0}=n_{k_0}\in\mathbb Z_{>0},
\qquad
t_k:=\frac{s_k}{\lambda},
\qquad
n_k=ms_k=Mt_k.
$$

Hence $t_k\ge1$, $\min_k t_k=1$, $Mt_k\in\mathbb Z_{>0}$, and $s_k=\lambda t_k$. Let $T=\sum_kt_k=S/\lambda$. The weighted mean with weights $t_k$ is still

$$
\frac{\sum_kt_kx_k}{\sum_kt_k}
=\frac{\lambda^{-1}\sum_ks_kx_k}{\lambda^{-1}S}
=\bar x .
$$

For each $k$ set

$$
a_k=\frac{x_k+1}{x_k-1}.
$$

Since $x_k$ is purely imaginary, $x_k\ne1$, $|a_k|=1$, and $a_k\ne1$. For $b\in\mathbb T$ and $|z|<1$, define

$$
L_b(z)=\int_0^1\frac{-z/b}{1-\tau z/b}\,d\tau .
$$

With $q=z/b$, the power-series expansion gives

$$
L_b(z)=-\sum_{n=0}^{\infty}\frac{q^{n+1}}{n+1},
$$

so $e^{L_b(z)}=1-z/b$; differentiating this identity on $\mathbb D$ gives $L_b'(z)=1/(z-b)$. Define

$$
g(z)=\prod_{k=1}^N\exp(t_kL_{a_k}(z)).
$$

Then

$$
g(z)^M
=\prod_{k=1}^N(1-z/a_k)^{Mt_k}
=C\prod_{k=1}^N(z-a_k)^{Mt_k},
\qquad
C=\prod_{k=1}^N(-a_k^{-1})^{Mt_k}\ne0.
$$

Thus the datum $(N,M,C,(a_k),(t_k),g)$ satisfies every hypothesis of predecessor `e4a32bea2487260c`: $N,M$ are positive integers, $C\ne0$, all $a_k$ lie on $\mathbb T$, coincidences are allowed, $t_k\ge1$, $\min_kt_k=1$, $Mt_k\in\mathbb Z_{>0}$, and $g$ is an analytic branch with $g^M=C\prod(z-a_k)^{Mt_k}$. Predecessor `e4a32bea2487260c` therefore supplies continuous radial boundary functions $F_g,G_g$, attained norms, and

$$
\|g'\|_{\mathbb T}:=\max_{\eta\in\mathbb T}|G_g(\eta)|
\le \frac T2\max_{\eta\in\mathbb T}|F_g(\eta)|
=\frac T2\|g\|_{\mathbb T}. \tag{1}
$$

We identify $F_g$. If $\eta\in\mathbb T$ is not among the $a_k$, radial passage in the integral defining $L_{a_k}$ gives

$$
F_g(\eta)=\prod_{k=1}^N\exp(t_kL_{a_k}(\eta)),
\qquad
e^{L_{a_k}(\eta)}=1-\eta/a_k.
$$

If $\eta=a_j$ for one or more indices, then for each such index $e^{L_{a_j}(r\eta)}=1-r$, while all other factors have nonzero finite limits; hence $F_g(\eta)=0$. Thus, for every $\eta\in\mathbb T$,

$$
|F_g(\eta)|=\prod_{k=1}^N|1-\eta/a_k|^{t_k}. \tag{2}
$$

Since every $a_k\ne1$, $g$ itself is holomorphic near $1$, $g(1)\ne0$, and $F_g(1)=g(1)$, $G_g(1)=g'(1)$. Directly,

$$
\frac{g'(1)}{g(1)}
=\sum_{k=1}^N\frac{t_k}{1-a_k}.
$$

Because $a_k=(x_k+1)/(x_k-1)$,

$$
\frac1{1-a_k}=\frac{1-x_k}{2},
$$

so

$$
\frac{g'(1)}{g(1)}
=\frac12\sum_{k=1}^Nt_k(1-x_k)
=\frac T2(1-\bar x). \tag{3}
$$

Since $T>0$, equations (1), (3), and the equality $G_g(1)=g'(1)$ give

$$
|1-\bar x|\,|g(1)|\le \|g\|_{\mathbb T}. \tag{4}
$$

Parametrize $\mathbb T\setminus\{-1\}$ by $z(X)=(1+iX)/(1-iX)$, $X\in\mathbb R$. For finite $X$,

$$
\frac{1-z(X)/a_k}{1-1/a_k}
=\frac{1-ix_kX}{1-iX}.
$$

Combining this identity with (2), including the root case where both sides have a zero factor and $F_g=0$, gives

$$
\frac{|F_g(z(X))|}{|g(1)|}
=
\prod_{k=1}^N\frac{|1-ix_kX|^{t_k}}{(1+X^2)^{t_k/2}}
=:B_t(X).
$$

At the missing point $z=-1$, the compactification fact gives the endpoint value

$$
B_t(\infty)=\prod_{k=1}^N|x_k|^{t_k}.
$$

Because predecessor `e4a32bea2487260c` says $F_g$ is continuous and $\|g\|_{\mathbb T}=\max_{\mathbb T}|F_g|$, and because $X\mapsto z(X)$ is a bijection from $\mathbb R$ onto $\mathbb T\setminus\{-1\}$,

$$
\sup_{X\in\mathbb R}B_t(X)
=\max_{X\in\widehat{\mathbb R}}B_t(X)
=\frac{\|g\|_{\mathbb T}}{|g(1)|}.
$$

Together with (4),

$$
\sup_{X\in\mathbb R}B_t(X)\ge |1-\bar x|. \tag{5}
$$

For the original weights $s_k=\lambda t_k$,

$$
B(X)=B_t(X)^\lambda\qquad(X\in\mathbb R),
$$

and the same equality holds at $\infty$ by the endpoint values and the convention $0^\lambda=0$. Since $r\mapsto r^\lambda$ is increasing and continuous on $[0,\infty)$,

$$
\sup_{X\in\mathbb R}B(X)
=
\left(\sup_{X\in\mathbb R}B_t(X)\right)^\lambda.
$$

In the present purely imaginary case,

$$
A:=|1-\bar x|=|1-i\bar q|=\sqrt{1+\bar q^2}\ge1.
$$

Using $\lambda\ge1$ and (5),

$$
\sup_{X\in\mathbb R}B(X)\ge A^\lambda\ge A=|1-\bar x|.
$$

This proves the desired inequality when all $p_k=0$.

Now return to general $x_k=p_k+iq_k$ with $p_k\ge0$, and set $\widetilde x_k=iq_k$. Let $\widetilde B$ be the corresponding product with the same weights $s_k$. Its weighted mean is $i\bar q$, and the pure-imaginary case already proved gives

$$
\sup_{X\in\mathbb R}\widetilde B(X)\ge |1-i\bar q|=\sqrt{1+\bar q^2}. \tag{6}
$$

For each real $X$,

$$
|1-ix_kX|^2=(1+q_kX)^2+p_k^2X^2\ge(1+q_kX)^2=|1-i\widetilde x_kX|^2,
$$

so $B(X)\ge\widetilde B(X)$. Hence

$$
\sup_XB(X)\ge \sup_X\widetilde B(X)\ge \sqrt{1+\bar q^2}.
$$

Since $\bar p\le2$,

$$
1+\bar q^2-|1-\bar x|^2
=
1+\bar q^2-\bigl((1-\bar p)^2+\bar q^2\bigr)
=
\bar p(2-\bar p)\ge0,
$$

and therefore

$$
\sup_XB(X)\ge \sqrt{1+\bar q^2}\ge |1-\bar x|.
$$

This proves the non-strict assertion in full generality.

For strictness, assume some $p_j>0$. Then $\bar p>0$. If $0<\bar p<2$, the preceding difference is strictly positive, so

$$
\sup_XB(X)\ge\sqrt{1+\bar q^2}>|1-\bar x|.
$$

It remains to treat $\bar p=2$ with $\bar q\ne0$. Here

$$
A:=|1-\bar x|=\sqrt{1+\bar q^2}>1.
$$

Use the continuous extensions of $B$ and $\widetilde B$ to $\widehat{\mathbb R}$:

$$
\widetilde B(\infty)=\prod_{k=1}^N|q_k|^{s_k},
\qquad
B(\infty)=\prod_{k=1}^N|x_k|^{s_k}.
$$

Let $\mathcal M=\max_{\widehat{\mathbb R}}\widetilde B=\sup_{\mathbb R}\widetilde B$. By (6), $\mathcal M\ge A>1$, while $\widetilde B(0)=1$; hence an extended maximizer $X_0$ of $\widetilde B$ is not $0$.

If such an $X_0$ is finite, then $X_0\ne0$. Since $\widetilde B(X_0)=\mathcal M>1$, every factor of $\widetilde B(X_0)$ is positive. For the chosen index $j$,

$$
|1-ix_jX_0|^2
=(1+q_jX_0)^2+p_j^2X_0^2
>(1+q_jX_0)^2,
$$

and for all other indices the corresponding squared factors are no smaller than in $\widetilde B$. Therefore

$$
B(X_0)>\widetilde B(X_0)=\mathcal M\ge A,
$$

so $\sup_{\mathbb R}B>A$.

If no finite maximizer exists, then the extended maximum is attained only at $\infty$, so

$$
\mathcal M=\widetilde B(\infty)=\prod_{k=1}^N|q_k|^{s_k}>1.
$$

Thus every $q_k\ne0$. Hence

$$
B(\infty)=\prod_{k=1}^N\sqrt{p_k^2+q_k^2}^{\,s_k}
>
\prod_{k=1}^N|q_k|^{s_k}
=\mathcal M\ge A,
$$

because $p_j>0$ for at least one $j$ and $p_k\ge0$ for every $k$. Since $\sup_{\mathbb R}B=\max_{\widehat{\mathbb R}}B\ge B(\infty)$, again $\sup_{\mathbb R}B>A$.

The remaining endpoint alternative $\bar p=2$, $\bar q=0$, is not claimed to be strict, and the case $\bar p=0$ was included in the pure-imaginary argument. This completes the proof.
<!-- hyra:end-body -->
