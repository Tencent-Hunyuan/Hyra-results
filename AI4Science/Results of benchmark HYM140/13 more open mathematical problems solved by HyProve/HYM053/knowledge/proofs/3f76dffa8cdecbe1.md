# Verified proof

[Back to knowledge](../../KNOWLEDGE.md#fact-3f76dffa8cdecbe1)

<!-- hyra:body -->
Let $G=G_n$, $F=\phi G$, $M=M_n$, $G^{\mathrm r}(w)=w^nG(1/w)$, and $P(w)=G(w)+wG^{\mathrm r}(w)$. By F004 the minimum is attained; by F017 the minimizer is unique, has real coefficients and exact degree $n$, the active set

$$
E:=\{w\in\mathbb T:|F(w)|=M\}
$$

has $n+1$ distinct points, $G$ has no zero on $\mathbb T$, and $P(w)=\prod_{\eta\in E}(w-\eta)$. Since $F(0)=1$, the maximum-modulus principle gives $M\ge1>0$, so $1\notin E$.

Define

$$
U(w):=(1-w)G'(w)-sG(w),\qquad U^{\mathrm r}(w):=w^nU(1/w).
$$

Both $U$ and $U^{\mathrm r}$ are polynomials of degree at most $n$.

For $w$ on a small arc of $\mathbb T\setminus\{1\}$, put

$$
Y(w):=(1-w)^s(1-w^{-1})^sG(w)G(w^{-1}),
$$

with the principal branches. On $\mathbb T$, $Y(w)=|F(w)|^2$, because $G$ has real coefficients. Also $G(w^{-1})=w^{-n}G^{\mathrm r}(w)$. Logarithmic differentiation gives

$$
\frac{Y'}{Y}
=
s\left(-\frac1{1-w}+\frac1{w(w-1)}\right)
+\frac{G'}{G}-\frac n w+\frac{(G^{\mathrm r})'}{G^{\mathrm r}}.
\tag{1}
$$

Now

$$
\frac{G'}{G}=\frac{U}{(1-w)G}+\frac{s}{1-w}.
$$

From

$$
U^{\mathrm r}(w)=(w-1)\bigl(nG^{\mathrm r}(w)-w(G^{\mathrm r})'(w)\bigr)-sG^{\mathrm r}(w),
$$

which follows by differentiating $G(w^{-1})=w^{-n}G^{\mathrm r}(w)$, we also have

$$
-\frac n w+\frac{(G^{\mathrm r})'}{G^{\mathrm r}}
=
\frac{U^{\mathrm r}}{w(1-w)G^{\mathrm r}}+\frac{s}{w(1-w)}.
$$

Since $1/[w(w-1)]=-1/[w(1-w)]$, the terms involving only $s$ cancel in (1), and hence

$$
\frac{Y'}{Y}
=
\frac{U}{(1-w)G}
+
\frac{U^{\mathrm r}}{w(1-w)G^{\mathrm r}}.
\tag{2}
$$

Let $\eta\in E$. Then $Y$ has a maximum on $\mathbb T$ at $\eta$, so $Y'(\eta)=0$. Also $\eta\ne1$, $G(\eta)\ne0$, and $F017$ gives $P(\eta)=0$, i.e. $\eta G^{\mathrm r}(\eta)=-G(\eta)$. Evaluating (2) at $\eta$ therefore yields

$$
0=\frac{U(\eta)-U^{\mathrm r}(\eta)}{(1-\eta)G(\eta)},
$$

so $U(\eta)=U^{\mathrm r}(\eta)$. The polynomial $U-U^{\mathrm r}$ has degree at most $n$ and vanishes at all $n+1$ points of $E$; hence $U\equiv U^{\mathrm r}$. This proves the self-reciprocal identity and, by coefficient comparison, the displayed relations.

With $U=U^{\mathrm r}$, equation (2) simplifies to

$$
\frac{Y'}{Y}
=
\frac{U(w)P(w)}{w(1-w)G(w)G^{\mathrm r}(w)}
\tag{3}
$$

on every arc of $\mathbb T\setminus\{1\}$. Choose the arguments of the active points as

$$
0<\theta_0<\theta_1<\cdots<\theta_n<2\pi,\qquad
E=\{e^{i\theta_0},\dots,e^{i\theta_n}\}.
$$

The one arc of $\mathbb T\setminus E$ containing $1$ is $(e^{i\theta_n},e^{i\theta_0})$ through angle $2\pi$. Consider the other $n$ arcs, with angles $(\theta_j,\theta_{j+1})$ for $0\le j<n$. On each such arc the function $\theta\mapsto Y(e^{i\theta})$ is differentiable and has the same endpoint value $M^2$. By Rolle's theorem there exists $t_j\in(\theta_j,\theta_{j+1})$ with $Y'(e^{it_j})=0$. The point $\tau_j:=e^{it_j}$ is neither active nor equal to $1$, so $P(\tau_j)\ne0$; also $G(\tau_j)\ne0$ by F017. Equation (3) then forces $U(\tau_j)=0$. The $n$ points $\tau_0,\dots,\tau_{n-1}$ are distinct zeros of $U$ on $\mathbb T$.

Since $\deg U\le n$, these are all zeros of $U$, each simple, and $U$ has exact degree $n$. No zero lies in $E$ or at $1$, and no zero lies in the arc containing $1$. This proves the interlacing assertion.

Finally, writing $G(w)=\sum_{k=0}^n b_kw^k$ and $b_{n+1}=0$, the coefficient of $w^k$ in $U$ is $u_k=(k+1)b_{k+1}-(s+k)b_k$. The polynomial identity $U(w)=w^nU(1/w)$ is exactly $u_k=u_{n-k}$ for $0\le k\le n$, and the case $k=0$ gives $s-b_1=(s+n)b_n$.
<!-- hyra:end-body -->
