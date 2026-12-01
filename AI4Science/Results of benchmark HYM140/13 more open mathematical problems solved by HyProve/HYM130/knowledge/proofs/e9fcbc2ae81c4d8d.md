# Verified proof

[Back to knowledge](../../KNOWLEDGE.md#fact-e9fcbc2ae81c4d8d)

<!-- hyra:body -->
Write $s(r)=v'(r)$ for $r\ge0$. Since $v$ is even and convex, $s(0)=0$ and $s$ is nondecreasing and nonnegative on $[0,\infty)$.

First prove convexity of the gauge. Let $g(r)=Q(r)^{-2}$ on $[0,\infty)$. Because $f>0$, $Q(0)=1$, $Q(r)>0$ for every finite $r$, and $Q(r)\downarrow0$ as $r\to\infty$. Also

$$
Q'(r)=-2f(r),\qquad Q''(r)=-2f'(r)=2s(r)f(r).
$$

For every $r\ge0$,

$$
f(r)=\int_r^\infty s(t)f(t)\,dt
$$

because $f(r)-f(R)=\int_r^R s(t)f(t)\,dt$ and $f(R)\to0$ as $R\to\infty$. As $s(t)\ge s(r)$ for $t\ge r$,

$$
f(r)\ge s(r)\int_r^\infty f(t)\,dt=\frac{s(r)Q(r)}2.
$$

Now, for $r>0$,

$$
g'(r)=-2Q(r)^{-3}Q'(r)=4f(r)Q(r)^{-3}>0,
$$

and

$$
\begin{aligned}
g''(r)
&=6Q(r)^{-4}(Q'(r))^2-2Q(r)^{-3}Q''(r)\\
&=\frac{24f(r)^2}{Q(r)^4}-\frac{4s(r)f(r)}{Q(r)^3}\\
&=\frac{4f(r)}{Q(r)^4}\bigl(6f(r)-s(r)Q(r)\bigr)\ge0,
\end{aligned}
$$

since $sQ\le2f$. The same formula extends continuously to $r=0$ with $s(0)=0$. Hence $g$ is convex and nondecreasing on $[0,\infty)$. For real $x,y$ and $\lambda\in[0,1]$, the triangle inequality gives

$$
|\lambda x+(1-\lambda)y|\le \lambda|x|+(1-\lambda)|y|.
$$

Using that $g$ is nondecreasing and convex,

$$
g(|\lambda x+(1-\lambda)y|)
\le g(\lambda|x|+(1-\lambda)|y|)
\le \lambda g(|x|)+(1-\lambda)g(|y|).
$$

Thus $x\mapsto Q(|x|)^{-2}$ is convex and even. Therefore $A_n$ is the sublevel set of a sum of one-dimensional convex even functions, so $A_n$ is symmetric and convex. Since $g$ is continuous and $g(r)\to\infty$, $A_n$ is closed and bounded, hence compact Borel.

Next compute the mass of $A_n$. Let $X\sim\nu$, and let $R=|X|$. Since $f>0$, $Q$ is continuous and strictly decreasing from $Q(0)=1$ to $0$. Thus $U=Q(R)$ is uniform on $(0,1)$: for $0<u<1$, with $r=Q^{-1}(u)$,

$$
\mathbb P(U\le u)=\mathbb P(R\ge r)=Q(r)=u.
$$

Set $Y=U^{-2}=Q(|X|)^{-2}$. Then $Y\ge1$ and, for $y\ge1$,

$$
\mathbb P(Y>y)=\mathbb P(U<y^{-1/2})=y^{-1/2}.
$$

Equivalently, $Y$ has density $\frac12y^{-3/2}\mathbf 1_{y\ge1}\,dy$.

Let $X_1,\dots,X_n$ be independent with law $\nu$, let $Y_i=Q(|X_i|)^{-2}$, and let $S=\sum_{i=1}^nY_i$. We prove $\mathbb P(S\le M(c)n^2)\ge c$. Put

$$
B=M(c)n^2,\qquad T=\frac B2.
$$

Since $c\in(0,1)$, $M(c)>9/2$, so $T\ge M(c)/2>1$. If $S>B$, then either $\max_iY_i>T$, or all $Y_i\le T$ and $S=\sum_iY_i\mathbf 1_{Y_i\le T}>B$. By a union bound and then Markov's inequality,

$$
\begin{aligned}
\mathbb P(S>B)
&\le \mathbb P(\max_iY_i>T)
 +\mathbb P\left(\sum_{i=1}^nY_i\mathbf 1_{Y_i\le T}>B\right)\\
&\le nT^{-1/2}
 +\frac{n\,\mathbb E[Y\mathbf 1_{Y\le T}]}{B}.
\end{aligned}
$$

The density of $Y$ gives

$$
\mathbb E[Y\mathbf 1_{Y\le T}]
=\int_1^T y\cdot\frac12y^{-3/2}\,dy
=\sqrt T-1\le\sqrt T.
$$

Consequently,

$$
\mathbb P(S>B)
\le \frac{n}{\sqrt T}+\frac{n\sqrt T}{B}
=\sqrt{\frac2{M(c)}}+\frac1{\sqrt{2M(c)}}
=\frac3{\sqrt{2M(c)}}=1-c,
$$

by the definition $M(c)=9/[2(1-c)^2]$. Hence $\mu(A_n)=\mathbb P(S\le B)\ge c$.

Finally bound the gradient on $A_n$. If $r>0$, active fact `976e029838fca527` (F001), applied to this one-dimensional $v$, gives for the one-sided tail $q=\int_r^\infty f=Q(r)/2$

$$
v'(r)\le \frac1{\sqrt2\,q}=\frac{\sqrt2}{Q(r)}.
$$

For $r=0$, $v'(0)=0$, so the same inequality holds. Since $v$ is even, $v'$ is odd and $|v'(x)|=v'(|x|)$. Therefore, for every $x\in A_n$,

$$
\begin{aligned}
\|\nabla V(x)\|_2^2
&=\sum_{i=1}^n |v'(x_i)|^2
=\sum_{i=1}^n v'(|x_i|)^2\\
&\le 2\sum_{i=1}^n Q(|x_i|)^{-2}
\le 2M(c)n^2.
\end{aligned}
$$

Thus $\|\nabla V(x)\|_2\le\sqrt{2M(c)}\,n=3n/(1-c)=K(c)n$, completing the proof.
<!-- hyra:end-body -->
