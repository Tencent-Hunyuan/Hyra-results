# Verified proof

[Back to knowledge](../../KNOWLEDGE.md#fact-9be056bfe7cc3dc3)

<!-- hyra:body -->
Let $S(t)$ be the heat semigroup. We first record the continuity fact needed to pass pointwise limits. If $h$ is bounded on $(0,T)\times\mathbb R^N$ and $\alpha\ge0$, then

$$
J(t,x):=\int_0^t e^{-\alpha(t-s)}S(t-s)h(s,\cdot)(x)\,ds
$$

is continuous in $x$ for each fixed $t>0$. Indeed, from the explicit kernel,

$$
\int_{\mathbb R^N}|\partial_{x_i}G_r(y)|\,dy\le (2r)^{-1/2},
$$

so $\|\nabla S(r)\phi\|_\infty\le C_Nr^{-1/2}\|\phi\|_\infty$. If $x_k\to x$, split the $s$-integral in $J(t,x_k)-J(t,x)$ into $[0,t-\eta]$ and $[t-\eta,t]$; the first part is bounded by $C_{N,\alpha,T,t}\|h\|_\infty |x_k-x|\eta^{-1/2}$, the second by $4\eta\|h\|_\infty$. Choosing $\eta$ small and then $k$ large gives the claim. In particular, every F014 solution with an $L^\infty$ potential is continuous in $x$ for positive time, because its mild formula has this form.

Let $M\ge0$, let $a,b\in L^\infty((0,T)\times\mathbb R^N)$ satisfy $-M\le a\le b\le M$ a.e., and let $v_0\in L^\infty(\mathbb R^N)$, $v_0\ge0$ a.e. By F014, the potentials $a,b$ have unique bounded mild solutions $V^a,V^b$ with datum $v_0$, and $V^a(t,x)\ge0$ for all $t,x$.

Set

$$
r:=V^b-V^a,\qquad F:=(b-a)V^a\ge0,\qquad B:=b+M\in[0,2M].
$$

Subtracting the mild formulas gives

$$
r(t)=\int_0^tS(t-s)\bigl(b(s)r(s)+F(s)\bigr)\,ds,\qquad r(0)=0. \tag{1}
$$

We prove $r\ge0$. Define $R_0:=0$ and

$$
R_{n+1}(t,x):=\int_0^t e^{-M(t-s)}S(t-s)\bigl(B(s)R_n(s)+F(s)\bigr)(x)\,ds. \tag{2}
$$

By the continuity observation, each $R_n$ is continuous in $x$ for fixed $t$. Since $B\ge0$ and $F\ge0$, induction gives $R_n\ge0$. For $0<\tau\le T$ put

$$
Q_n(\tau):=\sup_{0<t\le\tau,\ x\in\mathbb R^N}|R_{n+1}(t,x)-R_n(t,x)|.
$$

Here $Q_0(T)<\infty$ because $F$ is bounded. Subtracting consecutive iterates and using $0\le B\le2M$,

$$
Q_{n+1}(\tau)\le 2M\int_0^\tau Q_n(s)\,ds.
$$

Hence $Q_n(\tau)\le Q_0(T)(2M\tau)^n/n!$, so $R_n$ converges uniformly on $(0,T]\times\mathbb R^N$ to a nonnegative continuous-in-$x$ function $R$. Passing to the limit in (2),

$$
R(t)=\int_0^t e^{-M(t-s)}S(t-s)\bigl(B(s)R(s)+F(s)\bigr)\,ds. \tag{3}
$$

We claim that $R$ also satisfies (1). Write $H(s):=B(s)R(s)+F(s)$. Using Tonelli, $S(t-s)S(s-\sigma)=S(t-\sigma)$, and (3),

$$
\begin{aligned}
\int_0^t S(t-s)MR(s)\,ds
&=\int_0^t\int_0^s Me^{-M(s-\sigma)}
 S(t-s)S(s-\sigma)H(\sigma)\,d\sigma\,ds\\
&=\int_0^t\bigl(1-e^{-M(t-\sigma)}\bigr)S(t-\sigma)H(\sigma)\,d\sigma .
\end{aligned}
$$

This identity remains true when $M=0$, both sides being zero. Therefore

$$
\begin{aligned}
\int_0^tS(t-s)\bigl(b(s)R(s)+F(s)\bigr)\,ds
&=\int_0^tS(t-s)\bigl(H(s)-MR(s)\bigr)\,ds\\
&=\int_0^t e^{-M(t-s)}S(t-s)H(s)\,ds
=R(t).
\end{aligned}
$$

Thus $R$ and $r$ solve the same inhomogeneous mild equation (1). Their difference solves the homogeneous bounded-potential equation with potential $b$ and zero initial datum; F014 uniqueness gives $r=R$. Hence $r\ge0$, proving $V^a\le V^b$.

Now assume $|a|\le M$. Apply the preceding comparison to $(-M,a)$ and $(a,M)$, with the same nonnegative datum $v_0$. The solutions for the constant potentials are

$$
V^{-M}(t)=e^{-Mt}S(t)v_0,\qquad V^{M}(t)=e^{Mt}S(t)v_0,
$$

because

$$
S(t)v_0+\int_0^t S(t-s)\bigl(\pm M e^{\pm Ms}S(s)v_0\bigr)\,ds
=S(t)v_0+\int_0^t \pm M e^{\pm Ms}S(t)v_0\,ds
=e^{\pm Mt}S(t)v_0.
$$

Consequently

$$
0\le e^{-Mt}S(t)v_0\le V^a(t)\le e^{Mt}S(t)v_0
$$

for every $0<t\le T$ and $x\in\mathbb R^N$. This also covers $M=0$, where $a\equiv0$ and all three expressions equal $S(t)v_0$.
<!-- hyra:end-body -->
