# Verified proof

[Back to knowledge](../../KNOWLEDGE.md#fact-a64ebba9356ac6ee)

<!-- hyra:body -->
Proof. Since $W$ is radial, write $W(x)=w(|x|)$ for $r\ge0$. Fix $e\in S^{d-1}$ and note that $t\mapsto W(te)=w(|t|)$ is even and convex. Hence $w$ is convex and nondecreasing on $[0,\infty)$: for $0\le s\le r$, convexity of $t\mapsto w(|t|)$ and $w(0)\le w(r)$ give

$$
w(s)\le\left(1-\frac{s}{r}\right)w(0)+\frac{s}{r}w(r)\le w(r).
$$

In particular $w'(r)\ge0$ for $r>0$, and $w'$ is nondecreasing on $(0,\infty)$.

Let $\sigma$ be the standard surface-area measure on $S^{d-1}$, with counting measure when $d=1$. Put

$$
G:=\int_0^\infty s^{d-1}e^{-w(s)}ds.
$$

The probability normalization gives $\sigma(S^{d-1})G=1$, so $0<G<\infty$. For $r\ge0$,

$$
q_\nu(r)=\nu(\{x:|x|\ge r\})=\frac1G\int_r^\infty s^{d-1}e^{-w(s)}ds.
$$

The density is positive, hence $q_\nu(r)>0$ for every finite $r$. Put

$$
a(r):=r^{d-1}e^{-w(r)},\qquad T(r):=\int_r^\infty a(s)ds,
$$

so $q_\nu=T/G$. Define $\Psi(r):=q_\nu(r)^{-2}$ on $[0,\infty)$. It is plainly nondecreasing. For $r>0$,

$$
\Psi'(r)=\frac{2a(r)}{Gq_\nu(r)^3},
$$

and, using $a'(r)=\bigl((d-1)/r-w'(r)\bigr)a(r)$ and $q_\nu'=-a/G$,

$$
\Psi''(r)
=\frac{2a(r)}{Gq_\nu(r)^4}
\left[
\left(\frac{d-1}{r}-w'(r)\right)q_\nu(r)+\frac{3a(r)}G
\right].
$$

Set

$$
B(r):=w'(r)-\frac{d-1}{r}.
$$

If $B(r)\le0$, the bracket is positive. If $B(r)>0$, then for every $s\ge r$,

$$
\frac{d}{ds}\log a(s)=\frac{d-1}{s}-w'(s)
\le \frac{d-1}{r}-w'(r)=-B(r),
$$

because $w'$ is nondecreasing and $(d-1)/s\le(d-1)/r$. Thus $a(s)\le a(r)e^{-B(r)(s-r)}$, and integrating over $s\ge r$ gives

$$
T(r)\le\frac{a(r)}{B(r)}.
$$

Therefore

$$
B(r)q_\nu(r)=\frac{B(r)T(r)}G\le\frac{a(r)}G,
$$

so the bracket is at least $-a(r)/G+3a(r)/G=2a(r)/G>0$. Hence $\Psi''(r)>0$ for every $r>0$.

We check convexity at the endpoint $0$. The right derivative is

$$
\Psi'_+(0)=
\begin{cases}
2e^{-w(0)}/G,&d=1,\\
0,&d\ge2,
\end{cases}
$$

which is finite and nonnegative. Since $\Psi''>0$ on $(0,\infty)$, the right derivative is nondecreasing on $[0,\infty)$. Consequently $\Psi$ is convex on $[0,\infty)$: indeed, for $0\le x<y<z$, integrating the nondecreasing right derivative gives

$$
\frac{\Psi(y)-\Psi(x)}{y-x}\le \Psi'_+(y)\le \frac{\Psi(z)-\Psi(y)}{z-y},
$$

and the same secant-slope criterion with $x=0$ follows by the finite right derivative at $0$.

Finally, $\Psi$ is nondecreasing and convex on $[0,\infty)$. For $x,y\in\mathbb R^d$ and $t\in[0,1]$, the norm gives

$$
|(1-t)x+ty|\le(1-t)|x|+t|y|,
$$

so

$$
\Psi(|(1-t)x+ty|)
\le\Psi((1-t)|x|+t|y|)
\le(1-t)\Psi(|x|)+t\Psi(|y|).
$$

Thus $x\mapsto q_\nu(|x|)^{-2}=\Psi(|x|)$ is convex. It is symmetric because it depends only on $|x|$.
<!-- hyra:end-body -->
