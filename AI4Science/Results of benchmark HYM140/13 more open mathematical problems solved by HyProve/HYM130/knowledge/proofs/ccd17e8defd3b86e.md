# Verified proof

[Back to knowledge](../../KNOWLEDGE.md#fact-ccd17e8defd3b86e)

<!-- hyra:body -->
Proof. Let $X$ have density $f=e^{-v}$, let $m=\mathbb E X$, and let $\sigma^2=\operatorname{Var}(X)>0$. Write $M=\sup_{\mathbb R}f$. Since $f>0$ is log-concave and integrable, $v$ tends to $+\infty$ at both ends, so $M<\infty$ and $v$ attains its minimum. Choose $x_0$ in the interior of the interval where $v$ is minimal; if the minimum is a single point, smoothness gives $v'(x_0)=0$, and otherwise choose an interior point of the flat interval. Thus $f(x_0)=M$, $v'(x_0)=0$, $v'\ge0$ on $[x_0,\infty)$, and $v'\le0$ on $(-\infty,x_0]$. All moments of $X$ are finite because an integrable convex potential has at least linear growth at both infinities.

First prove the density bound $M\le \sqrt2/\sigma$. Put

$$
H_R(t)=\int_{x_0+t}^{\infty}f(s)\,ds,\qquad
H_L(t)=\int_{-\infty}^{x_0-t}f(s)\,ds\qquad(t\ge0).
$$

Let $p=H_R(0)$; then $H_L(0)=1-p$, and $0<p<1$. We show that $H_R$ and $H_L$ are log-concave. For $x=x_0+t$,

$$
H_R'(t)=-f(x),\qquad H_R''(t)=-f'(x)=v'(x)f(x)\ge0.
$$

If $v'(x)>0$, convexity gives, for $y\ge x$,

$$
f(y)\le f(x)e^{-v'(x)(y-x)},
$$

hence $H_R(t)\le f(x)/v'(x)$; if $v'(x)=0$, then $H_R''(t)=0$. In either case

$$
H_R(t)H_R''(t)\le f(x)^2=(H_R'(t))^2,
$$

so $\log H_R$ is concave. The same argument on the left, using $x=x_0-t$, $v'(x)\le0$, and

$$
f(y)\le f(x)e^{-(-v'(x))(x-y)}\quad(y\le x),
$$

shows that $\log H_L$ is concave. Since $H_R'(0)=-M$, $H_L'(0)=-M$, concavity of the logarithms gives

$$
H_R(t)\le p\exp\!\left(-\frac{M}{p}t\right),
\qquad
H_L(t)\le (1-p)\exp\!\left(-\frac{M}{1-p}t\right).
$$

Therefore

$$
\mathbb E[(X-x_0)^2]
=2\int_0^\infty tH_R(t)\,dt+2\int_0^\infty tH_L(t)\,dt
\le \frac{2p^3}{M^2}+\frac{2(1-p)^3}{M^2}
\le \frac{2}{M^2}.
$$

As $\sigma^2=\mathbb E[(X-m)^2]\le\mathbb E[(X-x_0)^2]$, the claimed $M\le\sqrt2/\sigma$ follows.

Now let $0<\delta\le1/2$ and let $a<b$ be the unique points with

$$
\mathbb P(X<a)=\frac\delta2,\qquad \mathbb P(X>b)=\frac\delta2.
$$

Existence and uniqueness hold because $f>0$ everywhere. We bound the derivative at $a$; the proof at $b$ is symmetric in the sign of $v'$. If $v'(a)<0$, convexity gives, for $y\le a$,

$$
v(y)\ge v(a)+v'(a)(y-a)=v(a)+|v'(a)|(a-y),
$$

so

$$
\frac\delta2=\mathbb P(X\le a)\le f(a)\int_{-\infty}^a e^{-|v'(a)|(a-y)}\,dy=\frac{f(a)}{|v'(a)|}.
$$

Hence $|v'(a)|\le 2M/\delta$. If instead $v'(a)>0$, then for $y\ge a$,

$$
v(y)\ge v(a)+v'(a)(y-a),
$$

so

$$
1-\frac\delta2=\mathbb P(X\ge a)\le \frac{f(a)}{v'(a)}.
$$

Because $\delta\le1/2$, $\mathbb P(X\ge a)\ge1/2$, and therefore $v'(a)\le2M\le2M/\delta$. If $v'(a)=0$, the bound is trivial. Thus in all cases $|v'(a)|\le2M/\delta$.

At $b$, if $v'(b)>0$, the same right-tail argument uses $\mathbb P(X\ge b)=\delta/2$ and gives $v'(b)\le2M/\delta$. If $v'(b)<0$, the left-tail argument uses $\mathbb P(X\le b)=1-\delta/2\ge1/2$ and gives $|v'(b)|\le2M\le2M/\delta$. Hence

$$
\max\{|v'(a)|,|v'(b)|\}\le \frac{2M}{\delta}\le \frac{2\sqrt2}{\sigma\delta}.
$$

This proves the asserted bound for the equal-tail interval $I=[a,b]$ of mass $1-\delta$.
<!-- hyra:end-body -->
