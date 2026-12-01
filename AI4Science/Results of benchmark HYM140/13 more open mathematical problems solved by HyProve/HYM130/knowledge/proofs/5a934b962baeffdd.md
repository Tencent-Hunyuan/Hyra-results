# Verified proof

[Back to knowledge](../../KNOWLEDGE.md#fact-5a934b962baeffdd)

<!-- hyra:body -->
Proof. We first prove a scalar lemma.

\textbf{Scalar lemma.} Let $T\ge0$ be a random variable with no atom at $0$, and let $Q(s):=\mathbb P(T\ge s)$. Assume that $Q$ is continuous, strictly decreasing and log-concave on $[0,\infty)$, with $Q(0)=1$ and $Q(s)\to0$ as $s\to\infty$. Let $\alpha\in C^2([0,\infty))$ be convex, with $\alpha(0)=\alpha'(0)=0$, and assume $\mathbb E[T\alpha'(T)]<\infty$. Then there is a finite convex nondecreasing $\Gamma:[0,\infty)\to[0,\infty)$ such that

$$
t\alpha'(t)\le\Gamma(t)\quad(t\ge0),
\qquad
\mathbb E\Gamma(T)\le4\mathbb E[T\alpha'(T)].
$$

For $s\ge0$ define a convex nondecreasing $\Lambda_s:[0,\infty)\to[0,\infty)$ as follows. If $s=0$, or if $s>0$ and $Q(s)\ge1/2$, set $\Lambda_s(t):=t$. If $Q(s)<1/2$, let $a=a(s)\in(0,s)$ be the unique point with $Q(a)=2Q(s)$, and set

$$
\Lambda_s(t):=\frac{s}{s-a}(t-a)_+ .
$$

In every case $\Lambda_s(t)\ge t\mathbf1_{\{t\ge s\}}$ for all $t\ge0$. We claim

$$
\mathbb E\Lambda_s(T)\le4\mathbb E[T\mathbf1_{\{T\ge s\}}]
\qquad(s\ge0). \tag{1}
$$

For $s=0$ this is equality up to the harmless factor $4$. Let $s>0$ and write $q=Q(s)$. If $q\ge1/2$, then

$$
\mathbb E[T;T<s]\le s(1-q)\le sq\le\mathbb E[T;T\ge s],
$$

so $\mathbb E\Lambda_s(T)=\mathbb ET\le2\mathbb E[T;T\ge s]$. Now suppose $q<1/2$. Put $\eta:=s-a>0$. Since $\log Q$ is concave and decreasing, its increments on intervals of length $\eta$ are nonincreasing. The increment from $a$ to $s=a+\eta$ is $\log Q(s)-\log Q(a)=-\log2$; hence

$$
Q(s+k\eta)\le q2^{-k}\qquad(k=0,1,2,\dots).
$$

Layer cake therefore gives

$$
\mathbb E[(T-s)_+]
=\int_0^\infty Q(s+r)\,dr
\le\sum_{k=0}^\infty \eta Q(s+k\eta)
\le2\eta q. \tag{2}
$$

The continuity of $Q$ gives $\mathbb P(a<T<s)=Q(a)-Q(s)=q$. On $a<T<s$, $\Lambda_s(T)\le s$, while on $T\ge s$,

$$
\Lambda_s(T)=s+\frac{s}{\eta}(T-s).
$$

Using (2),

$$
\mathbb E\Lambda_s(T)
\le sq+sq+\frac{s}{\eta}\mathbb E[(T-s)_+]
\le4sq
\le4\mathbb E[T\mathbf1_{\{T\ge s\}}],
$$

which proves (1).

Define

$$
\Gamma(t):=\int_0^\infty \Lambda_s(t)\alpha''(s)\,ds .
$$

This integral is finite for every $t$. Indeed, fix $R>0$. If $Q(s)<Q(R)/2$, then $Q(a(s))=2Q(s)<Q(R)$, so strict decrease gives $a(s)>R$, and hence $\Lambda_s(t)=0$ for all $0\le t\le R$. If $Q(s)\ge Q(R)/2$, then $s\le R'$, where $R'$ is determined by $Q(R')=Q(R)/2$. On $[0,R']$, the coefficient

$$
c(s):=\begin{cases}
1,&Q(s)\ge1/2,\\[1mm]
s/(s-a(s)),&Q(s)<1/2,
\end{cases}
$$

with $a(s)=0$ at the level $Q(s)=1/2$, is continuous; hence it is bounded by some $C_R<\infty$. Since $\Lambda_s(t)\le c(s)t$, Tonelli gives $\Gamma(R)\le C_RR\int_0^{R'}\alpha''(s)\,ds<\infty$. Also $\Gamma(0)=0$. Every $\Lambda_s$ is convex and nondecreasing, so $\Gamma$ has the same properties. Pointwise,

$$
t\alpha'(t)=\int_0^\infty t\mathbf1_{\{s\le t\}}\alpha''(s)\,ds
\le\int_0^\infty \Lambda_s(t)\alpha''(s)\,ds=\Gamma(t).
$$

Finally, by Tonelli and (1),

$$
\mathbb E\Gamma(T)
\le4\int_0^\infty \mathbb E[T\mathbf1_{\{T\ge s\}}]\alpha''(s)\,ds
=4\mathbb E\!\left[T\int_0^T\alpha''(s)\,ds\right]
=4\mathbb E[T\alpha'(T)].
$$

This proves the scalar lemma.

We shall also use active F021 (`bb9103afd5fdaf63`), which gives

$$
R\ge0,\qquad \mathbb ER(X)=n \tag{3}
$$

for $X\sim\mu$.

\textbf{Case (A).} For $1\le j\le m$, put $\ell_j(x):=\langle u_j,x\rangle$, $T_j:=|\ell_j(X)|$, and

$$
R_j(x):=\ell_j(x)\psi_j'(\ell_j(x)).
$$

Evenness of $\psi_j$ gives $\psi_j'(0)=0$ and

$$
R_j(x)=T_j\psi_j'(T_j)\ge0.
$$

The chain rule gives $R=\sum_jR_j$. Since the $R_j$ are nonnegative and $R$ has finite expectation by (3), each $\mathbb ER_j$ is finite.

For fixed $j$, active F053 (`ddae5dcdf36a299a`) applies to the normalized density $e^{-V}$ and the linear functional $\ell_j$. Thus $Q_j(s):=\mathbb P(T_j\ge s)$ is continuous, strictly decreasing and log-concave on $[0,\infty)$, with $Q_j(0)=1$ and $Q_j(s)\to0$. Apply the scalar lemma to $T_j$ and to $\alpha_j:=\psi_j|_{[0,\infty)}$. It yields $\Gamma_j$ with

$$
t\psi_j'(t)\le\Gamma_j(t),\qquad
\mathbb E\Gamma_j(T_j)\le4\mathbb E[T_j\psi_j'(T_j)]=4\mathbb ER_j.
$$

Define

$$
\Phi_j(x):=\Gamma_j(|\ell_j(x)|),\qquad
\Phi(x):=\sum_{j=1}^m\Phi_j(x).
$$

Because $\ell_j$ is linear, $\Gamma_j$ is convex nondecreasing on $[0,\infty)$, and

$$
|\ell_j(\lambda x+(1-\lambda)z)|
\le\lambda|\ell_j(x)|+(1-\lambda)|\ell_j(z)|,
$$

each $\Phi_j$ is finite, nonnegative, even and convex; hence so is $\Phi$. Pointwise,

$$
R_j(x)\le\Phi_j(x),\qquad R(x)\le\Phi(x),
$$

and, using (3),

$$
\mathbb E\Phi
=\sum_{j=1}^m\mathbb E\Phi_j
\le4\sum_{j=1}^m\mathbb ER_j
=4\mathbb ER
=4n.
$$

\textbf{Case (B).} Let $B:=\{x:P(x)\le1\}$. Since $P$ is continuous and positive on the unit sphere, $B$ is compact with nonempty interior. Positive homogeneity gives $\operatorname{vol}\{P\le t\}=t^n\operatorname{vol}B$ for $t\ge0$. Therefore $T:=P(X)$ has, on $(0,\infty)$, a density of the form

$$
g(t)=C\,t^{n-1}e^{-\varphi(t)}
$$

for a constant $C>0$. It has no atom at $0$, and $Q(s):=\mathbb P(T\ge s)$ is continuous, strictly decreasing, $Q(0)=1$, $Q(s)\to0$.

We check that $Q$ is log-concave. Write $g(t)=e^{-u(t)}$ on $(0,\infty)$, where

$$
u(t)=\varphi(t)-(n-1)\log t-\log C .
$$

Both $\varphi$ and $-\log t$ are convex, so $u$ is convex. Put $\lambda(t):=g(t)/Q(t)$. Differentiating and using $Q'=-g$, $g'=-u'g$, gives

$$
\lambda'(t)=\lambda(t)\bigl(\lambda(t)-u'(t)\bigr).
$$

If $u'(t)\le0$, the right side is nonnegative. If $u'(t)>0$, convexity of $u$ gives, for $r\ge t$,

$$
u(r)\ge u(t)+u'(t)(r-t),
$$

hence

$$
Q(t)=\int_t^\infty e^{-u(r)}\,dr
\le\frac{e^{-u(t)}}{u'(t)}=\frac{g(t)}{u'(t)},
$$

so again $\lambda(t)\ge u'(t)$. Thus $\lambda$ is nondecreasing on $(0,\infty)$. Since $(\log Q)'=-\lambda$, $\log Q$ is concave on $(0,\infty)$, and continuity extends log-concavity to $s=0$.

Apply the scalar lemma to this $T$ and to $\alpha:=\varphi$; the hypotheses include $\varphi'(0)=0$. We obtain $\Gamma$ with

$$
t\varphi'(t)\le\Gamma(t),\qquad
\mathbb E\Gamma(T)\le4\mathbb E[T\varphi'(T)].
$$

Positive homogeneity of $P$ gives, for $x\ne0$,

$$
\langle\nabla\varphi(P(x)),x\rangle=P(x)\varphi'(P(x)),
$$

and at $x=0$ both sides are $0$. Hence $R(x)=T\varphi'(T)\le\Gamma(T)$ after defining $T=P(x)$. Set

$$
\Phi(x):=\Gamma(P(x)).
$$

Convexity and positive homogeneity of $P$, together with convexity and monotonicity of $\Gamma$, give

$$
\Phi(\lambda x+(1-\lambda)z)
\le\Gamma\bigl(\lambda P(x)+(1-\lambda)P(z)\bigr)
\le\lambda\Phi(x)+(1-\lambda)\Phi(z).
$$

Thus $\Phi$ is finite, nonnegative, even and convex, dominates $R$, and by (3)

$$
\mathbb E\Phi=\mathbb E\Gamma(T)\le4\mathbb ER=4n.
$$

This proves the asserted conclusion in both cases.
<!-- hyra:end-body -->
