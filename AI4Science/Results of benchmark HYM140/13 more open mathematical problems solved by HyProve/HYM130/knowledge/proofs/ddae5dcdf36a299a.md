# Verified proof

[Back to knowledge](../../KNOWLEDGE.md#fact-ddae5dcdf36a299a)

<!-- hyra:body -->
We write $x_+:=\max\{x,0\}$. No mean or covariance normalization is used.

1. Elementary convexity facts.

First, a finite convex function on an open subset of $\mathbb R^d$ is continuous. It suffices to prove this locally. Let $a:\mathbb R^d\to\mathbb R$ be finite convex, fix $x_0$ and $\rho>0$, and put

$$
M:=\max_{\sigma\in\\{\pm1\\}^d}a(x_0+\rho\sigma).
$$

Every $x\in x_0+[-\rho,\rho]^d$ is a convex combination of these vertices, so $a(x)\le M$, and in particular $M\ge a(x_0)$. For $x=x_0+hv$, where $\|v\|=1$ and $0<h\le\rho$, convexity gives

$$
a(x_0+hv)\le\left(1-\frac h\rho\right)a(x_0)+\frac h\rho a(x_0+\rho v)
\le a(x_0)+\frac h\rho(M-a(x_0)).
$$

Moreover

$$
x_0=\frac{\rho}{\rho+h}(x_0+hv)+\frac h{\rho+h}(x_0-\rho v),
$$

and hence

$$
a(x_0)\le\frac{\rho}{\rho+h}a(x_0+hv)+\frac h{\rho+h}a(x_0-\rho v).
$$

Solving this inequality for $a(x_0+hv)$ gives

$$
a(x_0+hv)\ge a(x_0)-\frac h\rho(M-a(x_0)).
$$

Applying the same two estimates after replacing $v$ by $-v$ proves continuity at $x_0$. The local argument also proves continuity of a finite convex function defined on any open convex subset. In particular, if $f>0$ is log-concave on an **open** interval $I$, then $-\log f$ is finite convex on $I$, so $f$ is continuous on $I$. We will not use this endpoint conclusion on a non-open interval.

Second, if $a:\mathbb R^d\to\mathbb R$ is finite convex and $\int_{\mathbb R^d}e^{-a}<\infty$, then $a(z)\to\infty$ as $\|z\|\to\infty$. Suppose not. There are $M_0\in\mathbb R$ and $z_k$ with $\|z_k\|\to\infty$ and $a(z_k)\le M_0$. After taking a subsequence, $z_k/\|z_k\|\to\theta$. For fixed $R>0$ and all sufficiently large $k$,

$$
R\frac{z_k}{\\|z_k\\|}=\left(1-\frac R{\\|z_k\\|}\right)0+\frac R{\\|z_k\\|}z_k,
$$

so

$$
a\left(R\frac{z_k}{\\|z_k\\|}\right)
\le\left(1-\frac R{\\|z_k\\|}\right)a(0)+\frac R{\\|z_k\\|}M_0
\le\max\\{a(0),M_0\\}=:C.
$$

Continuity gives $a(R\theta)\le C$ for every $R>0$. Fix $\varepsilon>0$ and let

$$
C_1:=\sup_{\\|z\\|\le\varepsilon}a(z)<\\infty,\qquad R_j:=4j\varepsilon\quad(j\ge1).
$$

If $w\in B(R_j\theta/2,\varepsilon/2)$, write $w=(z+R_j\theta)/2$ with $\|z\|\le\varepsilon$. Convexity gives

$$
a(w)\le\frac{a(z)+a(R_j\theta)}2\le\frac{C_1+C}2.
$$

The balls $B(R_j\theta/2,\varepsilon/2)$ are pairwise disjoint and have one fixed positive volume, while $e^{-a}\ge e^{-(C_1+C)/2}$ on each of them. This contradicts $\int e^{-a}<\infty$, proving coercivity.

Third, let $H$ be an affine subspace of positive dimension. Then $\int_H e^{-a}<\infty$ with respect to Lebesgue measure on $H$. Choose $z_0\in H$. Coercivity gives $S>0$ such that $a(z)\ge a(z_0)+1$ whenever $\|z\|\ge S$. Choose $R>S+\|z_0\|$. If $z\in H$ and $\|z-z_0\|=R$, then $\|z\|\ge R-\|z_0\|>S$, so $a(z)\ge a(z_0)+1$. For $z\in H$ with $r:=\|z-z_0\|\ge R$, convexity along the segment from $z_0$ to $z$ gives

$$
a(z_0)+1\le a\left(z_0+\frac Rr(z-z_0)\right)
\le\left(1-\frac Rr\right)a(z_0)+\frac Rr a(z),
$$

hence

$$
a(z)\ge a(z_0)+\frac rR.
$$

The restriction is bounded below on $H\cap B(z_0,R)$ by continuity, while outside this ball $e^{-a(z)}\le e^{-a(z_0)}e^{-r/R}$, which is integrable on $H$. Thus every such slice has finite exponential integral.

2. A self-contained Prékopa--Leindler integration lemma.

Fix $0<\lambda<1$. We prove by induction on $d\ge1$ the following assertion. Let $a_0,a_1,c_0:\mathbb R^d\to\mathbb R$ be finite convex functions satisfying

$$
c_0(\lambda x+(1-\lambda)y)\le\lambda a_0(x)+(1-\lambda)a_1(y)
\qquad(x,y\in\mathbb R^d)
\tag{1}
$$

for this fixed $\lambda$, and suppose $e^{-a_0},e^{-a_1},e^{-c_0}\in L^1(\mathbb R^d)$. Then

$$
\int_{\mathbb R^d}e^{-c_0}
\ge
\left(\int_{\mathbb R^d}e^{-a_0}\right)^\lambda
\left(\int_{\mathbb R^d}e^{-a_1}\right)^{1-\lambda}.
\tag{2}
$$

The induction hypothesis in dimension $d-1$ is understood to hold for every weight in $(0,1)$.

For $d=1$, set $f=e^{-a_0}$, $g=e^{-a_1}$, $h=e^{-c_0}$, and let $A_0=\int f$, $A_1=\int g$. These are positive continuous integrable functions on the open line. Define increasing $C^1$ maps $\alpha,\beta:(0,1)\to\mathbb R$ by

$$
\int_{-\infty}^{\alpha(u)}f(s)\,ds=uA_0,\qquad
\int_{-\infty}^{\beta(u)}g(s)\,ds=uA_1.
$$

Positivity and integrability imply $\alpha(u),\beta(u)\to-\infty$ as $u\downarrow0$ and $\to+\infty$ as $u\uparrow1$. Thus

$$
\gamma:=\lambda\alpha+(1-\lambda)\beta
$$

is an increasing $C^1$ parametrization of $\mathbb R$, and

$$
\gamma'(u)=\lambda\frac{A_0}{f(\alpha(u))}+(1-\lambda)\frac{A_1}{g(\beta(u))}.
$$

Condition (1) gives

$$
h(\lambda s+(1-\lambda)t)\ge f(s)^\lambda g(t)^{1-\lambda}.
$$

Changing variables on $[\varepsilon,1-\varepsilon]$ and then letting $\varepsilon\downarrow0$ yields

$$
\int_\mathbb R h(z)\,dz
=
\int_0^1 h(\gamma(u))\gamma'(u)\,du.
$$

At a fixed $u$, put $a=f(\alpha(u))$, $b=g(\beta(u))$, and

$$
z=\frac{A_0b}{A_1a}>0.
$$

The integrand on the right is at least

$$
A_0^\lambda A_1^{1-\lambda}\Phi(z),\qquad
\Phi(z):=\lambda z^{1-\lambda}+(1-\lambda)z^{-\lambda}.
$$

Indeed, the two summands are respectively

$$
\lambda A_0a^{\lambda-1}b^{1-\lambda}
=
A_0^\lambda A_1^{1-\lambda}z^{1-\lambda}
$$

and

$$
(1-\lambda)A_1a^\lambda b^{-\lambda}
=
A_0^\lambda A_1^{1-\lambda}z^{-\lambda}.
$$

Since

$$
\Phi'(z)=\lambda(1-\lambda)z^{-\lambda-1}(z-1),
$$

$\Phi$ has minimum $\Phi(1)=1$ on $(0,\infty)$. Integration over $u\in(0,1)$ proves (2) when $d=1$.

Assume the assertion is known in dimension $d-1\ge1$ for every weight in $(0,1)$, and prove it in dimension $d\ge2$ for the fixed $\lambda$. Write $x=(y,t)\in\mathbb R^{d-1}\times\mathbb R$ and define

$$
F_i(t):=\int_{\mathbb R^{d-1}}e^{-a_i(y,t)}\,dy\quad(i=0,1),\qquad
H(t):=\int_{\mathbb R^{d-1}}e^{-c_0(y,t)}\,dy.
$$

Each slice is positive and finite by the slice result above, and Fubini gives

$$
\int_\mathbb R F_i=\int_{\mathbb R^d}e^{-a_i}<\\infty,\qquad
\int_\mathbb R H=\int_{\mathbb R^d}e^{-c_0}<\\infty.
$$

We next show that $F_0,F_1,H$ are continuous. Fix $\theta\in(0,1)$ and $t_0,t_1$. Apply the induction hypothesis in dimension $d-1$, with weight $\theta$, to the three identical finite convex functions

$$
y\mapsto a_0(y,t_0),\quad
y\mapsto a_0(y,t_1),\quad
y\mapsto a_0(y,\theta t_0+(1-\theta)t_1).
$$

Convexity gives hypothesis (1) for this triple, so

$$
F_0(\theta t_0+(1-\theta)t_1)\ge F_0(t_0)^\theta F_0(t_1)^{1-\theta}.
$$

Thus $-\log F_0$ is a finite convex function on the open line, hence is continuous, and $F_0$ is positive continuous. The same reasoning applies to $F_1$ and $H$.

Now fix $s,t\in\mathbb R$, put $r=\lambda s+(1-\lambda)t$, and apply the induction hypothesis in dimension $d-1$ to

$$
y\mapsto a_0(y,s),\qquad
y\mapsto a_1(y,t),\qquad
y\mapsto c_0(y,r).
$$

For $y_0,y_1\in\mathbb R^{d-1}$, condition (1) in dimension $d$ applied to $(y_0,s)$ and $(y_1,t)$ verifies the required hypothesis. Therefore

$$
H(r)\ge F_0(s)^\lambda F_1(t)^{1-\lambda}.
\tag{3}
$$

Thus the positive continuous integrable one-dimensional functions $F_0,F_1,H$ satisfy the hypothesis of the already proved $d=1$ case, because $-\log F_0,-\log F_1,-\log H$ are finite convex on $\mathbb R$. Applying the $d=1$ case and then Fubini gives (2). This proves the integration lemma.

3. Positivity and log-concavity of the linear marginal.

First take $u=e_n$ after an orthogonal change of coordinates. When $n=1$, the marginal density is $g(t)=e^{-V(t)}$, which is positive, continuous, even and log-concave. Let $n\ge2$ and write $x=(y,t)$. By the slice result,

$$
g(t):=\int_{\mathbb R^{n-1}}e^{-V(y,t)}\,dy
$$

is finite for every $t$. It is strictly positive because the integrand is strictly positive and $\mathbb R^{n-1}$ has positive measure. Tonelli shows that $g$ is the density of the push-forward of $\mu$ by $(y,t)\mapsto t$.

For $s,t\in\mathbb R$ and $0<\lambda<1$, put $r=\lambda s+(1-\lambda)t$. Apply the integration lemma in dimension $n-1$ to

$$
a_0(y)=V(y,s),\quad a_1(y)=V(y,t),\quad c_0(y)=V(y,r).
$$

Convexity of $V$ gives its hypothesis (1), and the slice result gives integrability of all three exponentials. Hence

$$
g(r)\ge g(s)^\lambda g(t)^{1-\lambda}.
$$

Thus $g$ is log-concave. It is already positive and finite, so $h=-\log g$ is finite convex on the open real line and $g$ is continuous.

For every unit vector $u$, the same positivity, finiteness and log-concavity follow by an orthogonal change of coordinates. The resulting canonical fiber density is

$$
g_u(t)=\int_{u^\perp}e^{-V(y+tu)}\,dy,
\tag{4}
$$

where for $n=1$ the integral over the zero-dimensional space $\{0\}$ means evaluation at $0$. This formula follows from the orthogonal coordinate decomposition and Tonelli. We now prove that this density is even. Since $V(-x)=V(x)$,

$$
V(y-tu)=V(-(y-tu))=V(-y+tu).
$$

Substituting $y\mapsto -y$ in $u^\perp$ therefore gives

$$
g_u(-t)=\int_{u^\perp}e^{-V(y-tu)}\,dy
=\int_{u^\perp}e^{-V(-y+tu)}\,dy
=\int_{u^\perp}e^{-V(y+tu)}\,dy=g_u(t).
$$

Finally, if $u\ne0$, $r=\|u\|$ and $e=u/r$, the push-forward densities satisfy

$$
g_u(s)=r^{-1}g_e(s/r).
\tag{5}
$$

This formula transfers positivity, continuity, evenness and log-concavity to every nonzero $u$, and also gives $-\log g_u$ finite convex.

4. Symmetric survival and its log-concavity.

Fix $u\ne0$ and let $L(x)=\langle u,x\rangle$. Since $g_u$ is even,

$$
Q_u(s)=\mu\\{|L|\ge s\\}=2\int_s^\infty g_u(t)\,dt\qquad(s\ge0).
$$

Here $Q_u(0)=1$. For finite $s$, positivity of $g_u$ on $(s,\infty)$ gives $Q_u(s)>0$. Integrability of $g_u$ gives $Q_u(s)\to0$ as $s\to\infty$. If $0\le s<t$, then

$$
Q_u(s)-Q_u(t)=2\int_s^t g_u(z)\,dz>0,
$$

because $g_u$ is positive on $(s,t)$. The same integral formula gives continuity of $Q_u$ on $[0,\infty)$.

We now prove log-concavity of $Q_u$. Put $P_+(z):=\mu\{L\ge z\}$. The law of $L$ has a Lebesgue density, so $\mu\{L=z\}=0$ for every $z$. Symmetry gives $P_+(0)=1/2$, and for every $s\ge0$,

$$
Q_u(s)=2P_+(s).
\tag{6}
$$

Let $s_0,s_1\ge0$, $0<\lambda<1$, and $s_\lambda=\lambda s_0+(1-\lambda)s_1$. For each integer $k\ge1$ define finite convex functions

$$
b_i^{(k)}(x):=V(x)+k(s_i-L(x))_+^2\quad(i=0,1),
\qquad
b_\lambda^{(k)}(x):=V(x)+k(s_\lambda-L(x))_+^2 .
$$

The function $z\mapsto(z_+)^2$ is convex on $\mathbb R$, so these are finite convex functions. Their exponentials are dominated by $e^{-V}$ and are therefore integrable. If $z=\lambda x+(1-\lambda)y$, then

$$
V(z)\le\lambda V(x)+(1-\lambda)V(y)
$$

and

$$
\begin{aligned}
(s_\lambda-L(z))_+^2
&=\left(\lambda(s_0-L(x))+(1-\lambda)(s_1-L(y))\right)_+^2\\
&\le\left(\lambda(s_0-L(x))_++(1-\lambda)(s_1-L(y))_+\right)^2\\
&\le\lambda(s_0-L(x))_+^2+(1-\lambda)(s_1-L(y))_+^2.
\end{aligned}
$$

Thus the integration lemma gives

$$
\int e^{-b_\lambda^{(k)}}
\ge
\left(\int e^{-b_0^{(k)}}\right)^\lambda
\left(\int e^{-b_1^{(k)}}\right)^{1-\lambda}.
$$

For fixed $s$, dominated convergence gives

$$
\int e^{-V(x)}e^{-k(s-L(x))_+^2}\,dx
\longrightarrow
\int e^{-V(x)}\mathbf1_{\\{L(x)\ge s\\}}\,dx=P_+(s)
$$

as $k\to\infty$. Passing to the limit in the preceding inequality yields

$$
P_+(s_\lambda)\ge P_+(s_0)^\lambda P_+(s_1)^{1-\lambda}.
$$

Using (6) and $2=2^\lambda2^{1-\lambda}$, we obtain

$$
Q_u(s_\lambda)\ge Q_u(s_0)^\lambda Q_u(s_1)^{1-\lambda}.
$$

The cases $\lambda=0,1$ are equalities, so $Q_u$ is log-concave on $[0,\infty)$.

Finally, if $s>0$ and $Q_u(s)<1/2$, then

$$
Q_u(0)=1>2Q_u(s)>Q_u(s).
$$

Continuity and strict monotonicity give a unique $a\in(0,s)$ with $Q_u(a)=2Q_u(s)$, completing the proof.
<!-- hyra:end-body -->
