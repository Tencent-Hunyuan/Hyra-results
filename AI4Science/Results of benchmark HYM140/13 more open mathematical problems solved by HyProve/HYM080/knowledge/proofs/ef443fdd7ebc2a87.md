# Verified proof

[Back to knowledge](../../KNOWLEDGE.md#fact-ef443fdd7ebc2a87)

<!-- hyra:body -->
Write $n=N-1$ and $\Lambda=\sup_{0\le r\le1}|f'(r)|<\infty$. The chosen graph representative is measurable and finite locally bounded, so $u_0(x',z)=1_{\{z\le\gamma(x')\}}$ belongs to $L^\infty(\mathbb R^N;[0,1])$. Facts $45b090d863b0605d$ and $e9a564eba8cc3c13$ therefore apply and give the same bounded mild solution $u$, strict vertical decrease $\partial_Nu<0$, the vertical limits $1$ and $0$, and the unique level height $X_\lambda$.

First obtain a uniform quasi-Lipschitz upper bound. Since $\gamma$ is $C^1$ outside a compact set and $\nabla\gamma(x)\to0$, choose $R>0$ such that $\gamma$ is $C^1$ on an open set containing $\{|x|\ge R\}$ and $|\nabla\gamma(x)|\le1$ on $\{|x|\ge R\}$. Let $\mathcal K=\{|x|\le R\}$. Finite local boundedness and compactness of $\mathcal K$ imply that $\gamma$ is bounded above and below on $\mathcal K$; set

$$
D=\sup_{\mathcal K}\gamma-\inf_{\mathcal K}\gamma<\infty .
$$

For arbitrary $p,q\in\mathbb R^n$, consider the segment $r(\theta)=p+\theta(q-p)$, $0\le\theta\le1$. If this segment avoids $\mathcal K$, the fundamental theorem of calculus and $|\nabla\gamma|\le1$ on its trace give $\gamma(q)-\gamma(p)\le|q-p|$. If it meets $\mathcal K$, let

$$
\theta_-=\min\{\theta:r(\theta)\in\mathcal K\},\qquad
\theta_+=\max\{\theta:r(\theta)\in\mathcal K\},
$$

and write $x_\pm=r(\theta_\pm)$. The segments from $p$ to $x_-$ and from $x_+$ to $q$ lie in $\{|x|\ge R\}$, except that either segment may have length zero. Hence

$$
\gamma(x_-)-\gamma(p)\le\theta_-|q-p|,
\qquad
\gamma(q)-\gamma(x_+)\le(1-\theta_+)|q-p|.
$$

Also $x_\pm\in\mathcal K$, so $\gamma(x_+)-\gamma(x_-)\le D$. Adding gives

$$
\gamma(q)-\gamma(p)\le D+\bigl(\theta_-+1-\theta_+\bigr)|q-p|
\le D+|q-p|.
$$

Thus, in all cases,

$$
\gamma(q)\le\gamma(p)+D+|q-p|\qquad(p,q\in\mathbb R^n). \tag{1}
$$

Now fix $t>0$, $p\in\mathbb R^n$, $s\ge0$, and put $z=\gamma(p)+D+s$. Apply fact $697076e168707c7a$ with initial data $a_0\equiv0$, $b_0=u_0$. Since $f(0)=0$, the $a$-solution is identically zero, and the $b$-solution is $u$ by uniqueness, so

$$
u(t,p,z)\le e^{\Lambda t}S(t)u_0(p,z). \tag{2}
$$

Let $Y$ and $Z$ be independent random variables with densities $G_t^n(y)=(4\pi t)^{-n/2}e^{-|y|^2/(4t)}$ and $G_t^1(r)=(4\pi t)^{-1/2}e^{-r^2/(4t)}$. Then

$$
S(t)u_0(p,z)
=\mathbb P\bigl(Z\ge z-\gamma(p+Y)\bigr).
$$

By (1), $\gamma(p+Y)\le\gamma(p)+D+|Y|$, and therefore

$$
S(t)u_0(p,z)
\le \mathbb P\bigl(Z\ge s-|Y|\bigr)
=\mathbb P\bigl(Z+|Y|\ge s\bigr).
$$

Since $s\ge0$,

$$
\{Z+|Y|\ge s\}\subseteq\{Z\ge s/2\}\cup\{|Y|\ge s/2\}. \tag{3}
$$

We use elementary Gaussian tail bounds. If $W$ has density $G_t^1$, then $\mathbb E e^{\theta W}=e^{\theta^2t}$ for every real $\theta$. For $\rho>0$, Markov's inequality with $\theta=\rho/(2t)$ gives

$$
\mathbb P(W\ge\rho)\le e^{-\rho^2/(4t)};
$$

for $\rho=0$, $\mathbb P(W\ge0)=1/2\le1$. Hence the same bound holds for all $\rho\ge0$. If $Y=(Y_1,\dots,Y_n)$ has density $G_t^n$, then each $Y_i$ has density $G_t^1$, and for $\rho\ge0$

$$
\mathbb P(|Y|\ge\rho)
\le\sum_{i=1}^n\mathbb P(|Y_i|\ge\rho/\sqrt n)
\le2n\,e^{-\rho^2/(4nt)}.
$$

Using these bounds in (3) with $\rho=s/2$, and setting

$$
K=1+2n,\qquad \kappa=\frac1{16n},
$$

gives

$$
S(t)u_0(p,z)\le K e^{-\kappa s^2/t}. \tag{4}
$$

Combining (2) and (4),

$$
u(t,p,\gamma(p)+D+s)\le K\exp\!\left(\Lambda t-\frac{\kappa s^2}{t}\right). \tag{5}
$$

Fix $\lambda_0\in(0,1)$. Define

$$
A=\sqrt{\frac{\Lambda+1}{\kappa}},\qquad
\beta=1+\max\left\{0,\log\frac K{\lambda_0}\right\},\qquad
B=\sqrt{\frac\beta\kappa},\qquad
C=D,\qquad
T=1.
$$

These are finite nonnegative constants. Let $t\ge T$, $p\in\mathbb R^n$, and $0<\lambda\le\lambda_0$. Put

$$
L=1+\log\frac{\lambda_0}{\lambda}\ge1,\qquad
s=At+B\sqrt{tL}.
$$

Then $s\ge0$ and

$$
\frac{s^2}{t}\ge A^2t+B^2L.
$$

By the choices of $A$ and $B$, $\kappa A^2-\Lambda=1$ and $\kappa B^2=\beta$. Thus (5) yields

$$
u(t,p,\gamma(p)+D+s)
\le K\exp\bigl((\Lambda-\kappa A^2)t-\kappa B^2L\bigr)
=K e^{-t-\beta L}. \tag{6}
$$

Since $\lambda=\lambda_0e^{1-L}$, the right-hand side of (6) divided by $\lambda$ is

$$
\frac K{e\lambda_0}e^{-t-(\beta-1)L}.
$$

Using $t\ge1$, $L\ge1$, and the definition of $\beta$,

$$
\frac K{e\lambda_0}e^{-t-(\beta-1)L}
\le
\frac K{e^2\lambda_0}e^{-(\beta-1)}
\le e^{-2}<1.
$$

Hence

$$
u(t,p,\gamma(p)+D+s)<\lambda.
$$

Because $z\mapsto u(t,p,z)$ is strictly decreasing and equals $\lambda$ at $z=X_\lambda(t,p)$, this implies

$$
X_\lambda(t,p)<\gamma(p)+D+s
=\gamma(p)+At+B\sqrt{t\bigl(1+\log(\lambda_0/\lambda)\bigr)}+C.
$$

This proves the asserted non-strict inequality. The explicit choices show that $A,B,T$ depend only on $N,\lambda_0$, and $\Lambda$, while $C$ depends on the graph only through the constant $D$ above.

<!-- hyra:end-body -->
