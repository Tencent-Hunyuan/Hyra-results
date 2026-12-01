# Verified proof

[Back to knowledge](../../KNOWLEDGE.md#fact-b8bc5cedc206ba8f)

<!-- hyra:body -->
Proof. Fix $C\ge1$ and $\eta\in(0,1)$. Put

$$
B=\log(64/\eta),\qquad A=CB,\qquad \varepsilon=e^{-B/2},\qquad \lambda=1-\varepsilon.
$$

Then $0<\varepsilon\le 1/8$, $\lambda\ge7/8$, and $e^{-A}\le e^{-B}=\varepsilon^2<\lambda$.

Let $n$ be an integer, and put $q=Cn$. Since $A,\varepsilon,C$ are fixed once $C,\eta$ are fixed, we may choose $N=N(C,\eta)$ so large that for every $n\ge N$ and $q=Cn$ the following hold:

$$
q\varepsilon>1+8A,\qquad n>4A+2,\qquad q\ge \frac{32A^2}{\log2},\qquad
e^{-4A}(2^q-1)>1.
\tag{1}
$$

Fix $n\ge N$. Define $F(r)=e^{-Ar^2}r^q$ on $[0,\infty)$. From $q>8A$ in (1), $F'(r)=F(r)(q/r-2Ar)>0$ for $0<r\le2$. Also $F(1)=e^{-A}<\lambda$, while $F(2)=e^{-4A}2^q>\lambda$ by the last condition in (1). Hence there is a unique $r_0\in(1,2)$ such that

$$
e^{-Ar_0^2}r_0^q=\lambda. \tag{2}
$$

Because $r_0<2$,

$$
q\log r_0=A r_0^2+\log\lambda<Ar_0^2<4A.
$$

Since $q>8A$, we have $8A/q<1$, and therefore

$$
r_0^2<e^{8A/q}\le1+\frac{16A}{q}.
$$

Using $q\ge32A^2/\log2$, this gives

$$
A(r_0^2-1)\le \frac{16A^2}{q}\le \frac{\log2}{2},
\qquad\text{hence}\qquad
e^{-Ar_0^2}\ge \frac12 e^{-A}. \tag{3}
$$

Choose a $C^\infty$ function $\zeta:\mathbb R\to[0,1]$ such that $\zeta(t)=0$ for $t\le0$, $\zeta(t)>0$ for $t>0$, and $\zeta(t)=1$ for $t\ge1$; for example the standard flat smooth-step. For $r\ge0$ set

$$
\Theta(r)=\int_0^r (r-s)\zeta(s-r_0)\,ds.
$$

Then $\Theta\in C^\infty([0,\infty))$, $\Theta=0$ on $[0,r_0]$, $\Theta>0$ on $(r_0,\infty)$, and $\Theta''(r)=\zeta(r-r_0)\ge0$. For $S\ge0$, put

$$
\phi_S(r)=Ar^2+S\Theta(r),\qquad h_S(r)=e^{-\phi_S(r)}\quad(r\ge0).
$$

Each $\phi_S$ is convex and nondecreasing on $[0,\infty)$, equals $Ar^2$ near $0$, and $h_S\le e^{-Ar^2}$. Define

$$
\Phi(S)=q\int_0^\infty h_S(r)r^{q-1}\,dr.
$$

By dominated convergence and the positivity of $\Theta$ for $r>r_0$,

$$
\lim_{S\to\infty}\Phi(S)
=P:=q\int_0^{r_0}e^{-Ar^2}r^{q-1}\,dr.
$$

We claim $P<1$. Substitute $r=r_0u$ and use (2):

$$
P=q\lambda\int_0^1 \exp\bigl(Ar_0^2(1-u^2)\bigr)u^{q-1}\,du.
$$

For $0<u<1$, $1-u^2\le2(1-u)$ and $u^{q-1}\le e^{-(q-1)(1-u)}$. Let $D=q-1-2Ar_0^2$. Since $r_0<2$ and $q>1+8A$, $D>0$. Hence

$$
P\le \frac{q\lambda}{D}.
$$

Moreover $D-q\lambda=q-1-2Ar_0^2-q(1-\varepsilon)=q\varepsilon-1-2Ar_0^2>0$, because $q\varepsilon>1+8A>1+2Ar_0^2$. Thus $P<1$.

On the other hand,

$$
\Phi(0)\ge q\int_1^2 e^{-Ar^2}r^{q-1}\,dr
\ge e^{-4A}(2^q-1)>1
$$

by (1). Continuity of $\Phi$ therefore gives some $S>0$ with

$$
\Phi(S)=q\int_0^\infty h_S(r)r^{q-1}\,dr=1. \tag{4}
$$

Fix this $S$ and write $h=h_S$, $\phi=\phi_S$.

Define the finite positive number

$$
L^2
=n\,\frac{\int_0^\infty h(r)r^{n-1}\,dr}{\int_0^\infty h(r)r^{n+1}\,dr},
$$

and let $\mu_n$ have density proportional to $h(\|x\|/L)$:

$$
d\mu_n(x)=Z_n^{-1}h(\|x\|/L)\,dx,\qquad
Z_n=L^n|S^{n-1}|\int_0^\infty h(r)r^{n-1}\,dr.
$$

The potential is $V_n(x)=\phi(\|x\|/L)+\log Z_n$. Since $\phi=Ar^2$ near $0$, $V_n$ is $C^\infty$ at the origin; away from the origin it is a smooth function of $\|x\|$. Since $\phi$ is convex and nondecreasing on $[0,\infty)$, $V_n$ is convex. It is even. The measure is rotationally invariant, so its mean is $0$ and its covariance is scalar. The choice of $L$ gives

$$
\frac1n\int \|x\|^2\,d\mu_n(x)=1,
$$

so the covariance matrix is $I_n$. Thus $\mu_n\in\mathcal P_n^\infty$.

For $s>0$, set

$$
M_s=s\int_0^\infty h(r)r^{s-1}\,dr.
$$

For $x\ne0$, changing variables in the definition of $K_s(\mu_n)$ gives

$$
s\int_0^\infty \frac{e^{-V_n(rx)}}{e^{-V_n(0)}}r^{s-1}\,dr
=s\int_0^\infty h\!\left(\frac{r\|x\|}{L}\right)r^{s-1}\,dr
=\left(\frac{L}{\|x\|}\right)^s M_s.
$$

Thus $K_s(\mu_n)=B(0,L M_s^{1/s})$. By (4), $M_q=1$, so

$$
K_q(\mu_n)=B(0,L). \tag{5}
$$

We next show that all $K_s$ with $s\le q$ are contained in $K_q$. Since $h$ is continuous and strictly decreasing from $h(0)=1$ to $0$, for $0<t<1$ define $a_t=\sup\{r\ge0:h(r)>t\}$. Tonelli and the layer-cake formula give, for every $s>0$,

$$
M_s=s\int_0^\infty h(r)r^{s-1}\,dr
=\int_0^1 a_t^s\,dt.
$$

The measure $dt$ on $(0,1)$ has total mass $1$, so the $L^s(dt)$-norms of $a_t$ are increasing in $s$. Therefore, if $1\le s\le q$,

$$
M_s^{1/s}\le M_q^{1/q}=1,
$$

and hence $K_s(\mu_n)\subseteq K_q(\mu_n)$ by (5).

It remains to estimate $\mu_n(K_q(\mu_n))$. Let

$$
I=\int_0^1 h(r)r^{n-1}\,dr,\quad
J=\int_1^{r_0}h(r)r^{n-1}\,dr,\quad
H=\int_{r_0}^\infty h(r)r^{n-1}\,dr.
$$

Because $\Theta=0$ on $[0,r_0]$, $h(r)=e^{-Ar^2}$ there. First, using $1-r^2\le2(1-r)$ and $r^{n-1}\le e^{-(n-1)(1-r)}$ on $[0,1]$,

$$
I\le e^{-A}\int_0^1 e^{-(n-1-2A)(1-r)}\,dr
\le \frac{e^{-A}}{n-1-2A}
\le \frac{2e^{-A}}{n},
$$

where the last inequality follows from $n>4A+2$. Next, by (3),

$$
J\ge e^{-Ar_0^2}\int_1^{r_0}r^{n-1}\,dr
\ge \frac{e^{-A}}2\cdot\frac{r_0^n-1}{n}.
$$

Put $R=r_0^n$. From (2) and $q=Cn$,

$$
R=(r_0^q)^{n/q}=(\lambda e^{Ar_0^2})^{1/C}
\ge \lambda^{1/C}e^{A/C}
\ge \lambda e^B
\ge \frac78\cdot\frac{64}{\eta}
=\frac{56}{\eta},
$$

where we used $r_0>1$, $0<\lambda<1$, $C\ge1$, and $A/C=B$. Consequently

$$
\frac{J}{I}\ge \frac{R-1}{4}.
$$

Using (5),

$$
\mu_n(K_q(\mu_n))
=\frac{I}{I+J+H}
\le \frac{I}{I+J}
\le \frac1{1+(R-1)/4}
=\frac4{R+3}
<\frac4R
<\eta.
$$

For every $1\le s\le q$, $K_s(\mu_n)\subseteq K_q(\mu_n)$, so

$$
\sup_{1\le s\le Cn}\mu_n(K_s(\mu_n))<\eta.
$$

This proves the main assertion.

Finally, take $\eta=1/2$ and $c_0=3/4$. If the assertion of C006 were true, there would be constants $\alpha\ge1$, $\beta>0$, $K<\infty$, and $N_0$ such that for every $n\ge N_0$ and every $\mu\in\mathcal P_n^\infty$, with $p=\alpha n$ and $\gamma_n=1-\beta/p$, one has $\mu(\gamma_nK_p(\mu))\ge c_0$. Apply the construction with $C=\alpha$ and $\eta=1/2$. Choose

$$
n\ge \max\{N(C,1/2),N_0,\lfloor \beta/\alpha\rfloor+2\}.
$$

Then $0<\gamma_n<1$, $p=Cn$, and the constructed $\mu_n$ satisfies

$$
\mu_n(\gamma_nK_p(\mu_n))
\le \mu_n(K_p(\mu_n))<\frac12<c_0,
$$

a contradiction. Thus C006 is false.

The same construction also rules out the more general F008-budget version stated in R003. Indeed, suppose constants $C_0,N_0$ and choices $p=p(\mu,n)\ge1$, $0<\gamma=\gamma(\mu,n)<1$ satisfied

$$
p-1+\frac{p}{\gamma^{-p}-1}\le C_0n
$$

for all $n\ge N_0$ and all $\mu$. Then $p\le C_0n+1\le(C_0+1)n$. Applying the construction with $C=C_0+1$ and $\eta=1/2$, for any large $n$ the particular $\mu_n$ has $\mu_n(K_p(\mu_n))<1/2$ for every possible $1\le p\le Cn$; since $\gamma<1$, also $\mu_n(\gamma K_p(\mu_n))<1/2<c_0$. Hence no such choice can guarantee mass $c_0=3/4$.
<!-- hyra:end-body -->
