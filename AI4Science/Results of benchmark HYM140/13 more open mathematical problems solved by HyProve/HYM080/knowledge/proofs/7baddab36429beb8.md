# Verified proof

[Back to knowledge](../../KNOWLEDGE.md#fact-7baddab36429beb8)

<!-- hyra:body -->
Facts F009 (`45b090d863b0605d`) and F016 (`e9a564eba8cc3c13`) give the stated mild solution, its representative-independence, the unique level graphs, strict vertical decrease, and the signed component identity

$$
\partial_{p_i}X_\lambda(t,p)
=\frac{\partial_{p_i}u(t,p,X_\lambda(t,p))}
{-\partial_zu(t,p,X_\lambda(t,p))}.
\tag{S}
$$

Since $-\partial_zu(t,p,z)>0$ everywhere, taking absolute values in (S) gives

$$
\left|\partial_{p_i}X_\lambda(t,p)\right|
=\frac{\left|\partial_{p_i}u(t,p,X_\lambda(t,p))\right|}
{-\partial_zu(t,p,X_\lambda(t,p))}.
\tag{1}
$$

This proves (AI). All estimates of absolute derivatives below use (1) with the absolute value in the numerator.

Put $\Lambda=\sup_{[0,1]}|f'|$. Fix $0<\tau<T<\infty$. Write $G_t^m(y)=(4\pi t)^{-m/2}e^{-|y|^2/(4t)}$, $K_t=G_t^n$, $g_t=G_t^1$, and $Q_t(a)=\int_a^\infty g_t(s)\,ds$. The full heat semigroup on $\mathbb R^N$ is denoted $S_t$; its kernel is $K_t(p-q)g_t(z-r)$. In the next paragraphs $S_t^{(d)}$ denotes the heat semigroup on $\mathbb R^d$.

We first record a linear comparison lemma, using only F014 (`8585ca3454ecfacd`) and Picard positivity for a bounded source. Suppose $r$ is a bounded mild solution on $[0,\Theta]\times\mathbb R^d$ of

$$
r(t)=\int_0^tS_{t-s}^{(d)}\bigl(b(s)r(s)+H(s)\bigr)\,ds,
\tag{L1}
$$

where $b,H\in L^\infty$, $b\ge0$, and $H\ge0$. Let $r_0=0$ and define

$$
r_{k+1}(t)=\int_0^tS_{t-s}^{(d)}\bigl(b(s)r_k(s)+H(s)\bigr)\,ds.
$$

The heat kernel is nonnegative, so each $r_k\ge0$. Put $B_\infty=\|b\|_\infty$, $H_\Theta=\operatorname{ess\,sup}_{0<s<\Theta}\|H(s)\|_\infty$, and $L=\max\{1,B_\infty\}$. For $\delta_k:=r_{k+1}-r_k$, pointwise induction gives

$$
\|\delta_k(t)\|_\infty\le H_\Theta\frac{L^{k+1}t^{k+1}}{(k+1)!}
\qquad(0\le t\le\Theta).
$$

Indeed, $\|\delta_0(t)\|_\infty=\|r_1(t)\|_\infty\le H_\Theta t\le H_\Theta Lt$, and

$$
\|\delta_{k+1}(t)\|_\infty
\le B_\infty\int_0^t\|\delta_k(s)\|_\infty\,ds
\le H_\Theta\frac{L^{k+2}t^{k+2}}{(k+2)!}.
$$

Thus $r_k$ converges uniformly on $[0,\Theta]$ to a nonnegative function $\widetilde r$ satisfying (L1). The difference $r-\widetilde r$ satisfies (L1) with $H=0$; F014 gives uniqueness for the homogeneous zero-data equation, hence $r=\widetilde r\ge0$.

Consequently, if $|a|\le\Lambda$, $q_0\ge0$, and $q$ is the F014 mild solution of $q(t)=S_t^{(d)}q_0+\int_0^tS_{t-s}^{(d)}a(s)q(s)\,ds$, then

$$
e^{-\Lambda t}S_t^{(d)}q_0\le q(t)\le e^{\Lambda t}S_t^{(d)}q_0
\tag{L2}
$$

for $0\le t\le T$. F014 gives $q\ge0$. For the lower bound, set $d_0=a+\Lambda\ge0$ and $v=e^{\Lambda t}q$. The shifted Duhamel identity

$$
v(t)=S_t^{(d)}q_0+\int_0^tS_{t-s}^{(d)}d_0(s)v(s)\,ds
\tag{SD}
$$

follows by substituting $q(s)=S_s^{(d)}q_0+\int_0^sS_{s-r}^{(d)}a(r)q(r)\,dr$ into its right-hand side, using $S_{t-s}^{(d)}S_s^{(d)}=S_t^{(d)}$, $S_{t-s}^{(d)}S_{s-r}^{(d)}=S_{t-r}^{(d)}$, $\int_0^t\Lambda e^{\Lambda s}\,ds=e^{\Lambda t}-1$, and $\int_r^t\Lambda e^{\Lambda s}\,ds=e^{\Lambda t}-e^{\Lambda r}$, together with Fubini. Let $r=v-S_t^{(d)}q_0$. From (SD),

$$
r(t)=\int_0^tS_{t-s}^{(d)}\bigl(d_0(s)r(s)+d_0(s)S_s^{(d)}q_0\bigr)\,ds.
$$

Here $d_0\ge0$, $S_s^{(d)}q_0\ge0$, so the preceding positivity lemma gives $r\ge0$. Thus $q(t)\ge e^{-\Lambda t}S_t^{(d)}q_0$. For the upper bound, set $\overline q(t)=e^{\Lambda t}S_t^{(d)}q_0$. Since

$$
\int_0^t\Lambda S_{t-s}^{(d)}\overline q(s)\,ds
=\Lambda S_t^{(d)}q_0\int_0^t e^{\Lambda s}\,ds
=(e^{\Lambda t}-1)S_t^{(d)}q_0,
$$

$\overline q$ solves the linear mild equation with coefficient $\Lambda$. Hence $\rho=\overline q-q$ satisfies

$$
\rho(t)=\int_0^tS_{t-s}^{(d)}
\bigl(\Lambda\rho(s)+(\Lambda-a(s))q(s)\bigr)\,ds.
$$

Here $\Lambda\ge0$, $\Lambda-a\ge0$, and $q\ge0$, so the positivity lemma gives $\rho\ge0$. This proves (L2).

Next, choose $\rho_0>1$ so large that $\gamma$ is $C^1$ and $|\nabla\gamma|\le1$ outside $B_{\rho_0-1}$, and set $M_0=\sup_{\overline B_{\rho_0}}|\gamma|<\infty$. Splitting a segment at its first and last intersections with $\overline B_{\rho_0}$ gives

$$
|\gamma(q)-\gamma(p)|\le |q-p|+C_\gamma,\qquad C_\gamma:=2M_0,
\tag{2}
$$

for all $p,q$. Also define

$$
\omega(R):=\sup_{|p|\ge R,\ |q-p|\le1}|\gamma(q)-\gamma(p)|.
$$

For $R>\rho_0+1$, the segment from $p$ to $q$ lies outside $B_{\rho_0-1}$, so

$$
\omega(R)\le \sup_{|\xi|\ge R-1}|\nabla\gamma(\xi)|\longrightarrow0 .
\tag{3}
$$

We now prove a lower bound for $-\partial_zu$. For $0<h<1$, define

$$
W_h(t,p,z)=\frac{u(t,p,z)-u(t,p,z+h)}h .
$$

Translation invariance of the heat semigroup and the mild formula for $u$ show that $W_h$ is the F014 mild solution of a homogeneous linear equation with coefficient

$$
a_h(t,p,z)=
\frac{f(u(t,p,z))-f(u(t,p,z+h))}
{u(t,p,z)-u(t,p,z+h)}
$$

when the denominator is nonzero, and $a_h=0$ otherwise. Since $u\in[0,1]$, $|a_h|\le\Lambda$. Its initial datum is

$$
W_{h,0}(p,z)=h^{-1}1_{\{\gamma(p)-h<z\le\gamma(p)\}}\ge0.
$$

By (L2),

$$
W_h(t,p,z)\ge e^{-\Lambda t}S_tW_{h,0}(p,z)
\ge e^{-\Lambda T}
\int_{\mathbb R^n}K_t(p-q)\frac1h
\int_{\gamma(q)-h}^{\gamma(q)}g_t(z-r)\,dr\,dq .
$$

Letting $h\downarrow0$ and using the positive-time $C^1$ regularity from F028 (`64bfdd5d13685c42`) gives, for $A=z-\gamma(p)$ and $t\in[\tau,T]$,

$$
-\partial_zu(t,p,z)\ge e^{-\Lambda T}\mathcal D_A^t(p),
\qquad
\mathcal D_A^t(p):=\int_{\mathbb R^n}K_t(p-q)g_t(A+\gamma(p)-\gamma(q))\,dq .
\tag{4}
$$

Dominated convergence is justified here because $0<h<1$ makes the vertical average at most $\|g_t\|_\infty$, while $K_t(p-q)$ is integrable in $q$.

We next bound the height of interior levels uniformly on the time interval. Define $a_0(t,p,z)=f(u(t,p,z))/u(t,p,z)$ for $t>0$; F016 gives $u(t,p,z)>0$, and $f(0)=0$ gives $|a_0|\le\Lambda$. The mild formula for $u$ says $u$ is the F014 solution of the linear equation with coefficient $a_0$ and datum $u_0\ge0$. Hence (L2) gives

$$
u(t)\le e^{\Lambda t}S_tu_0\le e^{\Lambda T}S_tu_0
\qquad(\tau\le t\le T).
\tag{5}
$$

For $A\in\mathbb R$,

$$
S_tu_0(p,\gamma(p)+A)
=
\int_{\mathbb R^n}K_t(h)Q_t(A+\gamma(p)-\gamma(p-h))\,dh .
$$

By (2) and monotonicity of $Q_t$, for $A>C_\gamma$,

$$
S_tu_0(p,\gamma(p)+A)
\le \int_{\mathbb R^n}K_t(h)Q_t(A-C_\gamma-|h|)\,dh .
\tag{6}
$$

For $A>2C_\gamma$, put $r=(A-C_\gamma)/2>0$. If $|h|\le r$, then $A-C_\gamma-|h|\ge r>0$. After the changes of variables $h=\sqrt t\,y$,

$$
Q_t(s)=\int_{s/\sqrt t}^\infty g_1(y)\,dy,\qquad
\int_{|h|>r}K_t(h)\,dh=\int_{|y|>r/\sqrt t}K_1(y)\,dy,
$$

so $Q_t(s)\le Q_T(s)$ for $s>0$ and $\int_{|h|>r}K_t\le\int_{|h|>r}K_T$ when $t\le T$. Since $Q_t\le1$, (6) implies, uniformly for $t\in[\tau,T]$,

$$
S_tu_0(p,\gamma(p)+A)
\le
Q_T(r)+\int_{|h|>r}K_T(h)\,dh=:\Psi(A),
\tag{7}
$$

and $\Psi(A)\to0$ as $A\to\infty$. Fix $\delta\in(0,1/2)$ and choose $B_\delta^+>2C_\gamma$ with $e^{\Lambda T}\Psi(B_\delta^+)<\delta$. If $\lambda\ge\delta$ and $A_\lambda(t,p):=X_\lambda(t,p)-\gamma(p)\ge B_\delta^+$, then F009's strict vertical decrease and (5), (7) give

$$
\lambda=u(t,p,\gamma(p)+A_\lambda(t,p))
\le u(t,p,\gamma(p)+B_\delta^+)
\le e^{\Lambda T}\Psi(B_\delta^+)<\delta\le\lambda,
$$

a contradiction. Hence $A_\lambda(t,p)\le B_\delta^+$ whenever $\lambda\ge\delta$.

For the lower side, set

$$
\widehat f(s)=-f(1-s),\qquad \widehat\gamma(p)=-\gamma(p),\qquad
\widehat u(t,p,z)=1-u(t,p,-z).
$$

The function $\widehat f$ satisfies the same hypotheses as $f$ with the same $\Lambda$, and $\widehat\gamma$ satisfies the same graph hypotheses with the same constant $C_\gamma$ in (2). The reflected function $\widehat u$ is mild for $\widehat f$: this follows from the mild formula for $u$, invariance of the heat kernel under $(p,z)\mapsto(p,-z)$, and $S_t1=1$. Its initial datum is $1_{\{z<-\gamma(p)\}}$, which agrees with the standard subgraph datum $1_{\{z\le\widehat\gamma(p)\}}$ except on the graph of $\widehat\gamma$; that graph has $\mathbb R^{n+1}$-measure zero by Fubini, so the two heat convolutions are identical. F009/F016 therefore identify $\widehat u$ with the mild solution for $\widehat f,\widehat\gamma$. Its level graphs satisfy $\widehat X_\mu(t,p)=-X_{1-\mu}(t,p)$. Applying the upper-height argument to $\widehat u$ gives $B_\delta^-$ such that $\widehat X_\mu-\widehat\gamma\le B_\delta^-$ whenever $\mu\ge\delta$. Taking $\mu=1-\lambda$ yields $A_\lambda(t,p)\ge -B_\delta^-$ whenever $\lambda\le1-\delta$. Thus, with $B_\delta:=\max\{B_\delta^+,B_\delta^-\}$,

$$
\delta\le\lambda\le1-\delta
\quad\Longrightarrow\quad
|A_\lambda(t,p)|\le B_\delta
\quad\text{for all }p\in\mathbb R^n,\ \tau\le t\le T.
\tag{8}
$$

Now fix $\delta\in(0,1/2)$. By (3), choose $R_0>\rho_0+1$ such that $\omega(R_0)\le1$. If $|p|\ge R_0$, $\delta\le\lambda\le1-\delta$, and $A=A_\lambda(t,p)$, then $|A|\le B_\delta$ by (8). For $|q-p|\le1$,

$$
|A+\gamma(p)-\gamma(q)|\le B_\delta+1 .
$$

Moreover, for $t\in[\tau,T]$,

$$
\int_{B_1(p)}K_t(p-q)\,dq\ge \eta_T:=\int_{B_1}K_T(h)\,dh>0,
$$

and

$$
g_t(s)\ge (4\pi T)^{-1/2}
\exp\!\left(-\frac{(B_\delta+1)^2}{4\tau}\right)
\quad\text{whenever }|s|\le B_\delta+1.
$$

Consequently,

$$
\mathcal D_A^t(p)\ge c_\delta
:=\eta_T(4\pi T)^{-1/2}
\exp\!\left(-\frac{(B_\delta+1)^2}{4\tau}\right)>0 .
\tag{9}
$$

Using (1), (4), and (9), for each $i$,

$$
|\partial_{p_i}X_\lambda(t,p)|
\le e^{\Lambda T}c_\delta^{-1}
|\partial_{p_i}u(t,p,X_\lambda(t,p))|,
$$

and hence

$$
|\nabla_pX_\lambda(t,p)|
\le \sqrt n\,e^{\Lambda T}c_\delta^{-1}
|\nabla_pu(t,p,X_\lambda(t,p))|
$$

whenever $\tau\le t\le T$, $|p|\ge R_0$, and $\delta\le\lambda\le1-\delta$. Fact F048 (`053109faac3aaadb`) gives

$$
\lim_{R\to\infty}\sup_{\tau\le t\le T,\ |p|\ge R,\ z\in\mathbb R}
|\nabla_pu(t,p,z)|=0.
$$

Therefore, for every fixed $\delta\in(0,1/2)$,

$$
\lim_{R\to\infty}
\sup_{\substack{\tau\le t\le T,\ |p|\ge R\\ \delta\le\lambda\le1-\delta}}
|\nabla_pX_\lambda(t,p)|=0.
\tag{10}
$$

To include all levels, use F051 (`2738fa267aac2cd2`), which says

$$
\lim_{\lambda\downarrow0}\sup_{\tau\le t\le T,\ p}|\nabla_pX_\lambda(t,p)|=
\lim_{\lambda\uparrow1}\sup_{\tau\le t\le T,\ p}|\nabla_pX_\lambda(t,p)|=0.
\tag{11}
$$

Given $\varepsilon>0$, choose $\delta\in(0,1/2)$ so that both endpoint suprema in (11) are at most $\varepsilon$ for $0<\lambda\le\delta$ and $1-\delta\le\lambda<1$. Then choose $R\ge R_0$ so that the interior supremum in (10) is at most $\varepsilon$ for $|p|\ge R$. The three level ranges cover $0<\lambda<1$, hence

$$
\sup_{\substack{\tau\le t\le T,\ |p|\ge R\\ 0<\lambda<1}}
|\nabla_pX_\lambda(t,p)|\le\varepsilon .
$$

Letting $\varepsilon\downarrow0$ proves the asserted spatial tail.

It remains to prove the compact-time supremum bound. Choose $\delta\in(0,1/2)$ so that the two endpoint suprema in (11) are at most $1$, and then, by the spatial tail just proved, choose $R<\infty$ so that the full supremum over $|p|\ge R$, $\tau\le t\le T$, and $0<\lambda<1$ is at most $1$. Let $M_R=\sup_{|p|\le R}|\gamma(p)|<\infty$ and put $L_R=M_R+B_\delta$. By (8), every $(t,p,\lambda)$ with $|p|\le R$ and $\delta\le\lambda\le1-\delta$ has $|X_\lambda(t,p)|\le L_R$. On the compact set

$$
\mathcal K=[\tau,T]\times\overline B_R\times[-L_R,L_R],
$$

F028 gives continuity of $\partial_{p_i}u$ and $\partial_zu$, while F009 gives $-\partial_zu>0$ everywhere on $\mathcal K$. Hence

$$
N_i:=\sup_{\mathcal K}|\partial_{p_i}u|<\infty,\qquad
\kappa:=\inf_{\mathcal K}(-\partial_zu)>0 .
$$

Using (1),

$$
\sup_{\substack{\tau\le t\le T,\ |p|\le R\\ \delta\le\lambda\le1-\delta}}
|\nabla_pX_\lambda(t,p)|
\le \frac{\sqrt n\,\max_iN_i}{\kappa}<\infty .
$$

Together with the endpoint choice on $|p|\le R$ and the tail choice on $|p|\ge R$, this gives

$$
\sup_{\substack{\tau\le t\le T\\ p\in\mathbb R^n,\ 0<\lambda<1}}
|\nabla_pX_\lambda(t,p)|<\infty,
$$

which is the first compact-time assertion. The spatial tail proved above is the second.

<!-- hyra:end-body -->
