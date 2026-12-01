# Verified proof

[Back to knowledge](../../KNOWLEDGE.md#fact-ebdaccf42db5491c)

<!-- hyra:body -->
Fix $R\ge1$. Put

$$
\Lambda:=\sup_{0\le \xi\le1}|f'(\xi)|.
$$

The front. Let $\phi(\xi)=(1+e^\xi)^{-1}$. Then $\phi'=-\phi(1-\phi)$ and $\phi''=\phi(1-\phi)(1-2\phi)$. Since $f(\phi)=2\phi^2(1-\phi)$,

$$
\phi''+\phi'+f(\phi)
=\phi(1-\phi)(1-2\phi)-\phi(1-\phi)+2\phi^2(1-\phi)=0.
$$

Also $f\in C^1([0,1])$, $f(0)=f(1)=0$, $f\ge0$ on $[0,1]$, $0<\phi<1$, and $\phi(-\infty)=1$, $\phi(+\infty)=0$. Thus the front equation holds with speed $c_0=1$.

The graph data. The function $\omega(a)=e^{-1/a}$ for $a>0$, $\omega(a)=0$ for $a\le0$, is $C^\infty$ and flat at $0$. Hence $\alpha,\beta\in C^\infty([0,\infty))$, with

$$
0\le\alpha,\beta\le1,\quad
\alpha=0\text{ on }[0,2],\quad \alpha=1\text{ on }[3,\infty),
$$


$$
\beta=1\text{ on }[0,1],\quad \beta=0\text{ on }[2,\infty).
$$

Thus $\zeta_R(r)=\alpha(r/R)r^{-1/2}$ for $r>0$, with $\zeta_R(0)=0$, is $C^\infty([0,\infty))$, vanishes on $[0,2R]$, and equals $r^{-1/2}$ for $r\ge3R$. Consequently $\Theta_R(r)=\int_0^r\zeta_R(\rho)\,d\rho$ satisfies $\Theta_R=0$ on $[0,2R]$, $\Theta_R'(r)=\zeta_R(r)\to0$, and $0\le\Theta_R(r)\le2r^{1/2}$. The functions

$$
\gamma_R(r)=-1-\Theta_R(|r|),\qquad \eta_R(r)=\gamma_R(r)+\beta_R(|r|)
$$

are $C^1$ on $\mathbb R$, because each is constant near $r=0$. For $|r|\le2R$, $\gamma_R=-1$; for $|r|\le R$, $\eta_R=0$; for $|r|\le2R$, $-1\le\eta_R\le0$; and for $|r|\ge2R$, $\eta_R=\gamma_R$. Also

$$
\|\gamma_R'\|_\infty\le(2R)^{-1/2},
\qquad
\|(\beta_R(|\cdot|))'\|_\infty\le\|\beta'\|_\infty/R,
$$

so both functions are globally Lipschitz, have derivatives tending to $0$, and their Lipschitz constants are bounded by

$$
(2R)^{-1/2}+\|\beta'\|_\infty/R\to0
\qquad(R\to\infty).
$$

They agree outside $[-2R,2R]$.

Notation. Let $u=u^{\gamma_R}$, $v=u^{\eta_R}$ be the F009 (`45b090d863b0605d`) mild solutions, and set $h=u-v$. For $\theta\in\{\gamma_R,\eta_R\}$ write $\rho_\theta=-\partial_z u^\theta$. Define

$$
g_t(a)=(4\pi t)^{-1/2}e^{-a^2/(4t)},\qquad
H_t(a)=\int_a^\infty g_t(s)\,ds,
$$

and

$$
K_\theta(t,r,s)=\int_{\mathbb R}g_t(r-q)g_t(s-\theta(q))\,dq.
$$

F028 (`64bfdd5d13685c42`) gives the positive-time regularity used below to define $Q$. F009 gives $\partial_zu^\theta<0$, uniqueness, comparison for ordered subgraphs, and the level graphs.

Since the values of $u^\theta$ lie in $[0,1]$, the clipped and unclipped nonlinearities agree along these solutions. By uniqueness in F059 (`697076e168707c7a`), $u^\theta$ is also the F059 solution with clipped datum $u_0^\theta$. Comparing with the solution from the zero datum gives

$$
u^\theta(t)\le e^{\Lambda t}S(t)u_0^\theta. \tag{U}
$$

Also $\widehat f\ge0$ and the mild formula give

$$
u^\theta(t)\ge S(t)u_0^\theta. \tag{L}
$$

We next prove the two-sided vertical-derivative comparison. For $\delta>0$, define

$$
D_{\delta,0}^{\theta}(q,w)=\delta^{-1}\bigl(u_0^\theta-u_0^{\theta-\delta}\bigr)(q,w)
=\delta^{-1}\mathbf 1_{\{\theta(q)-\delta<w\le\theta(q)\}},
$$


$$
D_\delta^\theta(t,r,s)=\delta^{-1}\bigl(u^\theta-u^{\theta-\delta}\bigr)(t,r,s).
$$

By F009 uniqueness and translation invariance, $u^{\theta-\delta}(t,r,s)=u^\theta(t,r,s+\delta)$, so $D_\delta^\theta(t,r,s)\to\rho_\theta(t,r,s)$ as $\delta\downarrow0$. Subtracting the mild formulas and using the fundamental theorem of calculus gives

$$
D_\delta^\theta(t)=S(t)D_{\delta,0}^\theta+
\int_0^tS(t-s)\bigl(c_\delta(s)D_\delta^\theta(s)\bigr)\,ds,
$$

where

$$
c_\delta(t,r,s)=
\frac{f(u^\theta(t,r,s))-f(u^{\theta-\delta}(t,r,s))}
     {u^\theta(t,r,s)-u^{\theta-\delta}(t,r,s)}
$$

when the denominator is nonzero and $c_\delta=0$ otherwise; then $|c_\delta|\le\Lambda$. By F014 (`8585ca3454ecfacd`), $D_\delta^\theta$ is the bounded-potential solution with potential $c_\delta$ and nonnegative initial datum $D_{\delta,0}^\theta$. By F062 (`9be056bfe7cc3dc3`),

$$
e^{-\Lambda t}S(t)D_{\delta,0}^\theta
\le D_\delta^\theta(t)
\le e^{\Lambda t}S(t)D_{\delta,0}^\theta.
$$

Moreover

$$
S(t)D_{\delta,0}^\theta(t,r,s)
=\int_{\mathbb R}g_t(r-q)\frac1\delta
 \int_{\theta(q)-\delta}^{\theta(q)}g_t(s-w)\,dw\,dq
\longrightarrow K_\theta(t,r,s)
$$

by dominated convergence. Letting $\delta\downarrow0$ yields

$$
e^{-\Lambda t}K_\theta(t,r,s)\le\rho_\theta(t,r,s)\le e^{\Lambda t}K_\theta(t,r,s). \tag{1}
$$

Gaussian estimates. For $a>0$ and $c\ge0$,

$$
g_t(a+c)=g_t(a)\exp\!\left(-\frac{2ac+c^2}{4t}\right)
\le g_t(a)e^{-ac/(2t)}, \tag{2}
$$

and

$$
H_t(a+c)=\int_a^\infty g_t(s+c)\,ds
\le e^{-ac/(2t)}H_t(a). \tag{3}
$$

Fix

$$
r_t=t^2,\qquad z_t=t^5,
$$

and define

$$
M_t=\int_{|q|\le R}g_t(r_t-q)\,dq,\qquad
M_t^*=\int_{|q|\le2R}g_t(r_t-q)\,dq .
$$

For $t$ large enough that $t^2>2R$,

$$
M_t\ge 2R\,g_t(t^2+R),\qquad
M_t^*\le 4R\,g_t(t^2-2R),
$$

hence

$$
M_t^*\le
2\exp\!\left(\frac{(t^2+R)^2-(t^2-2R)^2}{4t}\right)M_t
\le 2e^{2Rt}M_t . \tag{4}
$$

Also the lower bound on $M_t$ implies that for every fixed $b\in\mathbb R$ and $\alpha>0$,

$$
e^{bt}M_t^{-1}e^{-\alpha z_t/t}\to0\qquad(t\to\infty), \tag{5}
$$

because the logarithm is bounded above by

$$
bt-\alpha t^4+\frac{(t^2+R)^2}{4t}+O(\log t)
=bt-\alpha t^4+\frac{t^3}{4}+\frac{Rt}{2}+O(\log t+1/t)\to-\infty .
$$

Choice of the moving level. Define

$$
\lambda_t=u(t,r_t,z_t).
$$

By F009, $0<\lambda_t<1$ and $X^{\gamma_R}_{\lambda_t}(t,r_t)=z_t$. Since $\gamma_R\le-1$,

$$
S(t)u_0^{\gamma_R}(t,r_t,z_t)
=\int_{\mathbb R}g_t(r_t-q)H_t(z_t-\gamma_R(q))\,dq
\le H_t(z_t+1).
$$

For $a>0$,

$$
H_t(a)=\int_a^\infty g_t(s)\,ds
\le \int_a^\infty \frac{s}{a}g_t(s)\,ds
=\frac{2t}{a}g_t(a).
$$

Using (U), for $a=z_t+1$,

$$
\lambda_t\le e^{\Lambda t}H_t(z_t+1)
\le e^{\Lambda t}\frac{2t}{z_t+1}g_t(z_t+1).
$$

For $t\ge1$, $z_t+1\ge t^5$, $(z_t+1)^2\ge t^{10}$, and $(4\pi t)^{-1/2}\le1$. Hence

$$
\lambda_t\le
2t^{-4}e^{\Lambda t}e^{-t^9/4}\to0.
$$

Thus $0<\lambda_t\le1/2$ for all large $t$.

Let

$$
y_t=X^{\eta_R}_{\lambda_t}(t,r_t).
$$

Because $\gamma_R\le\eta_R$, F009 comparison gives $u\le v$, hence $z_t\le y_t$. Because $\eta_R\le\gamma_R+1$, F009 comparison and vertical translation give

$$
v(t,r_t,z_t+1)\le u^{\gamma_R+1}(t,r_t,z_t+1)
=u(t,r_t,z_t)=\lambda_t,
$$

so $y_t\le z_t+1$.

We next prove the sharper lower bound $y_t\ge s_{0,t}:=z_t+1/2$ for large $t$. On $|q|\le R$, $\eta_R(q)=0$, while $\gamma_R(q)\le-1$ everywhere. Hence, by (L),

$$
v(t,r_t,s_{0,t})
\ge S(t)u_0^{\eta_R}(t,r_t,s_{0,t})
=\int_{\mathbb R}g_t(r_t-q)H_t(s_{0,t}-\eta_R(q))\,dq
\ge M_tH_t(s_{0,t}).
$$

On the other hand, by (U),

$$
\lambda_t=u(t,r_t,z_t)
\le e^{\Lambda t}S(t)u_0^{\gamma_R}(t,r_t,z_t)
\le e^{\Lambda t}H_t(z_t+1).
$$

By (3), with $a=s_{0,t}$ and $c=1/2$,

$$
H_t(z_t+1)=H_t(s_{0,t}+1/2)
\le H_t(s_{0,t})e^{-s_{0,t}/(4t)}
\le H_t(s_{0,t})e^{-z_t/(4t)}.
$$

Using (5) with $b=\Lambda$, $\alpha=1/4$, for all large $t$,

$$
e^{\Lambda t}H_t(z_t+1)<M_tH_t(s_{0,t})\le v(t,r_t,s_{0,t}).
$$

Thus $\lambda_t<v(t,r_t,s_{0,t})$. Since $\partial_zv<0$, $y_t>s_{0,t}$. Therefore, for large $t$,

$$
z_t<y_t\le z_t+1,\qquad I_t=[z_t,y_t].
$$

Numerator lower bound. Since $h_z=u_z-v_z=\rho_{\eta_R}-\rho_{\gamma_R}$, (1) gives

$$
h_z(t,r_t,z_t)
\ge e^{-\Lambda t}K_{\eta_R}(t,r_t,z_t)
       -e^{\Lambda t}K_{\gamma_R}(t,r_t,z_t).
$$

On $|q|\le R$, $\eta_R(q)=0$, so

$$
K_{\eta_R}(t,r_t,z_t)\ge M_tg_t(z_t).
$$

Since $\gamma_R(q)\le-1$ and $t^5+1>0$, monotonicity of $g_t$ on $(0,\infty)$ gives

$$
K_{\gamma_R}(t,r_t,z_t)
\le\int_{\mathbb R}g_t(r_t-q)g_t(z_t+1)\,dq
=g_t(z_t+1).
$$

By (2) and (5) with $b=2\Lambda$, $\alpha=1/2$,

$$
\frac{e^{2\Lambda t}g_t(z_t+1)}{M_tg_t(z_t)}
\le e^{2\Lambda t}M_t^{-1}e^{-z_t/(2t)}\to0.
$$

Hence, for all large $t$,

$$
h_z(t,r_t,z_t)\ge\frac12e^{-\Lambda t}M_tg_t(z_t)>0. \tag{6}
$$

Denominator upper bound. Since $y_t\in I_t$,

$$
p_{\min,t}\le\rho_{\eta_R}(t,r_t,y_t)
\le e^{\Lambda t}K_{\eta_R}(t,r_t,y_t)
$$

by (1). Split the integral for $K_{\eta_R}$ into $|q|\le2R$ and $|q|>2R$. On $|q|\le2R$, $-1\le\eta_R(q)\le0$, so for $y_t>0$,

$$
g_t(y_t-\eta_R(q))\le g_t(y_t).
$$

On $|q|>2R$, $\eta_R=\gamma_R\le-1$, so

$$
g_t(y_t-\eta_R(q))\le g_t(y_t+1)
\le g_t(y_t)e^{-y_t/(2t)}.
$$

Because $y_t>s_{0,t}>0$, $g_t(y_t)\le g_t(s_{0,t})$, and

$$
g_t(y_t)e^{-y_t/(2t)}
\le g_t(s_{0,t})e^{-s_{0,t}/(2t)}
\le g_t(s_{0,t})e^{-z_t/(2t)}.
$$

By (5) with $b=0$, $\alpha=1/2$, $e^{-z_t/(2t)}\le M_t$ for large $t$. Combining this with (4),

$$
K_{\eta_R}(t,r_t,y_t)
\le M_t^*g_t(s_{0,t})+M_tg_t(s_{0,t})
\le\bigl(2e^{2Rt}+1\bigr)M_tg_t(s_{0,t})
\le4e^{2Rt}M_tg_t(s_{0,t})
$$

for all large $t$. Thus

$$
p_{\min,t}\le4e^{(\Lambda+2R)t}M_tg_t(s_{0,t}). \tag{7}
$$

Finally, $\Omega_1$ is a sum of nonnegative terms and contains $|h_z|/p_{\min}$. Since $s_{0,t}=z_t+1/2$, (6) and (7) yield, for all large $t$,

$$
\Omega_1(t,r_t,\lambda_t)
\ge\frac{|h_z(t,r_t,z_t)|}{p_{\min,t}}
\ge\frac18e^{-(2\Lambda+2R)t}\frac{g_t(z_t)}{g_t(z_t+1/2)}.
$$

The quotient of Gaussians equals

$$
\frac{g_t(z_t)}{g_t(z_t+1/2)}
=\exp\!\left(\frac{(z_t+1/2)^2-z_t^2}{4t}\right)
=\exp\!\left(\frac{z_t}{4t}+\frac1{16t}\right).
$$

Since $z_t=t^5$,

$$
\Omega_1(t,r_t,\lambda_t)
\ge
\frac18\exp\!\left(\frac{t^4}{4}+\frac1{16t}-(2\Lambda+2R)t\right)
\to\infty .
$$

For all large $t$, $\lambda_t\in(0,1/2]$. Taking $t_m=m$, $r_m=m^2$, and $\lambda_m:=\lambda_{t_m}$ for all integers $m$ above the threshold gives $t_m\to\infty$, $|r_m|\to\infty$, and $\lambda_m\in(0,1/2]$, while $\Omega_1(t_m,r_m,\lambda_m)\to\infty$. Since $R\ge1$ was arbitrary and the Lipschitz constants of $\gamma_R,\eta_R$ tend to $0$ as $R\to\infty$, for every prescribed $\varepsilon>0$ one can choose $R$ with both Lipschitz constants below $\varepsilon$ and then use this fixed pair. This proves the stated small-Lipschitz counterexample.
<!-- hyra:end-body -->
