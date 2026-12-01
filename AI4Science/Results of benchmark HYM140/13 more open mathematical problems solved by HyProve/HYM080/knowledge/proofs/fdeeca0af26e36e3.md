# Verified proof

[Back to knowledge](../../KNOWLEDGE.md#fact-fdeeca0af26e36e3)

<!-- hyra:body -->
We use F009, cited as a predecessor. It gives $0<u<1$ for $t>0$, $\partial_Nu<0$, the vertical limits $1$ and $0$, and a unique $C^1$ inverse graph $X_\lambda$ satisfying

$$
\partial_iX_\lambda(t,x')=-\frac{\partial_iu(t,x',X_\lambda(t,x'))}{\partial_Nu(t,x',X_\lambda(t,x'))}.
\tag{F}
$$

Let $G_t$ be the heat kernel and write $S(t)v=G_t*v$. From the mild formula and the semigroup property, for $0<a<b$,

$$
u(b)=S(b-a)u(a)+\int_a^bS(b-s)f(u(s))\,ds.
\tag{D}
$$

We shall use three elementary heat-kernel estimates, all following from the scaling $G_t(x)=t^{-N/2}G_1(x/\sqrt t)$:

$$
\|\partial_iS(t)\|_{L^\infty\to L^\infty}\le K t^{-1/2},\qquad
\|D_{ij}S(1)\|_{L^\infty\to L^\infty}\le K,
\tag{H1}
$$

and

$$
\|\partial_iG_t(\cdot+h)-\partial_iG_t(\cdot)\|_{L^1}
\le K\min\bigl(t^{-1/2},|h|t^{-1}\bigr),\qquad
\|S(t)v-v\|_\infty\le K\sqrt t\,\|\nabla v\|_\infty .
\tag{H2}
$$

Here and below $K$ denotes a constant depending only on $N$, changing from line to line. Put $M:=\sup_{[0,1]}|f|$ and $L:=\sup_{[0,1]}|f'|$.

First derive a uniform gradient bound. For $t\ge1$, use (D) with $a=t-\tfrac12$:

$$
u(t)=S(\tfrac12)u(t-\tfrac12)+\int_0^{1/2}S(r)f(u(t-r))\,dr.
$$

Differentiating in space and using (H1) and $|u|\le1$,

$$
|\nabla u(t,x)|\le K+K M\int_0^{1/2}r^{-1/2}\,dr=:C_1
\tag{1}
$$

for all $t\ge1$, $x\in\mathbb R^N$.

Hence, for $t\ge1$, $0<u(t,x)\le\lambda_0$, and $\lambda=u(t,x)$, formula (F) gives

$$
\partial_iu(t,x)=-\partial_Nu(t,x)\,\partial_iX_\lambda(t,x'),
$$

so

$$
|\partial_iu(t,x)|\le C_1A_{\lambda_0}(t).
\tag{2}
$$

Next we prove translate compactness. Set $g(t,x):=f(u(t,x))$. By (1), for $s\ge1$,

$$
\|g(s)\|_\infty\le M,\qquad \|\nabla g(s)\|_\infty\le L C_1.
\tag{3}
$$

For $t\ge2$, use (D) with $a=t-1$. Differentiating once and then moving one further derivative from the heat kernel to $g$, for $1\le i,j\le N$,

$$
D_{ij}u(t)=D_{ij}S(1)u(t-1)
+\int_0^1\partial_iS(r/2)S(r/2)\partial_jg(t-r)\,dr.
\tag{4}
$$

This identity is justified by dominated convergence using $\|\partial_iS(r/2)\|\le K r^{-1/2}$ and the $W^{1,\infty}$ bound (3); at the same time it shows the existence and continuity of these second spatial derivatives for $t\ge2$. From (H1) and (3),

$$
\|D^2u(t)\|_\infty\le K+K\int_0^1r^{-1/2}\,dr=:C_2\qquad(t\ge2).
\tag{5}
$$

We record the resulting uniform continuity. For $t\ge1$ and $0<\tau\le\tfrac12$, formula (D) with $a=t$, together with (H2) and (1), gives

$$
\|u(t+\tau)-u(t)\|_\infty\le K C_1\sqrt\tau+M\tau.
\tag{6}
$$

For $t\ge2$, applying the same formula to $\nabla u$ and using $S(\tau)\nabla u(t)-\nabla u(t)$, (H2), and (5), gives

$$
\|\nabla u(t+\tau)-\nabla u(t)\|_\infty
\le K C_2\sqrt\tau+K M\sqrt\tau.
\tag{7}
$$

Also (5) gives Lipschitz continuity of $\nabla u$ in space. Since $f'$ is uniformly continuous on $[0,1]$, the functions $\partial_jg=f'(u)\partial_ju$ are uniformly continuous on $[2,\infty)\times\mathbb R^N$; let $\omega(\delta)\downarrow0$ satisfy

$$
|\partial_jg(t,x)-\partial_jg(s,y)|\le\omega(|t-s|+|x-y|)
\tag{8}
$$

for $t,s\ge2$.

We now show uniform continuity of $D^2u$ for $t\ge3$. In (4), replace $t$ by $t$ and by $t+\tau$, with $0<\tau\le\tfrac12$. The first term is controlled by (6):

$$
\|D_{ij}S(1)[u(t+\tau-1)-u(t-1)]\|_\infty
\le K\bigl(KC_1\sqrt\tau+M\tau\bigr).
$$

For the integral term, use (8) and the contraction of $S(r/2)$:

$$
\Bigl\|\int_0^1\partial_iS(r/2)S(r/2)
[\partial_jg(t+\tau-r)-\partial_jg(t-r)]\,dr\Bigr\|_\infty
\le K\omega(\tau)\int_0^1r^{-1/2}dr.
$$

Thus $D_{ij}u$ is uniformly continuous in time for $t\ge3$. For a spatial increment $h$, the first term in (4) is controlled by $K|h|$, because $D_{ij}G_1$ has integrable gradient. For the integral term, split the $r$-integral at $r=h^2$ (say $|h|\le1/2$). For $0<r<h^2$, bound the two displayed terms separately by $K r^{-1/2}$. For $h^2\le r\le1$, move the increment to the kernel and use (H2):

$$
\|\partial_iS(r/2)[S(r/2)\partial_jg(t-r)](\cdot+h)
-\partial_iS(r/2)[S(r/2)\partial_jg(t-r)]\|_\infty
\le K |h|r^{-1}.
$$

Hence the integral difference is at most

$$
K\int_0^{h^2}r^{-1/2}dr+K|h|\int_{h^2}^1\frac{dr}{r}
=K\bigl(|h|+|h||\log|h||\bigr),
$$

which defines a modulus tending to $0$. Therefore $D^2u$ is uniformly continuous for $t\ge3$.

The functions $u$, $\nabla u$, and $D^2u$ are uniformly bounded and uniformly equicontinuous on $[3,\infty)\times\mathbb R^N$. By Arzela-Ascoli on exhausted compact subsets, for every sequence $t_n\to\infty$ and $x_n\in\mathbb R^N$, after discarding finitely many terms and passing to a subsequence, the translates

$$
u_n(s,y):=u(t_n+s,x_n+y),\qquad -1<s<1,
$$

converge uniformly with their first and second spatial derivatives on every compact subset of $(-1,1)\times\mathbb R^N$. Since each $u$ is a mild solution, each $u_n$ satisfies the PDE in distributions. The convergence is enough to pass to the limit in the weak formulation, so the limit $U$ is a distributional solution of $\partial_sU=\Delta U+f(U)$. The limit has continuous spatial derivatives up to order two, so the distributional time derivative equals the continuous function $\Delta U+f(U)$; hence $U\in C^{2,1}_{\mathrm{loc}}$.

Assume now the desired conclusion fails. Then there are $\varepsilon>0$, $t_n\to\infty$, $x_n$, and, after finitely many choices, a fixed $i\le N-1$ and a fixed sign with

$$
\partial_iu(t_n,x_n)\ge\varepsilon.
\tag{9}
$$

For every $\lambda_0<1$, estimate (2) and $A_{\lambda_0}(t_n)\to0$ show that $u(t_n,x_n)>\lambda_0$ for all large $n$. Taking $\lambda_0=1-1/m$ gives $u(t_n,x_n)\to1$. By the compactness above, pass to a further subsequence with $u_n\to U$ in $C^{2,1}_{\mathrm{loc}}$. Then $0\le U\le1$, $U(0,0)=1$, and $\partial_iU(0,0)\ge\varepsilon$.

Let $V:=1-U$. Then $V\ge0$, $V(0,0)=0$, and

$$
V_s=\Delta V+a(s,y)V,\qquad
a(s,y):=\int_0^1f'\bigl(U(s,y)+\theta(1-U(s,y))\bigr)\,d\theta,
$$

because $f(1)-f(U)=a(1-U)$ and $f(1)=0$. The coefficient $a$ is continuous and bounded; choose $M_0$ with $|a|\le M_0$.

We prove $V(s,y)=0$ for every $-1<s<0$. Suppose $V(s_0,y_0)>0$ for some $s_0\in(-1,0)$. By continuity choose a nonzero $h\in C_c(\mathbb R^N)$ with $0\le h\le V(s_0,\cdot)$ and $h(y_0)>0$. Let $H$ be the classical solution of

$$
H_s=\Delta H-M_0H\quad(s>s_0),\qquad H(s_0,\cdot)=h.
$$

Then $H$ is continuous up to $s=s_0$, $0\le H\le\|h\|_\infty e^{-M_0(s-s_0)}$, and $H(0,0)>0$. With $L_0:=\partial_s-\Delta-a$, we have $L_0V=0$ and $L_0H=(-M_0-a)H\le0$, since $a\ge-M_0$. Thus $Y:=V-H$ satisfies $L_0Y\ge0$ and $Y(s_0,\cdot)\ge0$.

To compare on the whole space, set $K_0:=M_0+1$ and $\widetilde Y(s,y):=e^{-K_0(s-s_0)}Y(s,y)$. Then

$$
\widetilde L\widetilde Y\ge0,\qquad
\widetilde L:=\partial_s-\Delta-(a-K_0),
$$

and $a-K_0\le-1$. For $R>0$, set

$$
P_R(s,y):=\frac{B}{R^2}\bigl(1+|y|^2+2N(s-s_0)\bigr),
$$

where $B>\sup_{[s_0,0]\times\mathbb R^N}|\widetilde Y|$. Then $\widetilde LP_R=-(a-K_0)P_R\ge0$. At $s=s_0$, $\widetilde Y+P_R\ge0$; at $|y|=R$, $|\widetilde Y|\le B\le P_R$, so $\widetilde Y+P_R\ge0$. If $\widetilde Y+P_R$ were negative somewhere in $[s_0,0]\times\overline B_R$, a negative minimum would occur either at an interior time $s_0<s<0$ or at terminal time $s=0$, with $|y|<R$. At such a point $\partial_s\le0$ (equal to $0$ in the interior case, nonpositive at terminal), $\Delta\ge0$, and the tested function is negative while $a-K_0\le-1$; hence $\widetilde L(\widetilde Y+P_R)<0$, contradicting $\widetilde L(\widetilde Y+P_R)\ge0$. Therefore $\widetilde Y+P_R\ge0$. Letting $R\to\infty$ at $(0,0)$ gives $\widetilde Y(0,0)\ge0$, i.e. $V(0,0)\ge H(0,0)>0$, contradiction.

Thus $V\equiv0$ on $(-1,0)\times\mathbb R^N$. By continuity, $V(0,y)=0$ for every $y$, and therefore $\partial_iV(0,0)=0$. Hence $\partial_iU(0,0)=0$, contradicting $\partial_iU(0,0)\ge\varepsilon$. Therefore $\sup_x|\partial_iu(t,x)|\to0$ for each transverse coordinate $i$. Since $N-1$ is finite, $\sup_x|\nabla_{x'}u(t,x)|\to0$.
<!-- hyra:end-body -->
