# Verified proof

[Back to knowledge](../../KNOWLEDGE.md#fact-e3caf5dc6bc169f5)

<!-- hyra:body -->
Fix $0<\lambda<1$. We prove the statement with the constants selected below. At the translated saddle, write $\varsigma=(-1)^{m+n}$. Since $H(x_1,x_2)=(-1)^{m+n}\sin X\sin Y$, the uncontrolled drift in $(X,Y)$-coordinates is

$$
\dot X=-\varsigma\sin X\cos Y,\qquad \dot Y=\varsigma\cos X\sin Y.
$$

If $\varsigma=1$, the normalized coordinates are $(\chi,\psi)=(X,Y)$. If $\varsigma=-1$, longitude and latitude are interchanged, $(\chi,\psi)=(Y,X)$, and

$$
\chi'=\dot Y=-\cos X\sin Y=-\sin\chi\cos\psi,\qquad
\psi'=\dot X=\sin X\cos Y=\cos\chi\sin\psi .
$$

Controls are translated or interchanged without changing their pointwise Euclidean norm. Thus the statement reduces to the displayed local system.

Choose $\eta=(1-\lambda)/2$. By Taylor's theorem and after fixing an initial $0<\delta_0<\pi/4$, there is an absolute constant $C_0>0$ such that, for $0\le s,u\le\delta_0$,

$$
|\sin s\sin u-su|\le \frac{C_0}{2}(s^2+u^2)su,\qquad
|1-\cos s|\le C_0s^2,\qquad
1-C_0s^2\le\frac{\sin s}{s}\le1\quad(s>0).
\tag{T}
$$

We shrink $\delta_0$ finitely many times below; each shrinkage preserves (T), and the final positive value depends at most on this absolute $C_0$. The constant $\eta$ depends only on $\lambda$. Let $\delta,\epsilon,K$ satisfy the hypotheses and put

$$
w:=K\epsilon,\qquad B:=K+1.
$$

Then $0\le w\le\lambda\delta$, $\epsilon<\eta\delta<\delta/2$, $B\ge1$, and

$$
B\epsilon=w+\epsilon\le\lambda\delta+\epsilon<(\lambda+\eta)\delta
=\frac{1+\lambda}{2}\delta<\delta. \tag{A}
$$

Hence all logarithms in the statement have arguments larger than $1$.

Let $\mathcal T_{\sigma,\tau}$ be the set of positive numbers appearing inside the infimum defining $T^{\mathrm{nl}}_{\sigma,\tau}(\epsilon,\delta,K)$. For fixed $T>0$, set

$$
r=\sigma\chi,\quad y=\tau\psi,\quad b=\sigma a_\chi,\quad c=\tau a_\psi.
$$

Because $\sigma^2=\tau^2=1$, $\sin(\sigma r)=\sigma\sin r$, and $\sin(\tau y)=\tau\sin y$, this becomes

$$
r'=-\sin r\cos y+\epsilon b,\qquad y'=\cos r\sin y+\epsilon c,\qquad b^2+c^2\le1.
$$

The transformation preserves the interval $[0,T]$, the terminal scalar $T$, absolute continuity, measurability, and the pointwise control bound. It maps $R_{\sigma,\tau}^{\delta}$ onto $R^\delta_{+,+}$, $S_{\sigma,\tau}^{\delta,K}$ onto $\{r=\delta,\ 0\le y\le w\}$, and $U_{\sigma,\tau}^{\delta,K}$ onto $\{0\le r\le w,\ y=\delta\}$. Its inverse is

$$
(\chi,\psi,a_\chi,a_\psi)=(\sigma r,\tau y,\sigma b,\tau c).
$$

Consequently $\mathcal T_{\sigma,\tau}=\mathcal T_{+,+}$. Write

$$
\mathcal T:=\mathcal T_{+,+},\qquad T^{\mathrm{nl}}_*:=\inf\mathcal T,
$$

where $\inf\emptyset=+\infty$.

For the lower bound, choose an arbitrary $T\in\mathcal T$, with realizing control $(b,c)$ and path $(r,y)$. In the reduced quadrant $0\le r,y\le\delta<\pi/2$; hence $\cos r\le1$, $\sin y\le y$, and $c\le1$. Therefore

$$
y'=\cos r\sin y+\epsilon c\le y+\epsilon
\quad\text{a.e.}
$$

Since $y$ is absolutely continuous and $y+\epsilon>0$,

$$
\frac{d}{dt}\bigl((y+\epsilon)e^{-t}\bigr)
=e^{-t}\bigl(\cos r\sin y+\epsilon c-y-\epsilon\bigr)\le0
\quad\text{a.e.}
$$

Using $y(0)\le w=K\epsilon$ and $y(T)=\delta$, integration over $[0,T]$ yields

$$
(\delta+\epsilon)e^{-T}\le y(0)+\epsilon\le(K+1)\epsilon=B\epsilon.
$$

Thus every $T\in\mathcal T$ satisfies

$$
T\ge\log\frac{\delta+\epsilon}{B\epsilon}. \tag{L}
$$

If $\mathcal T=\emptyset$, then $T^{\mathrm{nl}}_*=+\infty$ and (L) holds for its infimum as well; otherwise (L) persists after taking the infimum over all $T\in\mathcal T$. This is the required explicit passage from arbitrary admissible terminal times to the defined extended infimum.

For the upper bound, construct a specific admissible pair. Let $(R,Z)$ solve the smooth autonomous initial-value problem

$$
R'=-\sin R\cos Z,\qquad Z'=\cos R\sin Z+\epsilon,\qquad (R(0),Z(0))=(\delta,w),
$$

on its maximal positive-time interval. The vector field and all its derivatives are bounded on $\mathbb R^2$, so the solution exists for every $t\ge0$. Since $w\le\lambda\delta<\delta$, define $\mathcal I$ to be the maximal initial interval on which

$$
0<R\le\delta,\qquad 0\le Z<\delta.
$$

On $\mathcal I$, $R'=-\sin R\cos Z$ obeys $-R\le R'\le0$, so $R(t)\ge\delta e^{-t}>0$; also $Z'\ge\epsilon>0$. Thus $\mathcal I$ cannot end by $R$ reaching $0$ or by $R$ exceeding $\delta$. Because $Z(t)\ge w+\epsilon t$, $\mathcal I$ cannot continue past $(\delta-w)/\epsilon$ without $Z$ reaching $\delta$. Let $t_\delta$ be the first positive time at which $Z(t_\delta)=\delta$. Then $0<t_\delta\le(\delta-w)/\epsilon$, $R(t_\delta)>0$, and $R(t_\delta)<\delta$ because $R'<0$ while $0<R$ and $0\le Z<\delta$. The continuous function $R-Z$ is positive at $t=0$, since $\delta-w>0$, and negative at $t=t_\delta$. Let $\Theta\in(0,t_\delta)$ be its first zero and put

$$
q:=R(\Theta)=Z(\Theta).
$$

Then $0<q<\delta$, and for $0\le t\le\Theta$,

$$
0\le Z(t)\le R(t)\le\delta. \tag{B}
$$

During the first phase,

$$
J(t):=\sin R(t)\sin Z(t)+\epsilon R(t)
$$

is constant. Indeed, differentiating and substituting both phase-A equations gives

$$
J'=\cos R\,R'\sin Z+\sin R\cos Z\,Z'+\epsilon R'=0.
$$

At $t=0$ and $t=\Theta$, respectively,

$$
\sin^2q+\epsilon q=\sin\delta\,\sin w+\epsilon\delta. \tag{1}
$$

Define $(\rho,\upsilon):[0,2\Theta]\to\mathbb R^2$ and $(u,v):[0,2\Theta]\to\mathbb R^2$ by

$$
(\rho(t),\upsilon(t))=
\begin{cases}
(R(t),Z(t)),&0\le t\le\Theta,\\
(Z(2\Theta-t),R(2\Theta-t)),&\Theta\le t\le2\Theta,
\end{cases}
$$


$$
(u(t),v(t))=
\begin{cases}
(0,1),&0<t<\Theta,\\
(-1,0),&\Theta<t<2\Theta,
\end{cases}
$$

with arbitrary values at $t=\Theta$. The two path pieces agree at $(q,q)$, so $(\rho,\upsilon)$ is absolutely continuous; the control is measurable and has norm at most $1$ almost everywhere. On $[0,\Theta]$, the ODE follows from the phase-A equations and $(u,v)=(0,1)$. On $[\Theta,2\Theta]$, with $s=2\Theta-t$,

$$
\rho'=-Z'(s)=-\cos R(s)\sin Z(s)-\epsilon
=-\sin\rho\cos\upsilon-\epsilon,
$$


$$
\upsilon'=-R'(s)=\sin R(s)\cos Z(s)
=\cos\rho\sin\upsilon,
$$

so the required ODE holds with $(u,v)=(-1,0)$. By (B), the whole path lies in $0\le\rho,\upsilon\le\delta$. Its exact endpoints are

$$
(\rho(0),\upsilon(0))=(\delta,w),\quad
(\rho(\Theta),\upsilon(\Theta))=(q,q),\quad
(\rho(2\Theta),\upsilon(2\Theta))=(w,\delta).
$$

Therefore $2\Theta\in\mathcal T$ and $T^{\mathrm{nl}}_*\le2\Theta$. Applying the inverse of the sign reduction gives, for every sign pair, an admissible terminal time $2\Theta$ with realizing endpoints

$$
(\sigma\delta,\tau w)\longmapsto(\sigma q,\tau q)\longmapsto(\sigma w,\tau\delta).
\tag{C}
$$

Thus all $\mathcal T_{\sigma,\tau}$ are nonempty, all $T^{\mathrm{nl}}_{\sigma,\tau}$ are finite and equal, and it remains only to estimate $2\Theta$.

Let

$$
G(s):=s^2+\epsilon s\qquad(s\ge0).
$$

The function $G$ is continuous and strictly increasing from $G(0)=0$ to $+\infty$. Let $q_L>0$ be the unique solution of

$$
G(q_L)=\epsilon\delta B=\delta(w+\epsilon), \tag{2}
$$

and put $T_L:=\log(\delta/q_L)$. Since $B\ge1$ and $\epsilon<\delta/2$,

$$
G(\epsilon)=2\epsilon^2<\epsilon\delta\le\epsilon\delta B=G(q_L),
$$

so $q_L>\epsilon$, and hence

$$
G(q_L)\le2q_L^2. \tag{3}
$$

Also, because $w\le\lambda\delta<\delta$,

$$
G(q_L)=\delta(w+\epsilon)<\delta(\delta+\epsilon)=G(\delta),
$$

so $q_L<\delta$ and $T_L>0$.

We compare $q$ with $q_L$. Since $0\le w\le\delta$ and $0<q<\delta$, (T) gives

$$
|\sin\delta\,\sin w-\delta w|
\le\frac{C_0}{2}(\delta^2+w^2)\delta w
\le C_0\delta^2\,\delta w
\le C_0\delta^2G(q_L),
$$

and

$$
|\sin^2q-q^2|
\le\frac{C_0}{2}(2q^2)q^2
=C_0q^4
\le C_0\delta^2G(q).
$$

Equation (1) therefore becomes

$$
G(q)+E_q=G(q_L)+E_L,\qquad
|E_q|\le C_0\delta^2G(q),\
|E_L|\le C_0\delta^2G(q_L). \tag{4}
$$

Shrink $\delta_0$ so that $C_0\delta_0^2\le1/4$. From (4),

$$
G(q)\le G(q_L)(1+C_0\delta^2)+C_0\delta^2G(q),
$$

hence $G(q)\le4G(q_L)$. Returning to (4),

$$
|G(q)-G(q_L)|\le|E_q|+|E_L|
\le5C_0\delta^2G(q_L)
=:C_1\delta^2G(q_L). \tag{5}
$$

Since

$$
G(q)-G(q_L)=(q-q_L)(q+q_L+\epsilon)
$$

and $q+q_L+\epsilon\ge q_L$, inequalities (3) and (5) give

$$
|q-q_L|
\le C_1\delta^2\frac{G(q_L)}{q_L}
\le2C_1\delta^2q_L. \tag{6}
$$

After shrinking $\delta_0$ further so that $2C_1\delta_0^2\le1/2$, we have $q/q_L\in[1/2,3/2]$. The logarithm has Lipschitz constant $2$ on that interval, so (6) yields

$$
\left|\log\frac{q_L}{q}\right|
=\left|\log\frac{q}{q_L}\right|
\le4C_1\delta^2. \tag{7}
$$

On $[0,\Theta]$, (B) gives $0\le Z\le R$ and $R>0$. Thus

$$
\frac{d}{dt}\log R=-\frac{\sin R}{R}\cos Z=-1+E(t),
$$

where

$$
E(t):=1-\frac{\sin R}{R}\cos Z
=\left(1-\frac{\sin R}{R}\right)
+\frac{\sin R}{R}(1-\cos Z).
$$

By (T) and $\delta_0<\pi/4$,

$$
0\le E(t)\le C_0R(t)^2+C_0Z(t)^2\le2C_0R(t)^2. \tag{8}
$$

After shrinking $\delta_0$ so that $(1-C_0\delta_0^2)^2\ge1/2$, we have $\sin R/R\ge1-C_0R^2$ and $\cos Z\ge1-C_0Z^2$, hence

$$
R'=-\sin R\cos Z\le-\frac12R.
$$

Consequently $R(t)\le\delta e^{-t/2}$ and

$$
\int_0^\Theta R(t)^2\,dt\le\delta^2.
$$

Set $I_E:=\int_0^\Theta E(t)\,dt$. By (8),

$$
0\le I_E\le2C_0\delta^2.
$$

Integrating $(\log R)'=-1+E$ on $[0,\Theta]$ gives

$$
\Theta=\log\frac{\delta}{q}+I_E.
$$

Together with (7),

$$
|\Theta-T_L|
\le\left|\log\frac{q_L}{q}\right|+I_E
\le(4C_1+2C_0)\delta^2
=:C_2\delta^2. \tag{9}
$$

Finally put $Q:=\delta/q_L$ and $\alpha:=\delta/\epsilon$. Dividing (2) by $\epsilon\delta$ and substituting $q_L=\delta/Q$ gives

$$
\frac{\alpha}{Q^2}+\frac1Q=B,\qquad\text{equivalently}\qquad
BQ^2-Q-\alpha=0. \tag{10}
$$

The positive root is

$$
Q=\frac{1+\sqrt{1+4B\alpha}}{2B}.
$$

Since $\sqrt{1+4B\alpha}\le1+2\sqrt{B\alpha}$,

$$
Q\le\frac1B+\sqrt{\frac{\alpha}{B}}
\le2\sqrt{\frac{\alpha}{B}}. \tag{11}
$$

The last inequality uses $B\alpha>1$, which follows from $B\epsilon<\delta$ in (A). From (10),

$$
Q^2=\frac{\delta}{B\epsilon}\left(1+\frac{Q}{\alpha}\right).
$$

Therefore

$$
2T_L=2\log Q
=
\log\frac{\delta}{B\epsilon}
+
\log\left(1+\frac{Q}{\alpha}\right).
$$

Using $\log(1+s)\le s$ and (11),

$$
2T_L
\le
\log\frac{\delta}{B\epsilon}
+
\frac{2\sqrt{\alpha/B}}{\alpha}
=
\log\frac{\delta}{B\epsilon}
+
2\sqrt{\frac{\epsilon}{B\delta}}. \tag{12}
$$

Combining (9) and (12),

$$
2\Theta
\le
\log\frac{\delta}{B\epsilon}
+
2C_2\delta^2
+
2\sqrt{\frac{\epsilon}{B\delta}}.
$$

Since $2\Theta\in\mathcal T$, the defined infimum satisfies

$$
T^{\mathrm{nl}}_*
\le2\Theta
\le
\log\frac{\delta}{B\epsilon}
+
C\left(\delta^2+\sqrt{\frac{\epsilon}{B\delta}}\right)
$$

with $C:=2C_2+2$. By (C) and the equality of all admissible-time sets, the same estimate holds for every $T^{\mathrm{nl}}_{\sigma,\tau}$.

The lower bound (L) was proved for every $T\in\mathcal T$ and then passed to the infimum; the sign reduction transfers it to every sign pair. By (A),

$$
\log\frac{\delta+\epsilon}{B\epsilon}
=
\log\frac{\delta}{B\epsilon}
+\log\left(1+\frac{\epsilon}{\delta}\right)
\ge\log\frac{\delta}{B\epsilon}.
$$

Thus, with the same $C$,

$$
0\le
T^{\mathrm{nl}}_{\sigma,\tau}(\epsilon,\delta,K)
-
\log\frac{\delta}{B\epsilon}
\le
C\left(\delta^2+\sqrt{\frac{\epsilon}{B\delta}}\right). \tag{13}
$$

This finite-parameter inequality holds for every admissible triple and has a constant depending only on the already fixed constants, hence only on $\lambda$. It is exactly the asserted uniform asymptotic in the displayed $O_\lambda$ notation. It includes every fixed $K$. If $c/\delta\le K\le M/\delta$ for fixed $0<c\le M<\infty$ and $\epsilon/\delta^2\to0$, then $K\epsilon\le \frac{M\epsilon}{\delta}\le\lambda\delta$ and $\epsilon<\eta\delta$ for all sufficiently small $\delta$, so such families are admissible. Moreover $B\delta\ge c$ for them, and the right-hand side of (13) tends to zero. This completes the proof.

<!-- hyra:end-body -->
