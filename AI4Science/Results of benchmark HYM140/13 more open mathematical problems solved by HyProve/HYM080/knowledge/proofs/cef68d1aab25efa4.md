# Verified proof

[Back to knowledge](../../KNOWLEDGE.md#fact-cef68d1aab25efa4)

<!-- hyra:body -->
Let $n=N-1$, and write a point as $(p,z)\in\mathbb R^n\times\mathbb R$. Fix the stated measurable finite locally bounded representative of $\gamma$, still denoted $\gamma$. By fact `e9a564eba8cc3c13`, the mild solution is unchanged if this representative is modified on a transverse null set; fact `45b090d863b0605d` supplies $u$, its strict vertical decrease, the $C^1$ level graphs $X_\lambda$, and the formula

$$
\partial_{p_i}X_\lambda(t,p)
=
\frac{\partial_{p_i}u(t,p,X_\lambda(t,p))}{-\partial_z u(t,p,X_\lambda(t,p))}.
\tag{1}
$$

For a fixed time $\tau>0$, set $\Lambda=\sup_{0\le s\le1}|f'(s)|$, $K=G_\tau^{(n)}$, and $g=G_\tau^{(1)}$, where $G_\tau^{(m)}(x)=(4\pi\tau)^{-m/2}e^{-|x|^2/(4\tau)}$. Put

$$
A_\lambda(p):=X_\lambda(\tau,p)-\gamma(p).
$$

We record three auxiliary estimates.

First, a global quasi-Lipschitz bound with a constant term. Choose $R_0$ such that the compact exceptional set lies in $B_{R_0-1}$ and $|\nabla\gamma|\le1$ on $\{|q|\ge R_0-1\}$. Since the chosen representative is locally bounded, $M_0:=\sup_{\overline B_{R_0}}|\gamma|<\infty$. If the segment $[p,q]$ avoids $\overline B_{R_0-1}$, the fundamental theorem of calculus gives $|\gamma(q)-\gamma(p)|\le|q-p|$. If it meets that ball, let $a,b$ be the first and last points of the segment in the ball; the exterior portions have total length at most $|p-q|$, and $|\gamma(a)-\gamma(b)|\le2M_0$. Hence

$$
|\gamma(q)-\gamma(p)|\le |q-p|+C,\qquad C:=2M_0,
\tag{2}
$$

for all $p,q$. Also, because $\gamma$ is $C^1$ outside a compact set and $\nabla\gamma(p)\to0$,

$$
\lim_{R\to\infty}\sup_{|p|\ge R,\ |q-p|\le1}|\gamma(q)-\gamma(p)|=0 .
\tag{3}
$$

Second, a lower bound for the vertical derivative. We use the following consequence of fact `8585ca3454ecfacd`: if $|c(t,x)|\le L$, $q_0\in L^\infty(\mathbb R^N)$, $q_0\ge0$, and $q(t)=S(t)q_0+\int_0^tS(t-s)c(s)q(s)\,ds$, then $q(t)\ge e^{-Lt}S(t)q_0$. Indeed, choose $M\ge0$ with $c+M\ge0$. For a zero-initial solution of $r_t=\Delta r+cr+h$ with $h\ge0$, the function $\widetilde r=e^{Mt}r$ solves the same equation with coefficient $c+M\ge0$ and source $e^{Mt}h\ge0$; its Picard iterates from zero are nonnegative and converge uniformly on each finite time interval by the factorial estimate, and uniqueness in `8585ca3454ecfacd` identifies the limit. Applying this to $q-e^{-Lt}S(t)q_0$, whose source is $(c+L)e^{-Lt}S(t)q_0\ge0$, proves the claim.

For $0<h<1$ define

$$
W_h(\tau,p,z)=\frac{u(\tau,p,z)-u(\tau,p,z+h)}{h}\ge0 .
$$

It is the mild solution of a linear equation with coefficient bounded by $\Lambda$ and initial datum

$$
W_h(0,q,r)=h^{-1}\mathbf 1_{\{\gamma(q)-h<r\le\gamma(q)\}}\in L^\infty(\mathbb R^N).
$$

The preceding comparison gives

$$
W_h(\tau,p,z)
\ge e^{-\Lambda\tau}
\int_{\mathbb R^n}K(p-q)\frac1h\int_{\gamma(q)-h}^{\gamma(q)}g(z-r)\,dr\,dq .
$$

Letting $h\downarrow0$, using $u(\tau,\cdot)\in C^1$ from `45b090d863b0605d` and dominated convergence by $\|g\|_\infty K(p-q)$, gives

$$
-\partial_z u(\tau,p,z)
\ge
e^{-\Lambda\tau}H_A(p),
\qquad
H_A(p):=\int_{\mathbb R^n}K(p-q)\,g\bigl(A+\gamma(p)-\gamma(q)\bigr)\,dq,
\quad A=z-\gamma(p).
\tag{4}
$$

Third, a fixed-time height bound for levels away from the endpoints. Let $Q(a)=\int_a^\infty g(s)\,ds$. By fact `4035d8b2639047c3`, applied to the ordered initial data $0\le u_0$,

$$
u(\tau,p,z)\le e^{\Lambda\tau}S(\tau)u_0(p,z).
\tag{5}
$$

For $A\in\mathbb R$,

$$
S(\tau)u_0(p,\gamma(p)+A)
=
\int_{\mathbb R^n}K(p-q)Q\bigl(A+\gamma(p)-\gamma(q)\bigr)\,dq .
$$

By (2), $A+\gamma(p)-\gamma(q)\ge A-C-|p-q|$. Hence, for $A>C$,

$$
S(\tau)u_0(p,\gamma(p)+A)
\le
\Psi(A):=\int_{\mathbb R^n}K(h)Q(A-C-|h|)\,dh .
$$

For $A>2C$,

$$
\Psi(A)\le Q\bigl((A-C)/2\bigr)+\int_{|h|>(A-C)/2}K(h)\,dh,
$$

so $\Psi(A)\to0$ as $A\to\infty$. Therefore, for every $\delta>0$ there is $A_\delta^+<\infty$ such that $e^{\Lambda\tau}\Psi(A_\delta^+)<\delta$. If $\lambda\ge\delta$, then $A_\lambda(p)\le A_\delta^+$ for every $p$: otherwise vertical monotonicity and (5) would give the contradiction

$$
\lambda
<
u(\tau,p,\gamma(p)+A_\delta^+)
\le e^{\Lambda\tau}S(\tau)u_0(p,\gamma(p)+A_\delta^+)
\le e^{\Lambda\tau}\Psi(A_\delta^+)
<\delta\le\lambda .
$$

For the lower side, define $\widehat f(s)=-f(1-s)$, $\widehat\gamma(p)=-\gamma(p)$, and $\widehat u(\tau,p,z)=1-u(\tau,p,-z)$. Reflection invariance of the heat semigroup and the mild formula, together with uniqueness in `45b090d863b0605d`, show that $\widehat u$ is the mild solution for $\widehat f$ and subgraph datum $\widehat\gamma$; the boundary discrepancy has $N$-dimensional measure zero. Its level graphs satisfy $\widehat X_\mu(\tau,p)=-X_{1-\mu}(\tau,p)$. Applying the already proved upper bound to $\widehat u$ with $\mu=1-\lambda\ge\delta$ gives another constant $A_\delta^-<\infty$ with $-A_\lambda(p)\le A_\delta^-$. Thus, with $B_\delta:=\max(A_\delta^+,A_\delta^-)$,

$$
\lambda\in[\delta,1-\delta]\quad\Longrightarrow\quad
|A_\lambda(p)|\le B_\delta\quad\text{for every }p\in\mathbb R^n.
\tag{6}
$$

We now prove the spatial tail at time $\tau$. Assume it is false. Then there are $\varepsilon>0$, points $p_m$ with $|p_m|\to\infty$, and levels $\lambda_m\in(0,1)$ such that

$$
|\nabla_pX_{\lambda_m}(\tau,p_m)|\ge\varepsilon .
\tag{7}
$$

Passing to a subsequence, one fixed component $i$ satisfies

$$
|\partial_{p_i}X_{\lambda_m}(\tau,p_m)|\ge\varepsilon/\sqrt n.
$$

Passing to a further subsequence, $\lambda_m\to\lambda_\infty\in[0,1]$.

If $\lambda_\infty=0$, fact `4da27bf28d6f7751` gives

$$
\lim_{\lambda\downarrow0}\sup_p|\nabla_pX_\lambda(\tau,p)|=0,
$$

contradicting (7). The case $\lambda_\infty=1$ is similarly excluded by the second assertion of `4da27bf28d6f7751`.

Thus $\lambda_\infty\in(0,1)$. Choose $\delta>0$ such that $\lambda_m\in[\delta,1-\delta]$ for all large $m$. By (6), $A_m:=A_{\lambda_m}(p_m)$ obeys $|A_m|\le B_\delta$. For large $m$, the ball $B_1(p_m)$ lies in the exterior region, and by (3) the oscillation of $\gamma$ on this ball is at most $1$. Hence

$$
\inf_m H_{A_m}(p_m)
\ge
\left(\int_{B_1(0)}K(h)\,dh\right)
\min_{|s|\le B_\delta+1}g(s)
=:c_\delta>0.
$$

Using (4) at $z_m=X_{\lambda_m}(\tau,p_m)$, we get

$$
-\partial_z u(\tau,p_m,z_m)\ge e^{-\Lambda\tau}c_\delta .
\tag{8}
$$

On the other hand, fact `d4766e80ce7e336a` gives

$$
\lim_{R\to\infty}\sup_{|p|\ge R,\ z\in\mathbb R}|\nabla_pu(\tau,p,z)|=0.
$$

In particular, $\partial_{p_i}u(\tau,p_m,z_m)\to0$. Formula (1) and (8) imply $\partial_{p_i}X_{\lambda_m}(\tau,p_m)\to0$, contradicting the fixed component lower bound. This proves

$$
\lim_{R\to\infty}\sup_{|p|\ge R,\ 0<\lambda<1}
|\nabla_pX_\lambda(\tau,p)|=0.
\tag{9}
$$

It remains to prove the global supremum bound at the fixed time $\tau$. By (9), choose $R<\infty$ such that

$$
\sup_{|p|\ge R,\ 0<\lambda<1}|\nabla_pX_\lambda(\tau,p)|\le1.
\tag{10}
$$

By fact `4da27bf28d6f7751`, choose $\delta\in(0,1/2)$ such that

$$
\sup_{p,\ 0<\lambda\le\delta}|\nabla_pX_\lambda(\tau,p)|\le1,
\qquad
\sup_{p,\ 1-\delta\le\lambda<1}|\nabla_pX_\lambda(\tau,p)|\le1.
\tag{11}
$$

For $\lambda\in[\delta,1-\delta]$, (6) gives $|X_\lambda(\tau,p)-\gamma(p)|\le B_\delta$. Since the chosen representative of $\gamma$ is locally bounded, $X_\lambda(\tau,p)$ remains in a fixed compact vertical interval when $|p|\le R$. By fact `64bfdd5d13685c42`, $u(\tau,\cdot)\in C^2(\mathbb R^N)$; by fact `45b090d863b0605d`, $\partial_zu(\tau,p,z)<0$. The implicit function theorem, applied at each $(p,\lambda)\in\overline B_R\times[\delta,1-\delta]$, and uniqueness of the level height show that $X_\lambda(\tau,p)$ and $\nabla_pX_\lambda(\tau,p)$ are continuous on that compact set. Consequently

$$
M:=\sup_{|p|\le R,\ \delta\le\lambda\le1-\delta}
|\nabla_pX_\lambda(\tau,p)|<\infty.
\tag{12}
$$

Combining (10), (11), and (12) gives

$$
\sup_{p\in\mathbb R^n,\ 0<\lambda<1}|\nabla_pX_\lambda(\tau,p)|
\le\max\{1,M\}<\infty.
$$

Since $\tau>0$ was arbitrary, both assertions hold for every fixed $t>0$.
<!-- hyra:end-body -->
