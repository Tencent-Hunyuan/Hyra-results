# Verified proof

[Back to knowledge](../../KNOWLEDGE.md#fact-edb7ff2f369a60ee)

<!-- hyra:body -->
Proof.  The active fact `261248f734e246f5` gives the affine-periodic representation

$$
G(x,t)=p\cdot x-R_t(Jx),\qquad J(x_1,x_2)=(\pi-x_1,-x_2),
$$

for the solution $v$ in the present statement.  It also records the periodicity $R_t(z+\ell)=R_t(z)$ for $\ell\in2\pi\mathbb Z^2$.  We prove convergence of $R_t/t$.

Set $M=A\sup_{\mathbb R^2}|V|+1$; this is finite.  Every admissible path has speed at most $M$, hence $|R_t(z)|\le Mt$.  Since $AV$ is globally Lipschitz, if $Y$ and $Y'$ are driven by the same control from $z$ and $z'$, then

$$
|Y(t)-Y'(t)|\le e^{A\|DV\|_\infty t}|z-z'|.
$$

Comparing the two rewards gives

$$
R_t(z)\le R_t(z')+(e^{A\|DV\|_\infty t}+1)|z-z'|,
$$

and the same inequality with $z,z'$ interchanged.  Thus $R_t$ is continuous.  By periodicity it attains its minimum and maximum on a fundamental square: write

$$
a_t=\min_{\mathbb R^2}R_t(z),\qquad b_t=\max_{\mathbb R^2}R_t(z).
$$

We shall use three elementary properties.

First, $R_t$ is Lipschitz in time with constant $M$.  If $s<t$, splitting an admissible path at time $s$ gives $R_t(z)\le R_s(z)+M(t-s)$.  Conversely, choose an $\varepsilon$-optimal path to time $s$ and extend it on $[s,t]$ with the constant control $\alpha=p$.  The extension is admissible and its reward rate is $p\cdot AV(Y)+1\ge -M$, so $R_t(z)\ge R_s(z)-\varepsilon-M(t-s)$.  Letting $\varepsilon\downarrow0$ proves the reverse inequality.

Second, $b_t$ is subadditive and $a_t$ is superadditive.  For $b_t$, split any path over $[0,t+s]$ at time $t$; the first reward is at most $b_t$ and the second at most $b_s$.  For $a_t$, fix $z$.  Choose a control on $[0,t]$ whose reward is at least $R_t(z)-\varepsilon$, hence at least $a_t-\varepsilon$, and then from its endpoint choose a control on $[t,t+s]$ whose reward is at least $a_s-\varepsilon$.  This gives $R_{t+s}(z)\ge a_t+a_s-2\varepsilon$; take the infimum over $z$ and then let $\varepsilon\downarrow0$.

Third, the spread $b_t-a_t$ is bounded uniformly in $t$.  For this we prove a uniform controllability statement on the torus.  Let

$$
H(x_1,x_2)=\sin x_1\sin x_2,\qquad V=(-\partial_{x_2}H,\partial_{x_1}H),
$$

so $|V|=|\nabla H|$.  Choose $\rho\in(0,\pi/8)$ so small that $|AV(x)|\le1/2$ whenever $x$ is within distance $\rho$ of one of the critical points of $H$; this is possible because the critical set is finite modulo periods and $V=0$ there.

Starting from any point of a fundamental square, we first reach a saddle in uniformly bounded time.  If the starting point is a centre ($\nabla H=0$, $|H|=1$), move in a straight line with speed $1/2$ for time $2\rho$.  Along that line $|\alpha|=|\dot x-AV(x)|\le1$, and the endpoint is not critical.  If now $H\neq0$, use the feedback

$$
\alpha=-\operatorname{sgn}(H)\frac{\nabla H}{|\nabla H|}.
$$

For $K=|H|\in(0,1]$ one has $\dot K=-|\nabla H|$.  Writing $u=\sin^2x_1$, $v=\sin^2x_2$, $K=\sqrt{uv}$,

$$
|\nabla H|^2=u+v-2uv
=2K(1-K)+(\sqrt u-\sqrt v)^2
\ge 2K(1-K).
$$

Therefore, with $\theta=\arcsin\sqrt K$,

$$
\dot\theta=\frac{\dot K}{2\sqrt{K(1-K)}}\le-\frac1{\sqrt2}
$$

as long as $K>0$.  Hence $H=0$ is reached in time at most $\pi/\sqrt2$.  If the first point with $H=0$ is not a saddle, it lies on a vertical side $x_1=m\pi$ or a horizontal side $x_2=n\pi$.  On such a separatrix segment between two adjacent saddles, $V$ is tangent and points to one of the two endpoints.  Taking $\alpha=V/|V|$ makes the scalar velocity toward that endpoint have magnitude $A|V|+1\ge1$, so an endpoint is reached in time at most $\pi$.

Thus every point of the torus reaches some saddle in time at most $2\rho+\pi/\sqrt2+\pi$.  On the torus denote the four saddles by

$$
A=(0,0),\quad B=(0,\pi),\quad C=(\pi,0),\quad D=(\pi,\pi).
$$

The drift orientations give directed edges $A\to B$, $B\to D$, $D\to C$, $C\to A$: for example, on $x_1=0$, $V=(0,\sin x_2)$ points to $B$ on both intervening arcs; on $x_2=\pi$, $V=(\sin x_1,0)$ points to $D$; on $x_1=\pi$, $V=(0,-\sin x_2)$ points to $C$; and on $x_2=0$, $V=(-\sin x_1,0)$ points to $A$.  Choosing the unit control in the same direction makes each segment traversal take at most $\pi$.  Hence every point reaches the torus point $A$, up to a lattice translate of its lift, in time at most

$$
T_1=2\rho+\frac{\pi}{\sqrt2}+4\pi.
$$

We now show that any two starting points on the torus can be connected in uniformly bounded time, again up to a lattice translate of the terminal lift.  Let $z,z'\in\mathbb R^2$.  By the preceding paragraph and translation periodicity, choose a time $\sigma_1\le T_1$ and an admissible path from $z$ to $A+\ell_1$ for some $\ell_1\in2\pi\mathbb Z^2$.  Traverse the directed cycle translated by $\ell_1$ from $A+\ell_1$ to $C+\ell_1$ in time at most $3\pi$.  Apply the preceding paragraph to $w=Jz'$: choose $\sigma_2\le T_1$ and a path $Y$ from $w$ to $A+\ell_2$.  Since $V(Jx)=V(x)$ and $DJ=-I$, the curve $Z(s)=JY(\sigma_2-s)$ is admissible and runs from $J(A+\ell_2)=C-\ell_2$ to $Jw=z'$.  Translating it by $\ell_1+\ell_2$ gives an admissible path from $C+\ell_1$ to $z'+\ell_1+\ell_2$.  Concatenation therefore gives, for some $\ell\in2\pi\mathbb Z^2$, an admissible path from $z$ to $z'+\ell$ of duration at most

$$
T_*=\sigma_1+\sigma_2+3\pi\le 2T_1+3\pi.
$$

The same construction with $z,z'$ interchanged gives the reverse connection.

Fix such a connection from $z$ to $z'+\ell$, of duration $\sigma\le T_*$, and denote its reward by

$$
r=p\cdot(z'+\ell-z).
$$

Because every admissible path has speed at most $M$, $|r|\le M\sigma\le MT_*$.  Concatenating this fixed initial piece with an $\varepsilon$-optimal path of length $t$ starting at $z'+\ell$ gives

$$
R_{t+\sigma}(z)\ge r+R_t(z'+\ell)-\varepsilon
=r+R_t(z')-\varepsilon.
$$

Using the time Lipschitz estimate,

$$
R_t(z)\ge R_{t+\sigma}(z)-M\sigma
\ge R_t(z')-2M\sigma-\varepsilon
\ge R_t(z')-2MT_*-\varepsilon.
$$

Letting $\varepsilon\downarrow0$ and then reversing $z,z'$ yields

$$
|R_t(z)-R_t(z')|\le 2MT_*\qquad(t\ge0,\ z,z'\in\mathbb R^2).
$$

In particular

$$
b_t-a_t\le B:=2MT_*.
$$

We now apply Fekete's lemma.  The subadditivity of $b_t$ gives convergence of $b_n/n$ along integers to $\lambda=\inf_{n\ge1}b_n/n$.  Time Lipschitz continuity gives the same limit for $b_t/t$ as $t\to\infty$: if $n\le t<n+1$, then $b_t\le b_n+M$ and $b_t\ge b_{n+1}-M$.  Similarly, superadditivity of $a_t$ and time Lipschitz continuity give convergence of $a_t/t$ to $\mu=\sup_{n\ge1}a_n/n$.  Since $a_t\le b_t$, $\mu\le\lambda$, while $b_t-a_t\le B$ gives

$$
0\le \lambda-\mu=\lim_{t\to\infty}\frac{b_t-a_t}{t}\le\lim_{t\to\infty}\frac Bt=0.
$$

Thus $\lambda=\mu$.  For every $t>0$, subadditivity gives $\lambda\le b_t/t$ (apply $b_{nt}\le nb_t$ and let $n\to\infty$), and superadditivity gives $a_t/t\le\lambda$.  Hence for all $z$,

$$
\frac{a_t}{t}\le\frac{R_t(z)}{t}\le\frac{b_t}{t}.
$$

Both bounding functions tend to the same number $\lambda$, so $R_t(z)/t\to\lambda$ uniformly in $z$.

Finally, by the representation from the predecessor,

$$
-\frac{G(x,t)}{t}
=
-\frac{p\cdot x}{t}+\frac{R_t(Jx)}{t}.
$$

The first term tends to $0$, and the second tends to $\lambda$ by the uniform convergence just proved.  Therefore the reduced long-time limit exists for every $x$ and is independent of $x$, with common value $\lambda$.  This proves the statement.
<!-- hyra:end-body -->
