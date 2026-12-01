# Verified proof

[Back to knowledge](../../KNOWLEDGE.md#fact-beeb2fb9b5aa6305)

<!-- hyra:body -->
Proof.  Throughout the proof, $T$ denotes rescaled time for $z'=V(z)+\epsilon a$.  If $z$ is a cycle of rescaled duration $T$ and displacement $D$, then $Y(t)=z(At)$ has unscaled displacement $D$ in time $T/A$, so repetition gives $h_A(e)\ge A\,p\cdot D/T$.  Thus $A^{-1}h_A(e)$ is an upper bound for the rescaled reward rate of every such cycle; the hypothesis supplies cycles approaching this upper bound.

Fix $A$ large and put $\delta=A^{-r}$.  Let $\mathrm{AxLoc}_{\rm mix}$ choose a cycle satisfying (S), (N), and clauses 1--5.  For this cycle set

$$
u_j^*:=\min\{u_j,v_j\},\qquad
\mu_j:=\frac{\delta(u_j^*+\epsilon)}{\epsilon},\qquad
\widetilde\Pi_\delta:=\Pi_\delta+K_{\rm sig}A^{-\gamma_{\rm sig}} .
\tag{1}
$$

We first prove a uniform turn estimate.  Since $\epsilon/\delta=A^{-(1-r)}\to0$ and $m_\delta=\cos\delta\,\sin\delta/\delta\to1$, for all sufficiently large $A$ we have $\epsilon<m_\delta\delta$.  If $T_j$ is same-sign, F031 gives

$$
\tau_j\ge \log\frac{\delta+\epsilon}{u_j^*+\epsilon}
=\log\frac{\delta(\delta+\epsilon)}{\epsilon}-\log\mu_j .
\tag{2}
$$

If $T_j$ is opposite-sign, F049 gives $\tau_j\ge F_{\epsilon,\delta}:=\int_0^\delta ds/(\epsilon+\sin s)$.  Since $\sin s\le s$ on $[0,\delta]$,

$$
F_{\epsilon,\delta}\ge\int_0^\delta\frac{ds}{\epsilon+s}
=\log\frac{\delta+\epsilon}{\epsilon}
\ge \log\frac{\delta+\epsilon}{u_j^*+\epsilon},
$$

so (2) also holds for opposite-sign turns.  Thus (2) holds for every $j$.

For an edge segment, use the F022 strip chart supplied by clause 3.  The sign convention was fixed before writing any ODE: $w=(\xi,\eta)$ satisfies the forward rescaled system and $\eta:\delta\to\pi-\delta$.  We record that the signed chart convention is reversible under F022.  Suppose first that a signed chart $w$ with isometry $g$ is given as in clause 3.  Define $q(t):=T_{1,0}w(e_j-t)$ and $h:=g^{-1}T_{-1,0}$.  Then $q$ is the canonical signed curve of F022(B), because F022 applies the time-reversal rule to the anti-commuting map $T_{1,0}$; its endpoints are $(\pi-\beta_j,\pi-\delta)$ and $(\pi+\alpha_j,\delta)$.  If $\sigma(g)=+1$, then the actual segment $z$ satisfies $z=g^{-1}w(t)=h q(e_j-t)$, and $\sigma(h)=-1$, so this is exactly an F022 transported copy of $q$.  If $\sigma(g)=-1$, then $z(t)=g^{-1}w(e_j-t)=h q(t)$, and $\sigma(h)=+1$, so this is again exactly an F022 transported copy of $q$.  Conversely, if $q$ is canonical and the actual segment is its F022 image by $h$, choose $g=T_{-1,0}h^{-1}$.  If $\sigma(h)=+1$, then $\sigma(g)=-1$ and the F022 rule gives $w(t)=T_{-1,0}q(e_j-t)$; if $\sigma(h)=-1$, then $\sigma(g)=+1$ and the same formula $w(t)=T_{-1,0}q(e_j-t)$ follows without further reversal.  In both cases $w$ is forward, $w(0)=(w_+,\delta)$, $w(e_j)=(-w_-,\pi-\delta)$, and the endpoint magnitudes are $\alpha_j=w_+$, $\beta_j=w_-$, with $\{\alpha_j,\beta_j\}=\{v_j,u_{j+1}\}$.  The same-side normalization is analogous with $g=h^{-1}$.  Therefore the display in clause 3 is compatible with F022 and uses the increasing-order alternative.

Set

$$
\Phi_\epsilon(s):=\int_0^s\frac{dy}{\epsilon+\sin y}.
$$

Since $w'=V(w)+\epsilon b$, the longitudinal equation is $\eta'=\cos\xi\sin\eta+\epsilon b_\eta$.  As $|\xi|<\pi/2$, $\cos\xi\le1$, and $b_\eta\le1$, we have $\eta'\le\sin\eta+\epsilon$, hence $d\Phi_\epsilon(\eta)/dt\le1$.  Integrating from $\eta(0)=\delta$ to $\eta(e_j)=\pi-\delta$ gives $e_j\ge I_{\epsilon,\delta}$.  Thus

$$
e_j\ge I_{\epsilon,\delta}\qquad(1\le j\le N).
\tag{3}
$$

Now use the graph rules.  Let $H$ and $V$ be the numbers of horizontal and vertical edges, and let $q_v$ be the number of signed vertical edges.  Cyclical alternation gives $N$ even and $H=V=N/2$.  Only signed vertical edges change the first cell coordinate, each by $\pm1$; hence

$$
a=|a|\le q_v\le V=\frac N2 .
$$

Reward saturation gives $a=N/2$, so equality holds throughout: every vertical edge is signed and each changes the first coordinate by $+e_1$.  Since the axes alternate, the vertical edge indices are either all odd or all even.

For a signed vertical edge $E_j$, condition (S) and the inequalities

$$
\mu_j\le\frac{\delta(v_j+\epsilon)}{\epsilon},\qquad
\mu_{j+1}\le\frac{\delta(u_{j+1}+\epsilon)}{\epsilon}
$$

give

$$
\mu_j+\mu_{j+1}
\le
\frac{\delta}{\epsilon}(v_j+u_{j+1}+2\epsilon)
\le
\widetilde\Pi_\delta .
\tag{4}
$$

If the vertical indices are odd, apply (4) to the disjoint pairs $(1,2),(3,4),\ldots,(N-1,N)$.  If they are even, apply it to $(2,3),(4,5),\ldots,(N,1)$, read cyclically.  In either case AM-GM yields

$$
\prod_{j=1}^N\mu_j\le\left(\frac{\widetilde\Pi_\delta}{2}\right)^N,
\qquad
-\sum_{j=1}^N\log\mu_j\ge -N\log\frac{\widetilde\Pi_\delta}{2}.
\tag{5}
$$

Summing (2) and (3) over $j$ and using (5),

$$
T=\sum_{j=1}^N(e_j+\tau_j)
\ge
N\left[
I_{\epsilon,\delta}
+\log\frac{\delta(\delta+\epsilon)}{\epsilon}
-\log\frac{\widetilde\Pi_\delta}{2}
\right].
\tag{6}
$$

Because $L=\log(1/\epsilon)$, the middle logarithm equals $L+\log(\delta(\delta+\epsilon))$.  We expand the remaining terms.  First,

$$
0\le L_\delta-I_{\epsilon,\delta}
=\int_\delta^{\pi-\delta}\frac{\epsilon\,dy}{\sin y(\epsilon+\sin y)}
\le\int_\delta^{\pi-\delta}\frac{\epsilon\,dy}{\sin^2y}
=2\epsilon\cot\delta
\le\frac{2\epsilon}{\delta}
=2A^{-(1-r)} .
\tag{7}
$$

Also

$$
L_\delta=-2\log\tan\frac\delta2
=2rL+2\log2+O(A^{-2r}),
\tag{8}
$$

by the Taylor expansion of $\tan x$ at $x=0$, and

$$
\log(\delta(\delta+\epsilon))
=-2rL+\log(1+\epsilon/\delta)
=-2rL+O(A^{-(1-r)}).
\tag{9}
$$

Finally,

$$
\Pi_\delta=\delta\left(\frac{\pi-2\delta}{\sin\delta}+2\right)
=\pi+O(\delta^2)=\pi+O(A^{-2r}),
\tag{10}
$$

so

$$
\widetilde\Pi_\delta=\pi+O(A^{-2r})+K_{\rm sig}A^{-\gamma_{\rm sig}}.
$$

Combining (6)--(10) gives a constant $K_1$, depending only on $r$ and $K_{\rm sig}$, such that

$$
T\ge N\left[
L+\log\frac8\pi-K_1A^{-\gamma_0}
\right]
=\frac N2\left[
2L+C_{\rm sq}-2K_1A^{-\gamma_0}
\right],
\tag{11}
$$

with $\gamma_0=\min\{2r,1-r,\gamma_{\rm sig}\}$.  Set $K_0=2K_1$.  Since $a=N/2$ and $p=e_1$, $p\cdot D=\pi N/2$, so

$$
T\ge\frac{p\cdot D}{\pi}
\left[2L+C_{\rm sq}-K_0A^{-\gamma_0}\right].
\tag{12}
$$

For $A$ so large that the bracket in (12) is positive and $A\ge A_{\rm loc}$, let $\kappa>0$ and choose a cycle from $\mathrm{AxLoc}_{\rm mix}$.  From (N) and (12),

$$
A^{-1}h_A(e)-\kappa
\le\frac{p\cdot D}{T}
\le\frac{\pi}{2L+C_{\rm sq}-K_0A^{-\gamma_0}}.
$$

Letting $\kappa\downarrow0$ gives

$$
h_A(e)\le\frac{A\pi}{2L+C_{\rm sq}-K_0A^{-\gamma_0}},
$$

hence

$$
B_A(e)=\frac{A\pi}{h_A(e)}-2L
\ge C_{\rm sq}-K_0A^{-\gamma_0}.
$$

This is exactly the one-sided axial hypothesis in F037 with a positive exponent.  F037 then yields constants $\beta>0$ and $K_{\rm final}<\infty$ such that the original PROBLEM.md estimate holds uniformly over $p\in S^1$ with common correction $C_{\rm sq}$.  The theorem follows.
<!-- hyra:end-body -->
