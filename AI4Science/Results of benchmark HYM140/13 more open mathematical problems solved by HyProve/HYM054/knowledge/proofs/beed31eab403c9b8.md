# Verified proof

[Back to knowledge](../../KNOWLEDGE.md#fact-beed31eab403c9b8)

<!-- hyra:body -->
Proof. The statement explicitly assumes $N\ge1$ and $m\ge1$. Choose $d\in\mathbb C\setminus\{0\}$ with $d^m=c$, possible because $m$ is positive. For each $k$, choose $\ell_k\in\mathbb C$ with $e^{\ell_k}=-a_k$, possible because $|a_k|\ge1$, and define

$$
L_k(z)=\ell_k+\int_0^1\frac{z}{tz-a_k}\,dt\qquad(z\in\mathbb D).
$$

For $z\in\mathbb D$ the denominator is nonzero because $|tz|<1\le|a_k|$. By active predecessor $27e55a11f8532ea3$, $e^{L_k(z)}=z-a_k$ on $\mathbb D$, and the fixed branch $f$ has the form

$$
f(z)=\omega d\exp\!\left(\sum_{k=1}^Ns_kL_k(z)\right)
$$

for some $\omega$ with $\omega^m=1$. The same predecessor gives the radial boundary function

$$
F(\zeta)=\lim_{r\uparrow1}f(r\zeta),
$$

its continuity, its modulus formula, and the attainment and branch-independence of $\|f\|_{\mathbb T}$. We shall prove the corresponding assertions for $G(\zeta)=\lim_{r\uparrow1}f'(r\zeta)$. The functions $F$ and $G$ are defined from the fixed $f$; the choices $d,\ell_k,L_k$ are only computational devices.

For $z\in\mathbb D$, differentiating $e^{L_k(z)}=z-a_k$ gives $L_k'(z)=1/(z-a_k)$, hence

$$
f'(z)=f(z)A(z),\qquad A(z)=\sum_{k=1}^N\frac{s_k}{z-a_k},
$$

and

$$
|f(z)|=|d|\prod_{k=1}^N|z-a_k|^{s_k}.
$$

We first bound $f'$. Let $B=\{a_k:|a_k|=1\}$. For each $b\in B$, set $I_b=\{k:a_k=b\}$ and $J_b=\{k:a_k\ne b\}$. Choose $\varepsilon_b\in(0,1)$ as follows: if $J_b\ne\varnothing$, choose

$$
2\varepsilon_b<\min_{k\in J_b}|b-a_k|;
$$

if $J_b=\varnothing$, choose any $\varepsilon_b\in(0,1)$, say $\varepsilon_b=1/2$. For $z\in U_b:=\mathbb D\cap\{|z-b|<\varepsilon_b\}$, put $S_b=\sum_{k\in I_b}s_k\ge1$ and

$$
A_0(z)=\sum_{k\in J_b}\frac{s_k}{z-a_k}.
$$

Then

$$
A(z)=\frac{S_b}{z-b}+A_0(z),
\qquad
|f(z)|=|d|\,|z-b|^{S_b}\prod_{k\in J_b}|z-a_k|^{s_k}.
$$

If $k\in J_b$, then $|z-a_k|\ge|b-a_k|-|z-b|>\varepsilon_b$. With

$$
C_b=|d|\prod_{k\in J_b}(1+|a_k|)^{s_k},\qquad
C_b'=\sum_{k\in J_b}\frac{s_k}{\varepsilon_b},
$$

we have $|A_0(z)|\le C_b'$ and $|f(z)|\le C_b|z-b|^{S_b}$. Therefore

$$
|f'(z)|
\le C_b\left(S_b|z-b|^{S_b-1}+C_b'|z-b|^{S_b}\right)
\le C_b(S_b+C_b')
$$

on $U_b$, since $0<|z-b|<1$ and $S_b\ge1$.

Let

$$
K=\overline{\mathbb D}\setminus\bigcup_{b\in B}\{|z-b|<\varepsilon_b\},
$$

where the union is empty if $B=\varnothing$. This compact set contains no $a_k$: exterior roots are outside $\overline{\mathbb D}$, and every boundary root is removed by its own neighborhood. Hence $A$ is bounded on $K$. The product formula for $|f|$ is bounded on $\mathbb D$ by

$$
M_f=|d|\prod_{k=1}^N(1+|a_k|)^{s_k}.
$$

Thus $f'=fA$ is bounded on $\mathbb D\setminus\bigcup_{b\in B}U_b$. Combining this with the finitely many local estimates gives $f'\in H^\infty(\mathbb D)$.

Next we prove that $G$ exists at every boundary point. For later use, whenever $\zeta\in\mathbb T$ and $a_k\ne\zeta$, define

$$
\Lambda_k(\zeta)=\ell_k+\int_0^1\frac{\zeta}{t\zeta-a_k}\,dt.
$$

The denominator is nonzero on $[0,1]$: if $t\zeta=a_k$, then $|a_k|=t\le1$, hence $|a_k|=1$, $t=1$, and $a_k=\zeta$, a contradiction. If $\zeta\notin B$, then every $a_k\ne\zeta$. Letting $r\uparrow1$ in $f'(r\zeta)=f(r\zeta)A(r\zeta)$ and using the already known limit $F(\zeta)$ gives

$$
G(\zeta)=F(\zeta)A(\zeta).
$$

Now fix $b\in B$. For $k\in J_b$, the denominators $trb-a_k$ do not vanish for $(t,r)\in[0,1]^2$; otherwise $|a_k|=tr\le1$, forcing $tr=1$ and then $a_k=b$, contradiction. By compactness they have a positive lower bound. Dominated convergence in the integral defining $L_k(rb)$ therefore gives

$$
L_k(rb)\to \Lambda_k(b)\qquad(r\uparrow1,\ k\in J_b).
$$

For $k\in I_b$, $a_k=b$, and a direct calculation gives

$$
L_k(rb)=\ell_k+\int_0^1\frac{r}{tr-1}\,dt
=\ell_k+\log(1-r),
$$

where $\log(1-r)$ is the real logarithm. Hence

$$
\exp(s_kL_k(rb))=\exp(s_k\ell_k)(1-r)^{s_k}.
$$

Define

$$
Q_b(r)=\prod_{k\in J_b}\exp(s_kL_k(rb))
       \prod_{k\in I_b}\exp(s_k\ell_k).
$$

Then

$$
Q_b(r)\to Q_b^*
:=\prod_{k\in J_b}\exp(s_k\Lambda_k(b))
  \prod_{k\in I_b}\exp(s_k\ell_k)
$$

and

$$
f(rb)=\omega d\,Q_b(r)(1-r)^{S_b}.
$$

Also

$$
A_0(rb)=\sum_{k\in J_b}\frac{s_k}{rb-a_k}
$$

remains bounded as $r\uparrow1$. Since $rb-b=(r-1)b=-b(1-r)$,

$$
f'(rb)
=\omega d\,Q_b(r)(1-r)^{S_b}
 \left(-\frac{S_b}{b(1-r)}+A_0(rb)\right)
$$


$$
=\omega d\,Q_b(r)
 \left(-\frac{S_b}{b}(1-r)^{S_b-1}
       +(1-r)^{S_b}A_0(rb)\right).
$$

If $S_b>1$, both terms tend to $0$, so $G(b)=0$. If $S_b=1$, then $I_b$ must be a singleton $\{j\}$ and $s_j=1$, because every $s_k\ge1$. Let

$$
H_b^*=\prod_{k\in J_b}\exp(s_k\Lambda_k(b)).
$$

Then $Q_b^*=H_b^*\exp(\ell_j)=H_b^*(-b)$, so the last displayed formula gives

$$
G(b)=\omega d\left(-\frac{Q_b^*}{b}\right)=\omega dH_b^*.
$$

Thus $G$ exists everywhere on $\mathbb T$.

We now prove continuity of $G$. On $\mathbb T\setminus B$, we have $G=FA$; both $F$ and $A$ are continuous there, so $G$ is continuous there.

Fix $b\in B$. Choose a small arc about $b$ on which $|\eta-b|<\varepsilon_b$ and, for each $k\in J_b$, $|\eta-b|$ is also smaller than half the positive distance from $a_k$ to the segment $\{tb:0\le t\le1\}$. This is possible because $J_b$ is finite; if $J_b=\varnothing$, the second requirement is void. On this arc, $A_0(\eta)=\sum_{k\in J_b}s_k/(\eta-a_k)$ is bounded, and dominated convergence in the integral formula for $\Lambda_k$ gives

$$
\Lambda_k(\eta)\to\Lambda_k(b)
\qquad(\eta\to b,\ k\in J_b).
$$

If $S_b>1$, then, for $\eta\ne b$ on the arc,

$$
G(\eta)=F(\eta)\left(\frac{S_b}{\eta-b}+A_0(\eta)\right).
$$

Using the modulus formula for $F$, the outside product is bounded by $C_b$, so

$$
|G(\eta)|
\le C_b\left(S_b|\eta-b|^{S_b-1}+C_b'|\eta-b|^{S_b}\right)\to0=G(b).
$$

If $S_b=1$, write again $I_b=\{j\}$, $s_j=1$, and

$$
H(\eta)=\prod_{k\in J_b}\exp(s_k\Lambda_k(\eta)).
$$

Then $H(\eta)\to H_b^*$. For $\eta\ne b$ on the arc, $e^{\Lambda_j(\eta)}=\eta-b$, because $e^{L_j(r\eta)}=r\eta-b$ and $r\uparrow1$. Hence

$$
F(\eta)=\omega d\,(\eta-b)H(\eta)
$$

and

$$
G(\eta)=F(\eta)\left(\frac1{\eta-b}+A_0(\eta)\right)
=\omega d\,H(\eta)\bigl(1+(\eta-b)A_0(\eta)\bigr).
$$

This tends to $\omega dH_b^*=G(b)$. Thus $G$ is continuous at every boundary root and hence on all of $\mathbb T$.

Since $\mathbb T$ is compact,

$$
\|f'\|_{\mathbb T}:=\sup_{\zeta\in\mathbb T}|G(\zeta)|
=\max_{\zeta\in\mathbb T}|G(\zeta)|<\infty.
$$

The active predecessor $27e55a11f8532ea3$ already gives

$$
\|f\|_{\mathbb T}:=\sup_{\zeta\in\mathbb T}|F(\zeta)|
=\max_{\zeta\in\mathbb T}|F(\zeta)|<\infty.
$$

Finally, the auxiliary choices were made only to compute the fixed radial limits $F$ and $G$, so the conclusions do not depend on them. By the same predecessor, any other branch has the form $\rho f$ with $\rho^m=1$; then $F$ and $G$ are both multiplied by $\rho$, and $|\rho|=1$, so both boundary norms are unchanged.
<!-- hyra:end-body -->
