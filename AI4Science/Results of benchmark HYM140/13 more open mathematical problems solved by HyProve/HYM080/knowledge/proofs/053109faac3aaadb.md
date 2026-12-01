# Verified proof

[Back to knowledge](../../KNOWLEDGE.md#fact-053109faac3aaadb)

<!-- hyra:body -->
Let $\Lambda=\sup_{[0,1]}|f'|$ and fix $0<\tau<T<\infty$. Choose

$$
h=\frac1{2\max\{\Lambda,1\}},
$$

so $0<h<\infty$ and $\Lambda h\le1/2<1$. Partition $[\tau,T]$ into finitely many closed intervals $J_1,\dots,J_M$ of the form $J=[a,b]$ with $a<b\le a+h$. It suffices to prove the asserted limit with $[\tau,T]$ replaced by an arbitrary such interval $J=[a,b]$, because the supremum over a finite union is the maximum of the corresponding suprema.

Fix $i\in\{1,\dots,n\}$ and one interval $J=[a,b]$. Put

$$
A_R(J):=\sup_{\substack{a\le s\le b\\ |q|\ge R,\ \zeta\in\mathbb R}}
|\partial_iu(s,q,\zeta)|.
$$

This is finite by F028 (`64bfdd5d13685c42`). Since $A_R(J)$ decreases in $R$, its limit

$$
L(J):=\lim_{R\to\infty}A_R(J)
$$

exists. We prove $L(J)=0$.

Set $g_a=\partial_iu(a,\cdot,\cdot)$. By F036 (`d4766e80ce7e336a`) at the fixed time $a>0$,

$$
\lim_{R\to\infty}\sup_{|q|\ge R,\ \zeta\in\mathbb R}|g_a(q,\zeta)|=0,
\tag{1}
$$

and $g_a\in L^\infty(\mathbb R^N)$ by F028. Extend the heat semigroup by $S(0)=\mathrm{Id}$. We first show

$$
B_R(J):=\sup_{\substack{0\le r\le b-a\\ |p|\ge R,\ z\in\mathbb R}}
|S(r)g_a(p,z)|\longrightarrow0\qquad(R\to\infty).
\tag{2}
$$

Fix a positive integer $m$. For $R>m$, $r\in(0,b-a]$, $|p|\ge R$, split the heat convolution according as $|q|\ge m$ or $|q|<m$. The exterior part, including $r=0$, is bounded by $\sup_{|q|\ge m,\zeta}|g_a(q,\zeta)|$. The interior part is $0$ when $r=0$; when $r>0$, after integrating out the vertical variable it is bounded by

$$
\|g_a\|_\infty\int_{|q|<m}G_r^{(n)}(p-q)\,dq
\le
\|g_a\|_\infty\int_{|w|\ge R-m}G_r^{(n)}(w)\,dw.
$$

For $0<r\le b-a\le h$, scaling gives

$$
\int_{|w|\ge R-m}G_r^{(n)}(w)\,dw
=
\int_{|y|\ge (R-m)/\sqrt r}G_1^{(n)}(y)\,dy
\le
\int_{|y|\ge (R-m)/\sqrt h}G_1^{(n)}(y)\,dy .
$$

Thus, for each fixed $m$, the interior contribution tends to $0$ uniformly in $r\in[0,b-a]$ as $R\to\infty$; then (1) and $m\to\infty$ prove (2).

For $t\in J$, with $t>a$, F034 (`c7d08315e5510c21`) applied with starting time $a$ gives

$$
\partial_iu(t)
=
S(t-a)g_a
+
\int_a^t S(t-s)\bigl(f'(u(s))\partial_iu(s)\bigr)\,ds.
\tag{3}
$$

At $t=a$, (3) also holds with $S(0)=\mathrm{Id}$ and zero integral. Let

$$
C_*:=\Lambda\sup_{\tau\le s\le T}\|\partial_iu(s)\|_{L^\infty(\mathbb R^N)}<\infty
$$

by F028. Fix a positive integer $m$. For $|p|\ge2m$ split the integral in (3) according as the transverse source variable $q$ satisfies $|q|\ge m$ or $|q|<m$. The exterior part is bounded by

$$
\Lambda\int_a^t A_m(J)\,ds\le \Lambda h A_m(J).
\tag{4}
$$

For the interior part put, for $r>0$, $\Theta_m(r)=\sup_{|p|\ge2m}\int_{|q|<m}G_r^{(n)}(p-q)\,dq$, and set $\Theta_m(0)=0$. For $0<r\le h$, $|p|\ge2m$ and $|q|<m$ imply $|p-q|\ge m$, hence scaling yields

$$
\Theta_m(r)\le\int_{|w|\ge m}G_r^{(n)}(w)\,dw
\le\int_{|y|\ge m/\sqrt h}G_1^{(n)}(y)\,dy=:\theta_m,
\tag{5}
$$

with $\theta_m\to0$. The same bound holds at $r=0$. After integrating the vertical heat kernel, the interior part is at most

$$
C_*\int_a^t\Theta_m(t-s)\,ds\le C_*h\theta_m.
\tag{6}
$$

Taking the supremum over $t\in J$, $|p|\ge2m$ and $z\in\mathbb R$ in (3), and using (2), (4), (6), we obtain

$$
A_{2m}(J)
\le
B_{2m}(J)+\Lambda h A_m(J)+C_*h\theta_m .
\tag{7}
$$

Let $m\to\infty$. Since $A_m(J)\downarrow L(J)$, also $A_{2m}(J)\to L(J)$. By (2), $B_{2m}(J)\to0$, and by (5), $\theta_m\to0$. Hence

$$
L(J)\le \Lambda h L(J).
$$

Because $\Lambda h<1$ and $L(J)\ge0$, $L(J)=0$. This proves the desired limit for the fixed component $i$ on $J$. Taking the finite maximum over $i=1,\dots,n$ and over the finitely many intervals $J_1,\dots,J_M$ gives the statement on $[\tau,T]$.
<!-- hyra:end-body -->
