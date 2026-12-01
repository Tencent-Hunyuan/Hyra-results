# Verified proof

[Back to knowledge](../../KNOWLEDGE.md#fact-3f2caa6ca6c3e7d1)

<!-- hyra:body -->
Proof. The quantities $F$ and $D_f$ are the radial limits of the fixed functions $f$ and $f'$; their existence and displayed formulas below are supplied by predecessors $27e55a11f8532ea3$ and $66a4f567e7bd327b$. The auxiliary choices $d,\ell_k,\omega$ used to evaluate $D_f$ are not definitions of $F,D_f$. Changing the analytic branch multiplies both $F$ and $D_f$ by the same unimodular root of unity.

Put $I=I_\zeta$. If $B>1$, predecessor $66a4f567e7bd327b$ gives $D_f(\zeta)=0$. For the rest assume $B=1$. The same predecessor gives $I=\{j\}$ for one index $j$, $s_j=1$, and

$$
D_f(\zeta)=\omega d\,H_\zeta^*,\qquad
H_\zeta^*=\prod_{k\ne j}\exp(s_k\Lambda_k(\zeta)),
$$

with $\omega^m=1$, $d^m=c$, and $e^{L_k(z)}=z-a_k$ on $\mathbb D$. Every factor in $H_\zeta^*$ is nonzero, hence $D_f(\zeta)\ne0$. Define $A=-\zeta D_f(\zeta)$, so $A\ne0$.

For $k\ne j$, set $b_k=a_k/\zeta\ne1$ and

$$
\lambda_k=-\frac{1+b_k}{1-b_k}=p_k+iq_k.
$$

Then

$$
p_k=\operatorname{Re}\lambda_k
=\frac{|b_k|^2-1}{|1-b_k|^2}
=\frac{|a_k|^2-1}{|\zeta-a_k|^2}\ge0,
$$

with $p_k>0$ exactly when $|a_k|>1$. Put $\widetilde\lambda_k=iq_k$ and $\widetilde b_k=(\widetilde\lambda_k+1)/(\widetilde\lambda_k-1)$. Since $|\widetilde\lambda_k+1|=|\widetilde\lambda_k-1|$, one has $|\widetilde b_k|=1$; also $\widetilde b_k\ne1$. Thus $\widetilde a_k=\zeta\widetilde b_k\in\mathbb T\setminus\{\zeta\}$.

For $|b|=1$, define $M_b(z)=\int_0^1\frac{-z/b}{1-tz/b}\,dt$ on $\mathbb D$. With $q=z/b$, the power-series expansion of the integrand gives

$$
M_b(z)=-\sum_{n=0}^{\infty}\frac{q^{n+1}}{n+1},
$$

so $e^{M_b(z)}=1-q=1-z/b$. If $\eta\in\mathbb T$ and $\eta\ne b$, the same integral with $z=\eta$ is the limit of $M_b(r\eta)$, and $e^{M_b(\eta)}=1-\eta/b$. Define $u$ as in the statement. It is analytic on $\mathbb D$. Since $m$ and every $ms_k$ are positive integers,

$$
u^m(z)
=A^m\left(1-\frac z\zeta\right)^m
\prod_{k\ne j}
\exp\!\left(ms_k\bigl(M_{\widetilde a_k}(z)-M_{\widetilde a_k}(\zeta)\bigr)\right)
=C\,(z-\zeta)^m\prod_{k\ne j}(z-\widetilde a_k)^{ms_k},
$$

where

$$
C=A^m(-\zeta)^{-m}
\prod_{k\ne j}
(-\widetilde a_k)^{-ms_k}
\left(1-\frac{\zeta}{\widetilde a_k}\right)^{-ms_k}\ne0.
$$

Thus $u$ is an analytic branch of an admissible all-unit-circle datum with the same $N,m$ and the same weights $s_k$, after setting $a'_j=\zeta$ and $a'_k=\widetilde a_k$ for $k\ne j$. Predecessors $27e55a11f8532ea3$ and $66a4f567e7bd327b$, applied to this datum, show that $U(\eta)=\lim_{r\uparrow1}u(r\eta)$ and $E(\eta)=\lim_{r\uparrow1}u'(r\eta)$ exist for every $\eta\in\mathbb T$.

Let

$$
H(z)=\prod_{k\ne j}\exp\!\left(s_k\bigl(M_{\widetilde a_k}(z)-M_{\widetilde a_k}(\zeta)\bigr)\right).
$$

For $z\in\mathbb D$, differentiating $e^{M_b(z)}=1-z/b$ gives $M_b'(z)=-(1/b)/(1-z/b)$. Since $\zeta\ne\widetilde a_k$, each $M_{\widetilde a_k}'$ is bounded on $r\zeta$ for $r$ close to $1$; hence $H'$ is bounded there. Also $H(r\zeta)\to1$. Therefore

$$
E(\zeta)=\lim_{r\uparrow1}\left[-\frac A\zeta H(r\zeta)+A(1-r)H'(r\zeta)\right]
=-\frac A\zeta=D_f(\zeta).
$$

We next compute $|U|$. If $\eta$ is different from $\zeta$ and from every $\widetilde a_k$, radial passage in the displayed product gives

$$
|U(\eta)|
=|A|\left|1-\frac\eta\zeta\right|
\prod_{k\ne j}
\left(\frac{|\eta-\widetilde a_k|}{|\zeta-\widetilde a_k|}\right)^{s_k}.
$$

If $\eta=\zeta$, then $H(r\zeta)\to1$ and $u(r\zeta)=A(1-r)H(r\zeta)\to0$. If $\eta=\widetilde a_\ell$ for one or more $\ell\ne j$, then $|e^{M_{\widetilde a_\ell}(r\eta)}|=1-r$ for each such $\ell$, so $u(r\eta)\to0$. Hence the displayed formula for $|U(\eta)|$ holds for every $\eta\in\mathbb T$.

By predecessor $27e55a11f8532ea3$,

$$
|F(\eta)|=|c|^{1/m}\prod_{\ell=1}^N|\eta-a_\ell|^{s_\ell}.
$$

Also, since $e^{L_k(r\zeta)}\to e^{\Lambda_k(\zeta)}$ and $e^{L_k(r\zeta)}=r\zeta-a_k$ for $k\ne j$, we have $e^{\Lambda_k(\zeta)}=\zeta-a_k$. Thus the formula for $D_f(\zeta)$ above gives

$$
|A|=|D_f(\zeta)|
=|c|^{1/m}\prod_{k\ne j}|\zeta-a_k|^{s_k}.
$$

Consequently, for every $\eta\in\mathbb T$,

$$
|F(\eta)|
=|A|\left|1-\frac\eta\zeta\right|
\prod_{k\ne j}
\left(\frac{|\eta-a_k|}{|\zeta-a_k|}\right)^{s_k}.
$$

Fix $k\ne j$ and compare the $k$-th factors in the two formulae. If $\eta=\zeta$, the common first factor is zero, so assume $\eta\ne\zeta$ and put $w=\eta/\zeta$. For $w\ne-1$, write $w=(1+ix)/(1-ix)$ with $x\in\mathbb R$. Since $b_k=(\lambda_k+1)/(\lambda_k-1)$,

$$
\frac{1-\eta/a_k}{1-\zeta/a_k}
=\frac{1-w/b_k}{1-1/b_k}
=\frac{1-i\lambda_kx}{1-ix},
$$

and the same identity holds with $a_k,\lambda_k$ replaced by $\widetilde a_k,\widetilde\lambda_k$. Hence

$$
\left|\frac{1-\eta/a_k}{1-\zeta/a_k}\right|^2
=\frac{(1+q_kx)^2+p_k^2x^2}{1+x^2}
\ge
\frac{(1+q_kx)^2}{1+x^2}
=
\left|\frac{1-\eta/\widetilde a_k}{1-\zeta/\widetilde a_k}\right|^2.
$$

If $w=-1$, then

$$
\frac{1-\eta/a_k}{1-\zeta/a_k}=\lambda_k,\qquad
\frac{1-\eta/\widetilde a_k}{1-\zeta/\widetilde a_k}=\widetilde\lambda_k,
$$

so the squared comparison becomes $p_k^2+q_k^2\ge q_k^2$. Multiplying the factorwise inequalities and then the nonnegative common factor gives $|U(\eta)|\le|F(\eta)|$ for every $\eta\in\mathbb T$.

Finally assume some $|a_\ell|>1$. Then $\ell\ne j$ and $p_\ell>0$. Let $U(\eta)\ne0$. Then $\eta\ne\zeta$. If $w=\eta/\zeta\ne-1$, the corresponding real $x$ is nonzero because $w\ne1$, and the $\ell$-th squared comparison is strict. If $w=-1$, it is strict because $p_\ell>0$. Thus $|U(\eta)|<|F(\eta)|$ whenever $U(\eta)\ne0$. By predecessor $27e55a11f8532ea3$ applied to $u$, the continuous function $|U|$ attains its maximum on $\mathbb T$; this maximum is positive because $u\not\equiv0$. Choosing $\eta_0$ with $|U(\eta_0)|=\|u\|_{\mathbb T}>0$, we get

$$
\|u\|_{\mathbb T}=|U(\eta_0)|<|F(\eta_0)|\le\|f\|_{\mathbb T}.
$$

Together with the $B>1$ case this proves all asserted clauses.
<!-- hyra:end-body -->
