# Verified proof

[Back to knowledge](../../KNOWLEDGE.md#fact-a6c579eaadc41dcc)

<!-- hyra:body -->
Proof. Fix representatives only after noting the null-set convention in the statement: changing $\phi_1$ or $w$ on a null set changes neither the integrand a.e. nor the Lebesgue integral over a sublevel set, because two representatives differ only on a null set. Thus we may work with convenient continuous representatives.

Since $p>N$, active fact `f11592089de7bd5a` applies to $\phi_1\in W^{1,p}_0(\Omega)$. Let $\Phi\in C(\overline\Omega)$ denote the resulting representative of $\phi_1$, extended by $0$ outside $\Omega$. Active fact `b5e09e587b119a49`, applied to this eigenfunction and to $\mu=\lambda_1>0$, gives constants $m,M>0$ such that

$$
m\,d_\Omega(x)\le \Phi(x)\le M\,d_\Omega(x)\qquad(x\in\Omega).
\tag{1}
$$

The same active fact F090 gives a constant $C_M<\infty$, depending only on $p,N,\Omega$, such that for every $u\in W^{1,p}_0(\Omega)$ its Morrey representative $U$ satisfies

$$
\|U\|_{L^\infty(\Omega)}
\le C_M\left(\int_\Omega|\nabla u|^p\,dx\right)^{1/p}.
\tag{2}
$$

We shall use both $L^\infty$ and $L^p$ norms only on $\Omega$.

Fix $\eta>0$. If $K_\eta=\varnothing$, the assertion is immediate with any $s_\eta>0$; assume henceforth $K_\eta\ne\varnothing$. Set

$$
s_\eta:=\frac{m\eta}{2}>0,\qquad
\rho:=\frac{m\eta}{2C_M}>0.
$$

By active fact `91d8658532d90058` there exists $\delta_0>0$ such that, for every $(\lambda,v)\in\mathcal S_{\delta_0}$,

$$
\|w-\phi_1\|_{W^{1,p}_0(\Omega)}<\rho.
\tag{3}
$$

Fix such a pair $(\lambda,v)$ and let $W$ be the Morrey representative of $w$ supplied by active fact `f11592089de7bd5a`. Then $W-\Phi$ is a continuous representative of $w-\phi_1$, extended by zero outside $\Omega$. By uniqueness of continuous representatives that agree a.e., $W-\Phi$ is precisely the representative to which (2) applies for $u=w-\phi_1$. Hence, using (2) and (3),

$$
\|W-\Phi\|_{L^\infty(\Omega)}
\le C_M\left(\int_\Omega|\nabla(w-\phi_1)|^p\,dx\right)^{1/p}
\le C_M\|w-\phi_1\|_{W^{1,p}_0(\Omega)}
< C_M\rho
=\frac{m\eta}{2}.
\tag{4}
$$

For $x\in K_\eta$, (1) gives $\Phi(x)\ge m\eta$. Combining this with (4),

$$
W(x)>\Phi(x)-\frac{m\eta}{2}\ge \frac{m\eta}{2}=s_\eta
\qquad(x\in K_\eta).
\tag{5}
$$

Therefore, for every $0<s\le s_\eta$,

$$
K_\eta\cap\{W<s\}=\varnothing.
$$

For the original representative $w$ the set $K_\eta\cap\{w<s\}$ differs from this empty set at most on a null set, and $H_{\lambda,v}$ is unchanged a.e.; consequently

$$
\int_{K_\eta\cap\{w<s\}}H_{\lambda,v}\,dx=0
\qquad\text{for every }(\lambda,v)\in\mathcal S_{\delta_0},\ 0<s\le s_\eta.
$$

In particular, the supremum over $\mathcal S_\delta$ is $0$ for every $0<\delta\le\delta_0$, including the convention $0$ when $\mathcal S_\delta$ is empty. Hence the monotone limit as $\delta\downarrow0$ is also $0$:

$$
L_{K_\eta}(s)=0\qquad(0<s\le s_\eta).
$$

This proves the claim and therefore $\lim_{s\downarrow0}L_{K_\eta}(s)=0$. Every inference used only the active cited facts; no continuity or boundary comparability of $w$ was assumed.
<!-- hyra:end-body -->
