# Verified proof

[Back to knowledge](../../KNOWLEDGE.md#fact-3940e5aefd7dfcc5)

<!-- hyra:body -->
Let $\mathcal E$ be the set of exterior locations, that is, distinct points $a$ such that $a=a_k$ for some $k$ and $|a|>1$. Predecessors F065, F068 and F072 give the radial boundary functions of $f$ and show that the boundary norms below exist as attained maxima.

If $\mathcal E=\varnothing$, then every $a_k$ lies on $\mathbb T$, and F079 gives

$$
\|f'\|_{\mathbb T}=\frac S2\|f\|_{\mathbb T}.
$$

Thus the asserted inequality holds, and its equality clause is true in this case.

Assume now that $\mathcal E\ne\varnothing$. Fix a real number $\lambda$ satisfying the hypotheses of the statement. Choose $a_*\in\mathcal E$ and put

$$
n_*=\frac{\sigma(a_*)}{\lambda}\in\mathbb Z_{>0}.
$$

Since

$$
m\sigma(a_*)=\sum_{\{k:a_k=a_*\}}ms_k\in\mathbb Z_{>0},
$$

we have

$$
\lambda=\frac{\sigma(a_*)}{n_*}=\frac{m\sigma(a_*)}{mn_*}\in\mathbb Q_{>0}.
$$

Define $t_k=s_k/\lambda$ and $T=\sum_{k=1}^{N_0}t_k=S/\lambda$. The assumption $\lambda\le\Lambda=\min_k s_k$ gives $t_k\ge1$ for every $k$.

By F065, choose $d\in\mathbb C\setminus\{0\}$ with $d^m=c$, choose analytic logarithms $L_k$ of $z-a_k$ on $\mathbb D$, and write the given branch as $f=\omega d\exp(\sum_k s_kL_k)$ for some $\omega$ with $\omega^m=1$. Choose $\gamma_f\in\mathbb C$ with $e^{\gamma_f}=\omega d$, so

$$
f(z)=\exp\!\left(\gamma_f+\sum_{k=1}^{N_0}s_kL_k(z)\right).
$$

Set $\gamma=\gamma_f/\lambda$,

$$
U(z)=\exp\!\left(\gamma+\sum_{k=1}^{N_0}t_kL_k(z)\right),
\qquad
V(z)=\exp\!\left(\lambda\gamma+\sum_{k=1}^{N_0}\lambda t_kL_k(z)\right).
$$

Then $V=f$.

Set

$$
M_0=m\sigma(a_*),\qquad Q_0=m.
$$

Both are positive integers: $Q_0$ by hypothesis, and $M_0$ by the displayed integrality of $m\sigma(a_*)$. For every $k$,

$$
M_0t_k
=
m\sigma(a_*)\frac{s_k}{\lambda}
=
ms_k\frac{\sigma(a_*)}{\lambda}
=
ms_kn_*\in\mathbb Z_{>0},
$$

and

$$
Q_0\lambda t_k
=
m\lambda\frac{s_k}{\lambda}
=
ms_k\in\mathbb Z_{>0}.
$$

Hence $U^{M_0}=c_U\prod_k(z-a_k)^{M_0t_k}$ with $c_U=e^{M_0\gamma}\ne0$, and $V^{Q_0}=P$. Applying F072 to $U$ with denominator $M_0$ and to $V=f$ with denominator $Q_0=m$ shows that the radial norms of $U,V$ and their derivatives used below are attained maxima.

For every exterior location $a$, the grouped exponent of $U$ at $a$ is

$$
\tau(a)=\sum_{\{k:a_k=a\}}t_k=\frac{\sigma(a)}{\lambda}\in\mathbb Z_{>0}
$$

by the hypothesis on $\lambda$. Therefore F084 applies to $U$, with $M_0$ in place of its positive denominator and $t_k$ in place of its weights. Since $U$ has the same exterior roots as $f$, $\mathcal E\ne\varnothing$, so F084's equality characterization gives

$$
\|U'\|_{\mathbb T}<\frac T2\|U\|_{\mathbb T}.
$$

Now apply F073 to $U,V$, the common scale $\lambda$, and the positive integers $M_0,Q_0$. Its hypotheses hold by the preceding integrality checks, and it gives

$$
\|V\|_{\mathbb T}=\|U\|_{\mathbb T}^{\lambda},
\qquad
\|V'\|_{\mathbb T}\le
\lambda\|U\|_{\mathbb T}^{\lambda-1}\|U'\|_{\mathbb T}.
$$

Also $\|U\|_{\mathbb T}>0$: choose $\zeta_0\in\mathbb T$ different from the finitely many roots $a_k$; the modulus formula in F065 gives $|F_U(\zeta_0)|>0$. Since $S=\lambda T$, combining the displayed relations yields

$$
\|f'\|_{\mathbb T}
=
\|V'\|_{\mathbb T}
<
\lambda\|U\|_{\mathbb T}^{\lambda-1}
\frac T2\|U\|_{\mathbb T}
=
\frac{\lambda T}{2}\|U\|_{\mathbb T}^{\lambda}
=
\frac S2\|V\|_{\mathbb T}
=
\frac S2\|f\|_{\mathbb T}.
$$

Thus whenever an exterior root exists the desired inequality is strict.

Combining the two cases: if all roots lie on $\mathbb T$, equality holds by F079; if some root is exterior, the inequality is strict. Since every $|a_k|\ge1$, equality holds if and only if $|a_k|=1$ for every $k$. The argument covered coincident roots, boundary roots, endpoint weights, noninteger weights with $ms_k\in\mathbb Z_{>0}$, and an arbitrary analytic branch.
<!-- hyra:end-body -->
