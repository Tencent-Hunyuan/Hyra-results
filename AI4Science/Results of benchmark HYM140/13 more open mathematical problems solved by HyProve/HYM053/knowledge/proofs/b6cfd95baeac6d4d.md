# Verified proof

[Back to knowledge](../../KNOWLEDGE.md#fact-b6cfd95baeac6d4d)

<!-- hyra:body -->
Suppose, toward a contradiction, that $p$ has a zero $\zeta$ with $|\zeta|>1$. Write

$$
p(z)=(z-\zeta)Q(z)
$$

with $Q$ monic of degree $n-1$, and set

$$
\eta=\frac1{\overline\zeta},\qquad \widetilde p(z)=(z-\eta)Q(z).
$$

Then $\widetilde p$ is also monic of degree $n$.

For every $z\in\mathbb T$, using $|z|=1$, hence $\overline z=1/z$,

$$
|\zeta|\,|z-\eta|
=|\overline\zeta|\left|z-\frac1{\overline\zeta}\right|
=|\overline\zeta z-1|
=|\overline{\overline\zeta z-1}|
=|\zeta\overline z-1|
=\left|\frac{\zeta}{z}-1\right|
=|z-\zeta|.
$$

Therefore

$$
|z-\eta|=\frac{|z-\zeta|}{|\zeta|}
\qquad(z\in\mathbb T).
$$

Multiplying by the unchanged factors $Q(z)$ and by the weight $|z-1|^s$ gives

$$
|z-1|^s|\widetilde p(z)|
=\frac1{|\zeta|}\,|z-1|^s|p(z)|
\qquad(z\in\mathbb T).
$$

Taking the maximum over $z\in\mathbb T$,

$$
\mathcal N_s(\widetilde p)=\frac1{|\zeta|}\mathcal N_s(p).
$$

It remains to note that $\mathcal N_s(p)>0$. The zero set of $p$ is finite and $\{1\}$ is a single point, so there exists $z_0\in\mathbb T$ with $z_0\ne1$ and $p(z_0)\ne0$. Then $|z_0-1|^s|p(z_0)|>0$, so the maximum is positive. Since $|\zeta|>1$, the displayed equality for $\widetilde p$ gives $\mathcal N_s(\widetilde p)<\mathcal N_s(p)=A_{n,s}$, contradicting the definition of the infimum. Hence no zero of $p$ can satisfy $|\zeta|>1$.
<!-- hyra:end-body -->
