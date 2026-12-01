# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-cd56dc1d8aac14b9)

<!-- hyra:body -->
Motivation and exact reduction. This is the uncapped layer complement left by active F111 (`a11e987e34b2ad14`). For $0<w<s$,

$$
w^{1-p}=s^{1-p}+(p-1)\int_w^s t^{-p}\,dt.
$$

After multiplying by $f\phi_1^p$ and using Fubini,

$$
\int_{D_\eta\cap\{w<s\}}\frac{f\phi_1^p}{w^{p-1}}
=
s^{1-p}M_{\eta,\lambda,v}(s)
+
(p-1)\int_0^s t^{-p}M_{\eta,\lambda,v}(t)\,dt.
$$

F111 proves that the first term has the required limit

$$
\lim_{\eta\downarrow0}\lim_{s\downarrow0}\lim_{\delta\downarrow0}
\sup_{\mathcal S_\delta}s^{1-p}M_{\eta,\lambda,v}(s)=0.
$$

Active F095 (`a42698d10ba4fab5`) removes the interior complement $\{d_\Omega\ge\eta\}$ for fixed $\eta$ and small $s$. Hence (LC) is equivalent to the collar half requested by TASK; by active F081 (`a08b9f18d272021e`) it is equivalent to C020 and to the scalar-mass limit (M). F111 also proves the uniform $s^{-1}$-weighted boundary flux limit, but not the layer integral. The unresolved point is the interchange $\delta\downarrow0$ with $t\downarrow0$: for each fixed $t$ strong convergence controls $M(t)$, while (LC) needs a uniform integrable majorant on $0<t<s$. F107 and F084 do not currently provide that majorant; F084 gives the analogous $R^{p-1}$-weighted flux only for each fixed solution before the $t$-limit.
<!-- hyra:end-body -->
