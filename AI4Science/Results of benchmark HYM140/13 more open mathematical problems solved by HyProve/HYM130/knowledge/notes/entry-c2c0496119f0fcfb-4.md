# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-c2c0496119f0fcfb)

<!-- hyra:body -->
Detailed reduction and open interfaces:

Compact uniform reduction (unchanged): write $x=(y,t)\in\mathbb R^{n-1}\times\mathbb R$, fiber endpoints $b(y)$, $\ell(y)=-b(-y)$, $h=(b-\ell)/2$, $c=(b+\ell)/2$, $P=\operatorname{proj}_{u^\perp}K$, and $d\nu=h\,dy/\int hdy$. Then $h$ is even concave, $c$ is odd, $h+c$ and $h-c$ are concave, and isotropy gives $E_\nu YY^T=I_{n-1}$, $E_\nu[Yc]=0$, $E_\nu[c^2+h^2/3]=1$, while $\int|\partial_t1_K/|K||=|P|/\int h=1/\langle h\rangle_P$. Two sufficient compact inequalities are now explicit: Berwald $\langle h^3\rangle_P\le C\langle h\rangle_P^3$ and midpoint domination $E_\nu c^2\le CnE_\nu h^2$. F010 makes the order $n$ in the second inequality necessary; a counterexample to that inequality would be a compact counterexample to the order $\sqrt n$ bound after smoothing only if the construction can be smoothed without decreasing the sectional TV order.

Smooth conditional reduction useful for the actual class: set $m(y)=\int f(y,t)dt$, $M(y)=\sup_t f(y,t)$, $T=m/M$, $c=m^{-1}\int tf$, and $\sigma^2=m^{-1}\int(t-c)^2f$. Then $m$ is a probability on $\mathbb R^{n-1}$, $E_mYY^T=I$, $E_m[Yc]=0$, $E_m[c^2+\sigma^2]=1$, and by the one-dimensional total-variation identity $\int|\partial_tf|=2\int M=2E_mT^{-1}$. For a one-dimensional log-concave law, $T=m/M$ is comparable to $\sigma$ up to absolute constants, and in particular $\sigma^2\le C T^2$. Hence C005 would follow from two unconditional functional analogues:
(FM) $E_m c^2\le CnE_mT^2$;
(FB) $(E_mT^{-1})^2E_mT^2\le C$.
Indeed FM and $\sigma^2\le CT^2$ give $1=E_m[c^2+\sigma^2]\le(Cn+C)E_mT^2$, so $E_mT^2\ge c/n$, and FB then gives the directional shadow $2E_mT^{-1}\le C'\sqrt n$.
For compact uniform densities, $T=2h$, $m\propto h$, $\sigma^2=h^2/3$, so FB is exactly the Berwald moment comparison in P009 and FM is exactly the P009 midpoint domination. For general smooth densities these two inequalities are not verified.

Possible route to FM: choose a section mode $a(y)$ and set $h=T/2$. In dimension one the functions $h\pm a$, with $a$ the mode, have the right convexity/concavity behavior and satisfy the pointwise affine-dependence estimate $|\sum A_i a(y_i)|\le\sum|A_i|h(y_i)$ whenever $\sum A_i y_i=0$. If the analogous higher-dimensional Busemann/Radon fact were true for $T$ and a chosen mode $a$, then $|\sum A_i a_i|\le\sum|A_i|h_i$, $|\mathbb E_mT(Y)(c-a)|$-type errors plus $|c-a|\le CT$, and the determinant expansion of $E\det(Y_1,\dots,Y_{n-1},(c(Y_i)))^2$ would imply FM. The cross moment correction is controlled because $E_m[Yc]=0$ and $E_m|Y|^2=n-1$. This strong Busemann statement for $T$ and the mode is not established and must not be cited as a theorem.

I also explored Cauchy with the radial weight $R=x\cdot\nabla V$: $\int R=n$ and $(\partial_uV)^2\le R\int_0^1u^TH_V(tx)u\,dt$, but the resulting Hessian expectation is unbounded for smoothed one-sided exponentials, so a proof would need a sharper estimate such as $\mathbb E[(\partial_uV)^2/(1+R)]\le C$. The statement of that sharper estimate is recorded as a boundary, not as a proved lemma; one-dimensional examples do not refute it, but no $n$-dimensional proof was obtained.

Literature search through the arXiv gateway remained unavailable, and a direct metadata curl timed out; no external theorem is used as a premise. No computation was run under allow_math_computation=false.
<!-- hyra:end-body -->
