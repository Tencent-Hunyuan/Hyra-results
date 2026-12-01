# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-c2c0496119f0fcfb)

<!-- hyra:body -->
### Compact symmetric-body reduction (private derivation, not a submitted fact)

Fix a direction and write points as $(y,t)\in \mathbb R^{d}\times\mathbb R$, $d=n-1$. Let $K=-K$ be a compact convex body with nonempty interior. On its projection $P\subset\mathbb R^d$, write the upper and lower fiber endpoints as

$$
b(y)=\sup\{t:(y,t)\in K\},\qquad \ell(y)=\inf\{t:(y,t)\in K\}.
$$

Then $b$ is concave and $\ell$ is convex; central symmetry gives $\ell(y)=-b(-y)$. Put

$$
h(y)=\frac{b(y)+b(-y)}2=\frac{b(y)-\ell(y)}2,\qquad
c(y)=\frac{b(y)-b(-y)}2=\frac{b(y)+\ell(y)}2.
$$

Here $h>0$ on the relative interior of $P$, $h$ is even and concave, $c$ is odd, $c+h=b$ is concave, and $c-h=\ell$ is convex on $P$. Conversely these conditions define a centrally symmetric convex body by $\ell(y)\le t\le b(y)$.

Let $A_0=\int_P h$. Since $|K|=2A_0$, the distributional directional total variation for the uniform density on $K$ is

$$
S=\frac{2|P|}{|K|}=\frac{|P|}{A_0}.
$$

Let $d\nu(y)=h(y)\,dy/A_0$; this is the law of the projection of a uniform point of $K$ onto $P$. For a fiber $[c(y)-h(y),c(y)+h(y)]$, the conditional mean is $c(y)$ and conditional variance is $h(y)^2/3$. Hence, with $X=(Y,T)$ uniform on $K$,

$$
\mathbb E[YY^{\mathsf T}]=\mathbb E_\nu[YY^{\mathsf T}],\quad
\mathbb E[YT]=\mathbb E_\nu[Yc(Y)],\quad
\mathbb E[T^2]=\mathbb E_\nu[c(Y)^2+h(Y)^2/3].
$$

Thus $K$ is isotropic exactly when

$$
\mathbb E_\nu[YY^{\mathsf T}]=I_d,\qquad
\mathbb E_\nu[Yc(Y)]=0,\qquad
\mathbb E_\nu[c^2]+\frac13\mathbb E_\nu[h^2]=1.
$$

Equivalently, in terms of the signed concave endpoint $b$, with $A_0=\int_P b$,

$$
\int_P y_iy_j b(y)\,dy=A_0\delta_{ij},\qquad
\int_P y_i b(y)^2\,dy=0,\qquad
\int_P b(y)^3\,dy=3A_0.
$$

The last identities follow because $\int h=\int b$, $\int y_iy_jh=\int y_iy_jb$, $\int y_i c h=\frac12\int y_i b^2$, and $\int(b^3-\ell^3)=2\int b^3$.

### Two missing uniform-body inequalities

In the notation above $S=1/\langle h\rangle_P$, where $\langle\cdot\rangle_P$ denotes normalized Lebesgue average on $P$. Also $\mathbb E_\nu h^2=\langle h^3\rangle_P/\langle h\rangle_P$.

1. A Berwald $p=1$ to $p=3$ comparison for the concave positive function $h$,

$$
\langle h^3\rangle_P\le C\langle h\rangle_P^3,
$$

would give

$$
S\le \sqrt C\,(\mathbb E_\nu h^2)^{-1/2}.
$$

For compact bodies this is the classical Berwald order, but it has not been submitted here and should be source-checked/proved before use as a premise.

2. The genuinely new missing interface is midpoint domination:

$$
\mathbb E_\nu[c^2]\le C_1 n\,\mathbb E_\nu[h^2],
$$

under the displayed isotropy and convexity conditions. If both inequalities hold, vertical isotropy gives

$$
1\le \Bigl(C_1n+\frac13\Bigr)\mathbb E_\nu h^2,
$$

so $S\le \sqrt C\,\sqrt{C_1n+1/3}=O(\sqrt n)$. The linear factor $n$ cannot be improved: F010 has $S\gtrsim\sqrt n$, while the Berwald comparison would force $\mathbb E_\nu h^2\lesssim 1/n$; vertical isotropy then forces $\mathbb E_\nu c^2\gtrsim1$. Thus any counterexample to C005 in the compact-body model must violate this domination at order $\omega(n)$.

### Smoothing warning

A compact-body counterexample would be smoothable and renormalizable, so it is a valid route to refute C005. A compact-body proof is not automatically a proof for $\mathcal P_n^\infty$: for smooth $f=e^{-V}$, the analogous objects are
$F(y)=\sup_t f(y,t)=e^{-q(y)}$, $p(y)=\int f(y,t)\,dt=F(y)W(y)$, and $S=2\int F$. One needs functional analogues of the two inequalities above for $W$, the conditional mean and variance, or a justified limiting argument. The reduction therefore identifies the obstruction but is not a verified C005 theorem.

### Selector-scope note

The current TASK assigns high to C005 only; C007 is assigned to high7. Recent F015/F017/F018 and F016 concern selector/radial interfaces and are not premises for C005. No selector lemma is claimed in this report.
<!-- hyra:end-body -->
