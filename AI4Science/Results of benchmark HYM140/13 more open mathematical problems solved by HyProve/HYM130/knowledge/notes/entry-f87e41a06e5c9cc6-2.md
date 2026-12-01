# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-f87e41a06e5c9cc6)

<!-- hyra:body -->
Construction behind active F023 (verified).

Fix a flat smooth cutoff $\theta$, let $\alpha=\int_0^1\theta$, and for $s>0$ define a smooth convex hinge $\psi_s(u)$ equal to $0$ for $u\le0$, rising with derivative from $0$ to $s$ on $0<u<\Delta_s=1/(\alpha s)$, and equal to $1+s(u-\Delta_s)$ for $u\ge\Delta_s$. Put $C_s=1/(2s)$ and, before whitening,

$$
W_s(x,y,z)=\frac{x^2+y^2+\|z\|^2}{2}
+\psi_s(|y|-B-C_sx^2).
$$

The Hessian calculation uses $2C_ss=1$ to keep $W_s$ convex. As $s\to\infty$, the density converges to a standard Gaussian conditioned on $|y|<B$. Choose $B$ large so the limiting $y$-variance is $>1/2$ and a large $x$-rectangle has probability $>1-\eta/3$; choose a Gaussian complement radius $T$ by Markov when $n>2$. Then diagonal whitening gives an isotropic smooth even log-concave $\mu$. For $R=5B+T$, a rectangle $D E_0$ lies in $B_R$ and has mass $\ge1-\eta$. Choose $a^2=3/\alpha$ and $y_s=B+(C_sa^2+\Delta_s)/2$. The points $D(\pm a,y_s,0)$ remain inactive with small gradient, while their midpoint $D(0,y_s,0)$ is fully active with vertical derivative $s+y_s$; after whitening the correct chain rule is $\nabla V(Dw)=D^{-1}\nabla W_s(w)$, so with variance bounds in $[1/2,2]$ the endpoints are in $B_R$ and the midpoint has score $>s/\sqrt2>LR$. This is the proof published as F023.

Why this is not C007: in the unnormalized two-dimensional core with $q=1$, convexity gives $C\le1/(2s)$. The inactive side arms beyond the central rectangle have mass $\int_{|x|\le R}2Cx^2e^{-x^2/2}dx$, while the active exterior has mass $2s^{-1}\int e^{-x^2/2}dx$; the former is at most a fixed multiple of the latter. Inactive $x$-tails are already in $B_R^c$. Thus when $\mu(B_R)$ is close to one, deleting the convexity-defect arms to the central rectangle loses only $O(\mu(B_R^c))$ in this family. An amplified counterexample would need many defects whose forced convex losses are not chargeable to their active tails.
<!-- hyra:end-body -->
