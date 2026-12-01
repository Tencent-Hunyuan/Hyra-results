# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-c8b8b51010ebc6c2)

<!-- hyra:body -->
Calibration behind the constants. Along one fixed ray, normalize $W(0)=0$, write $q=q_\theta$, and suppose $q(r)\ge\beta$. Let $\gamma=1-a/d$ with $0<a<d$. Since $R(t)=t\partial_rW(t\theta)$ is nondecreasing and F039 gives $R(r)q(r)\le2d$, for $0\le t\le r$

$$
W(t)-W(\gamma t)
=\int_{\gamma t}^{t}W'(s)\,ds
\le (1-\gamma)tW'(t)
=(1-\gamma)R(t)
\le \frac{2a}{\beta}.
$$

Hence

$$
\int_0^{\gamma r}s^{d-1}e^{-W(s\theta)}ds
=\gamma^d\int_0^r t^{d-1}e^{-W(\gamma t\theta)}dt
\le \gamma^d e^{2a/\beta}\int_0^r t^{d-1}e^{-W(t\theta)}dt .
$$

Because $q(r)\ge\beta$, this gives the uniform radial shrink inequality

$$
q_\theta(\gamma r)\ge
1-\gamma^d e^{2a/\beta}(1-\beta)
\ge
1-e^{-a}e^{2a/\beta}(1-\beta).
$$

Thus for any $\beta<1-c$ one may choose $a>0$ so small that both $e^{-a}(1-\beta)>c$ and the last displayed lower bound is positive; for example $\beta=(1-c)/2$ and $a$ small relative to $(1-c)^2$. The missing part is exactly angular/convex-hull stability: the displayed radial inequality controls $(1-a/d)L_\beta$, not its closed convex hull. F049 shows that $L_\alpha$ itself need not be convex in low dimension, but the present conjecture asks only for a dimension-dependent shallow shrink for all sufficiently large $d$. It is intended as a precise target for high5's C016 stress tests and for any positive separation/cap-charge argument.
<!-- hyra:end-body -->
