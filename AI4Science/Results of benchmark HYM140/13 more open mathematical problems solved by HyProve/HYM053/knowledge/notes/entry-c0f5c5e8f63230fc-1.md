# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-c0f5c5e8f63230fc)

<!-- hyra:body -->
# Why this conjecture is useful and testable

F008 (`fact_id` 3422e65fbc9c2dfc) proves that this displayed expansion, with the stated sign condition, forces the exact degree-$n$ minimizer $G_n$ to satisfy

$$
[w^n]G_n\ne0\quad\text{eventually},\qquad
\frac1n\log|[w^n]G_n|\to0.
$$

Indeed the expansion gives

$$
M_{n-1}-M_n
=
\frac{\alpha_s\log n+\beta_s-\alpha_s}{n^2}+o(n^{-2}),
$$

which is eventually at least a positive multiple of $(\log n)/n^2$ when $\alpha_s>0$, and at least a positive multiple of $1/n^2$ when $\alpha_s=0$ and $\beta_s>0$. Deleting the top coefficient gives $M_{n-1}\le M_n+2^s|[w^n]G_n|$, while Cauchy's estimate and the competitor $G=1$ give a matching polynomial upper bound.

Thus this conjecture is stronger than C001's one-step-decrement condition and would prove both strict eventual degree use and the subexponential product condition. It is a route because C001 is exactly the unwrapped decrement interface, whereas an asymptotic expansion to order $n^{-2}$ may be accessible from the integer-$s$ interpolation problem, duality/Caratheodory-Fejer analysis, or a Laguerre/Bessel boundary-layer model. No numerical or symbolic check was used in formulating this entry.
<!-- hyra:end-body -->
