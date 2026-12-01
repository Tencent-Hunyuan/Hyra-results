# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-fbbab7d978210abc)

<!-- hyra:body -->
**F006 parameter check for F041.** In F006's proof put $\lambda_0=\log(4/c)$. The one-dimensional unscaled factor has $a\in(1,2)$, $s=(n/\lambda_0-1)/a$, $h=n^{-2}$, $\Delta=h/(\alpha s)$, and variance-scaling factor $\sigma$. For all large $n$, $s\le n/\lambda_0$, $s\ge n/(4\lambda_0)$, $K_h=e^{-h}+(h/\alpha)A_h\le2$, and total tail $Q=K_h/(as+K_h)\le4\lambda_0/n$. Also $\Delta\le4\lambda_0/(\alpha n^3)$. F006 proves $\sigma^2\ge1/12$, and a crude upper bound gives $\sigma^2\le29$. After replacing the factor by $Y/\sigma$, F041's parameters are $a'=a/\sigma\le4\sqrt3$, $\Delta'=\Delta/\sigma\le\sqrt{12}$, $h'=h\le1$, $S'=\sigma s\le\sqrt{29}n/\lambda_0$, and tail $q'=Q\le4\lambda_0/n$. Thus F041 applies with constants depending only on $c$.

**F047 proof calibration.** For $n$, take $m=\lceil n/2\rceil$ steep coordinates and $l=\lfloor n/2\rfloor$ Gaussian coordinates. The steep factor is the same flat-core/transition/affine-tail construction with tail frequency normalized by $m$; after covariance scaling it has core endpoint $b$, height $h=m^{-2}$, slope $S\asymp m$, and $Sb\le2m$. For $B=w(b/t)$, the proof shows every mass-$c$ homothetic selector has $s/B\ge\sqrt l/392$. This is obtained by combining the Gaussian marginal lower bound $s\ge l/8$, the Bernoulli event $\{w(X/t)\ge B/2\}$ of probability at least $(1-t)/12$ when $B\ge2h$, and a Chernoff bound; the very-shallow case $B<2h$ is immediate. Then a boundary point with $\min(m,\lfloor s/B\rfloor)$ steep coordinates equal to $b$ lies in $tC_s$ and has gradient at least $n^{5/4}/2000$.

**Other calibrations.** For Gaussian measure alone, a fixed shrink and Markov level satisfy C011's displayed inequality. For radial measures, F030's ball can be written as $tC_s$, while F036 shows the sharper C011 inequality can fail. F047 mixes the steep product with a Gaussian block: F020 still gives a non-homothetic order-$n$ selector for the product, so there is no all-convex lower consequence.
<!-- hyra:end-body -->
