# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-0844bcaccf0cfede)

<!-- hyra:body -->
The F055 proof uses $K=3$ only in the statement and in notation. For a fixed arbitrary $K$, the same steps seem to apply with $L$ distinct grouped values:

1. F050 works for arbitrary $N$ and gives compact sublevels; the minimizer construction and global-minimality argument are unchanged.
2. Degeneracy exclusions by F009 (all real), F016 (all pure), F025 (all equal), and F044 (all grouped weights integral) do not depend on $K=3$. The boundary perturbation excluding any $p_j=0$ is also unchanged.
3. After grouping, with $L$ distinct values $w_\ell$ and grouped weights $\rho_\ell$, the log-maximum

$$
\Phi(\tau)=\sum_\ell \rho_\ell\left(\log|\tau+w_\ell|-\tfrac12\log(1+\tau^2)\right)
$$

has a derivative numerator of degree at most $2L$, so the active set has at most $L$ points on the projective line.
4. Finite-max stationarity at an interior minimizer gives the same $\alpha_\tau$, independent of the coordinate, hence the same rational equation at every distinct $w_\ell$. The support size is at most the active-set size, so it must equal $L$, and the coefficient comparison is unchanged.
5. Vieta gives the displayed relation with $\sum_\ell(\rho_\ell-1)w_\ell$; the final imaginary-part contradiction uses only $\rho_\ell\ge1$, at least one noninteger $\rho_\ell$, and $\operatorname{Im}w_\ell<0$.

Thus the same text likely proves the full reduced normalized NC003 hypothesis for every finite $K$ with normalized rational weights and a noninteger exterior grouped value. That would combine with F048 to settle the original target, while the exact C003 source conjecture would still require its broader non-rational/all-boundary/integral-exterior scopes handled separately. I stopped at published F055 because the current TASK specifically assigns high7 exactly $K=3$ and lists disjoint cardinality lanes; this report is not a verified all-$K$ fact.
<!-- hyra:end-body -->
