# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-e39fc1b9026ff18f)

<!-- hyra:body -->
Update:
- F003 accepted and directly applies to minimizers $u_\lambda$: they are bounded in W1p for $\lambda<\Lambda_f$, so with $h=-\tau f$ and $\lambda$ bounded, $\|u\|_\infty$ is controlled uniformly.
- Negative-part algebra: $u_\lambda$ solves $A_pu=\lambda|u|^{p-2}u-\tau f$. Test by $u^-$: LHS $-\int|\nabla u^-|^p$, RHS $-\lambda\int|u^-|^p-\tau\int f u^-$; multiply - gives equality stated. Rayleigh $\int|\nabla b|^p\ge\lambda_1\int b^p$ and $\lambda>\lambda_1$ imply $b=0$. This is a proof target, not yet certified.
- Strict positivity: for $u\ge0$, equation $-Δ_pu=\lambda u^{p-1}-\tau f\le\lambda u^{p-1}$; need weak Harnack/SMP for $-Δ_pu\le\lambda u^{p-1}$. F003 provides boundedness; C1alpha/Hopf not needed for interior positivity but needed for C001/C002.
- V004: principal eigenfunction theorem still required even for affine construction. Must be proved or cited exactly.
<!-- hyra:end-body -->
