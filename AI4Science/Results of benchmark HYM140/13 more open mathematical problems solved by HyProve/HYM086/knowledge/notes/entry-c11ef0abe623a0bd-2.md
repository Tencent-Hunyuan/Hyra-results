# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-c11ef0abe623a0bd)

<!-- hyra:body -->
This revision records the corrected two-solution interface and the C006 target. It does not claim any of these inequalities are facts.
- The initial $L^p$-normalization formula in O001/R002 was invalid; in that normalization the identity includes $D(w)$. Paired normalization avoids this.
- C006's numerator is the monotone pairing of $A_p$; its denominator is positive. For a pair of solutions it equals $\lambda\mathcal N$, so any $\rho>0$ yields uniqueness for $\varepsilon<\rho$.
- For $p=2$, $\mathcal E/\mathcal N=\int|\nabla(w_1-w_2)|^2/\int(w_1-w_2)^2$ and paired normalization implies $\int(w_1-w_2)\phi_1=0$, so the usual $\lambda_2$ gap applies; $p=2$ is excluded in the target but guides the formulation.
- For $p\ne2$, the linearized quotient involves weights $|\nabla\phi_1|^{p-2}$ and $\phi_1^{p-2}$; degeneracy for $p>2$ and singularity for $p<2$ are the obstacles. A weaker quotient with a positive power norm plus an $O(\varepsilon)$ uniqueness argument would also be useful, but C006 is the clean one-step criterion.
<!-- hyra:end-body -->
