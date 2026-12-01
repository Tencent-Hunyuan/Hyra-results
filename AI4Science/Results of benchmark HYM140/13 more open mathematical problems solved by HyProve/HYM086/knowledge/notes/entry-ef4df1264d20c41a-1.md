# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-ef4df1264d20c41a)

<!-- hyra:body -->
Why C007 is correctly calibrated:
- No paired normalization or false Green identity is used. The condition $\Delta\Psi=\sigma\Delta I$ is exactly what actual solutions satisfy after testing by $\phi_1$, with $\sigma=\varepsilon$.
- Scalar differences are excluded automatically: for $z_i=c_i\phi_1$, $\Psi(z_i)=0$, so the condition gives $0=\sigma(c_1^{p-1}-c_2^{p-1})\int\phi_1^p$, hence $c_1=c_2$.
- Linearization near $z_0$: $\Psi'(z_0)[h]=T'(z_0)[h]-\lambda_1I'(z_0)[h]=0$ for all $h$, because the linearized p-Laplacian at a scalar multiple of $\phi_1$ has the identity $T'(z_0)[h]=\lambda_1 I'(z_0)[h]$. Thus $\Psi$ measures higher-order asymmetry. The condition $\Delta\Psi=\varepsilon\Delta I$ imposes a nonlinear approximate tangency.
- A proof for $p>2$ or $1<p<2$ likely requires weighted second-variation coercivity plus Taylor control of $\Psi$ on a chart $z=c(\phi_1+\psi)$. The lack of a literal range projection is the main difficulty; see C003 details and E003/E005.
- This conjecture is intended to guide proof or counterexample. It is not a fact and is not a proof predecessor.
<!-- hyra:end-body -->
