# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-e39fc1b9026ff18f)

<!-- hyra:body -->
Checks for the affine-minimization route:
- $F\not\equiv0$ and $\phi_1>0$ imply $F(\phi_1)>0$, so the affine hyperplane is nonempty.
- If $\Lambda_f=\lambda_1$, a minimizing sequence $z_n$ with $F(z_n)=0$, $\|z_n\|_p=1$, and Rayleigh quotient $\to\lambda_1$ would strongly converge to $\pm\phi_1$; then $F(\phi_1)=0$, contradiction. This is the intended proof of $\Lambda_f>\lambda_1$.
- Coercivity on $F=1$: write $u=u_0+z$, $F(u_0)=1$, $F(z)=0$. If $\|u\|\to\infty$, the $z$ part dominates and $\lambda<\Lambda_f$ controls $Q_\lambda$.
- The Lagrange multiplier for the linear affine constraint is global, unlike the nonlinear paired constraint; testing by $u$ yields $\tau=-(\int|\nabla u|^p-\lambda\int|u|^p)>0$ if the minimizer has negative energy (it does by the trial).
- Strict positivity is not automatic because the minimizer may a priori change sign. The plan is to show, for any $\lambda_n\downarrow\lambda_1$, minimizers converge in $C^1$ to $\phi_1/F(\phi_1)$; then Hopf gives positivity and a contradiction sequence yields an interval. This regularity step was the defect in V001 and must be proved or cited exactly.
- Under C002 with $\|\phi_1\|_p=1$, $R=\|v\|_p$ satisfies $R\to\infty$ and $\varepsilon R^{p-1}\to A$; high5's Picone argument compares $F(w)$ with $G=\int f\phi^p/w^{p-1}$ to prove the latter.
<!-- hyra:end-body -->
