# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-9d2cef80191e3c0a)

<!-- hyra:body -->
Stress tests checked this round (non-factual working notes, not proof premises):

1. Affine invariance. If rho is any centered smooth even log-concave probability with finite covariance and T is invertible, put mu=T_#rho. Additive constants and Jacobians cancel in Ball's definition, so K_p(mu)=T K_p(rho), and for y=Tx the chain rule gives R_mu(y)=<T^{-T}grad V_rho(x),Tx>=R_rho(x). Thus mass of gamma K_p and the radial-score conclusion are invariant under invertible linear maps; one may construct C010 tests before imposing isotropy and then normalize by the covariance square root. This invariance is not shared by the original Euclidean-gradient conclusion.

2. Radial tests. For radial mu, R(r)=rV'(r) is nondecreasing. By F021, integral R=n; Markov gives a ball B_a={R<=n/(1-c)} of mu-mass at least c. Ball bodies of a smooth positive radial measure are Euclidean balls with radii rho_p=(p int_0^inf e^{-V(r)+V(0)}r^{p-1}dr)^{1/p}; positivity on every interval [A,A+eps] implies rho_p->infinity. Choose p with rho_p>=a and set gamma=a/rho_p. Then gamma K_p=B_a, so C010 holds for all radial examples, including F024, with K(c)=1/(1-c). Hence F024 cannot be reused as a radial C010 counterexample.

3. Product section constraint. For a product rho=rho_1 tensor rho_2 of even factors, gamma K_p(rho) is unconditional convex. For any unconditional convex A and any split (u,v), the section A^v={u:(u,v) in A} lies in the central section A^0={u:(u,0) in A}: average sign flips of v. Fubini gives rho(A)<=rho_1(A^0), and symmetrically rho(A)<=rho_2(A_0). For block products, A^0 is exactly gamma K_p(rho_1); hence C010 mass >=c forces each block's own gamma K_p(rho_j) to have mass >=c. In particular one-dimensional-product tests must use one common p and gamma satisfying every marginal Ball-retention constraint; product mass then requires more.

4. Ramp obstructions. F003/F007 place a one-dimensional derivative jump of size s at a point b but make the one-sided tail q small. For normalized even log-concave density f=e^{-v}, f is decreasing on [0,infinity), so 2b f(b)<=1, and convexity gives q=nu(b,infinity)<=f(b)/v'(b); hence R(b)=b v'(b)<=1/(2q). A coordinate with q<<1/n can be omitted while retaining a shallow product shrink of mass c; making every coordinate ramp unavoidable at fixed mass loss requires total tail of order -log c, after which the displayed scalar estimate is only O_c(n). This blocks the simplest direct reuse of F003/F007 as an all-(p,gamma) product counterexample, but it is not a proof of product C010 because a high-p Ball body can encode joint configurations differently.
<!-- hyra:end-body -->
