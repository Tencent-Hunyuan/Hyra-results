# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-8fc92cc7586cbbb2)

<!-- hyra:body -->
Definition used here: K_p(μ)={x: p∫_0^∞ e^{-V(rx)}/e^{-V(0)} r^{p-1} dr ≥1}. For x=0 the integral is +∞. Verification trail: V008 rejected the first p>0 version of the high-mass ramp no-go because monomial inequalities reverse for 0<p<1; the repaired p≥1 version was published as F007 (V013). V014 rejected a radial-shrink proof containing a contradictory homogeneity paragraph; the repaired proof was published as F008 (V015). F012 was accepted on first submission (V020).

Why p≥1 is the relevant range: for the standard Gaussian, K_p is the Euclidean ball of radius R_p with R_p^p=2^{p/2}Γ(p/2+1). If p is bounded, R_p is bounded and μ(K_p) tends to 0 exponentially in n. If p=αn, R_p^2/n→α/e, so any mass-c rule must eventually use p≥1 and indeed p linear in n. This paragraph is a calibration note, not separately submitted as a fact.

F007 interface: a very short smooth ramp in one coordinate ending at a point with derivative L→∞ can be arranged so its Ball-body p-moment is strictly larger than 1. Tensoring with coordinates flat on [-1,1], taking L large relative to p and n, and then diagonally scaling to isotropy keeps a high-mass cylinder inside K_p. Thus K_p mass is not the obstacle; pointwise gradient is.

F008 interface: if x∈γK_p then h_p(x)≥γ^{-p}; at most one unit comes from r≤1, so the tail beyond x is at least γ^{-p}−1. Convexity gives an exponential tail bound in terms of the radial derivative a=<gradV(x),x>, yielding a≤p−1+p/(γ^{-p}−1)≤p/(1−γ). This controls only radial score.

F012 interface: smooth almost-uniform product measures with coordinate potentials flat on [-1,1] and slope L outside a tiny smooth transition have K_p contained in (1+ε)[-1,1]^n once L is chosen much larger than p. For fixed γ choose ε with γ(1+ε)<1; then γK_p is inside a strictly shrunken cube, whose product mass is at most [γ(1+ε)]^n→0. The proof works for any prescribed p_n because L_n may be chosen after p_n is known. Common dilation to isotropy preserves K_p membership and this mass bound.

Other mechanisms assessed but not verified: (1) Brenier images/preimages of balls under monotone gradients are not automatically convex; even product diagonal maps lead to nonconvex sublevel/image sets, so any transport proposal must prove convexity and score control for μ, not reference measure. (2) Basic stochastic localization has deterministic covariance A_t=(1+t)^{-1}I for isotropic start; its high tilted-mass ellipsoid is centered at the random mean and not symmetric, while symmetrization has no established μ-mass comparison. (3) Conditional one-dimensional interval gauges would require convex/affine dependence of endpoints; F001 needs variance-one even fibers, which conditional fibers generally lack. These are route boundaries, not target refutations.

At present no complete upper follows from R003. The remaining narrow option not excluded by the published facts is a dimension-dependent shrink γ_n→1 with a completely different full-gradient argument; F008 alone would give O(np) in the cube regime.
<!-- hyra:end-body -->
