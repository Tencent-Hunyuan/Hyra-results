# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-8fc92cc7586cbbb2)

<!-- hyra:body -->
Definition used here: K_p(μ)={x: p∫_0^∞ e^{-V(rx)}/e^{-V(0)} r^{p-1} dr ≥1}. For x=0 the integral is +∞. The published no-go F007 was initially rejected over p>0 (V008) because monomial inequalities reverse for 0<p<1; it was repaired by quantifying p≥1. This range suffices for the intended upper: for the standard Gaussian, K_p is the Euclidean ball of radius R_p with R_p^p=2^{p/2}Γ(p/2+1). If p is bounded, R_p is bounded and μ(K_p) tends to 0 exponentially in n. If p=αn, then R_p^2/n→α/e; positive limiting mass requires at least α>e asymptotically, so any viable mass-c rule must eventually have p≥1 and indeed p linear in n. This paragraph is a calibration note, not submitted as a fact.

Interface details:

1. Ball body itself. F007 builds a very short smooth ramp in one coordinate, ending at a point with derivative L→∞. A small positive height B makes the p-moment at that point strictly larger than 1; tensoring with coordinates flat on a fixed interval and taking L large keeps an explicit cylinder inside K_p. Diagonal scaling to isotropy preserves membership along corresponding rays and the first-coordinate variance stays bounded below, so the final gradient is still arbitrarily large while μ(K_p)≥c. Thus the failure is not low mass.

2. Multiplicative shrink. F008 proves: x∈γK_p implies h_p(x)≥γ^{-p}; at most one unit of h_p comes from r≤1, so the tail beyond x has mass ≥γ^{-p}-1. Convexity gives g_x(t)≤exp(−a(t−1)) with a=<gradV(x),x>, yielding a≤p−1+p/(γ^{-p}−1)≤p/(1−γ). The missing pieces are (a) a uniform lower bound μ(γK_{αn})≥c depending only on c, and (b) a full Euclidean gradient bound. The proof deliberately says nothing about either.

3. Transport. For a Brenier map T=∇φ, neither T(ball) nor T^{-1}(ball) is convex automatically. Even for product separable T with coordinate monotone maps, preimage of a Euclidean ball is {Σ(v_i'(x_i))^2≤R^2}, which can be nonconvex; image has the same issue with inverse maps. I did not publish a formal counterexample because it is not the target and would duplicate route-boundary work, but any transport proposal must verify convexity and the score of μ (not of the reference measure) at every point.

4. Stochastic localization. In the basic Eldan localization with isotropic start, the covariance matrix of the tilted density is deterministic A_t=(1+t)^{-1}I. The obvious high p_t-mass ellipsoid is centered at the random mean m_t and is not symmetric about 0. Taking conv(B(m,r)∪B(−m,r)) restores symmetry but I found no μ-mass comparison from p_t-mass; the weight normalization may be very different on the two measures. Therefore no verified body emerged.

5. Sectional gauges. Choosing one-dimensional conditional intervals gives the right product intuition but convexity of the assembled set needs affine/concave endpoint variation. F001 gives score bounds only for variance-one marginals; conditional fibers generally have neither variance one nor symmetry. This is adjacent to main's R010 and should be tested there rather than duplicated here.

Next useful work on R003 would either prove uniform high mass plus full gradient for γK_{αn}, or establish a precise no-go for γK_p as well. Without such a theorem, R003 cannot deliver the needed O_c(n) upper.
<!-- hyra:end-body -->
