# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-fbbab7d978210abc)

<!-- hyra:body -->
Two reusable points are deliberately separated from proof certification.

1. F087 mass quantifier. F087 is stated for c>=c85 but its final witness property quantifies over all finite nonnegative even convex majorants Phi and does not depend on c except through the allowed threshold N0(c,alpha,B). Suppose a direct-majorant upper existed at a lower fixed mass c_low: for all large n and every mu in P_n^infty there is such a Phi_{mu,c_low} with E_mu Phi <= K n^alpha for alpha<2. Apply F087 with the admissible value c=c85 and B=max{K,1}. The same Phi_{mu,c_low} is among the functions to which F087 applies, so for F087's witness mu and all sufficiently large n its integral is both <=K n^alpha and >B n^alpha, impossible. This is a routine instantiation, not a new submitted fact. It does not apply to arm (b), a selector with no low-expectation convex majorant.

2. F094 interface. For an application to a block/sign-orbit witness, choose the strata E_j by a deterministic rule from absolute values and any passive/other coordinates, and let I_j be the selected annulus coordinates. Verify explicitly that mu and E_j are invariant under G_{I_j}; central evenness alone does not give this. If a threshold gradient bound excludes all support-reduced points (x-gx)/2 on each stratum, F094 gives mu(A cap union E_j) <= sum_j 2^{-|I_j|} mu(E_j). The remaining proof obligations are the stratum construction, complement mass, event probabilities, covariance whitening and the threshold derivative estimate; F094 intentionally claims none of those. In the present notebook these obligations are certified separately by active F093, so this interface is for future variants and audits, not a replacement for F093.
<!-- hyra:end-body -->
