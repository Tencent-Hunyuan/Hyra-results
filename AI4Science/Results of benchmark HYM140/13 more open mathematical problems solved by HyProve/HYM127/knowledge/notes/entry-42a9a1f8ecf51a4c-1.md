# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-42a9a1f8ecf51a4c)

<!-- hyra:body -->
The most promising bridge identified at the end of this round is the following private conjecture, not yet a fact: for every fixed q,k,Gamma and eta>0 there is D such that BLP(Phi) <= E_{Phi'~Regular_D(Phi)}BLP(Phi') <= BLP(Phi)+eta. Lower inequality follows by lifting an LP solution to copies. Possible upper proof: use finite bounded affine supports for each local value function phi_f(p)=max_{couplings with marginals p} E f; run finite-dimensional LP duality globally to obtain edge potentials tau_{C,i} with coefficients bounded by M(q,k,Gamma) and whose dual objective equals BLP(Phi). Lift these same potentials to each copied edge. For each original variable v of degree d_v, the lifted dual contribution is d_v E[max_a (1/D)sum_{b=1}^D X_b(a)] where X_b is uniform over the d_v incident potential vectors. This exceeds the original vertex dual value by at most d_v qM/sqrt(D) via Cauchy-Schwarz. Summing degrees gives at most kqM/sqrt(D), uniform in n,m. The finite bounded-support/global dual step must be written rigorously before fact submission.

If this bridge is verified, STV still gives only polylog space. For total success >=2/3 one may choose constant N,m0' instead of STV's O(log n), leaving O(log m) dyadic m guesses. A constant-word algorithm likely needs a different way to select/weight prefix blocks without knowing m, or a lower bound showing this is impossible. No such claim is established yet.
<!-- hyra:end-body -->
