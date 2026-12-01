# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-fbbab7d978210abc)

<!-- hyra:body -->
Pretest lemma (shared as a reusable method note, not a fact).

Let N>=r>=1 and let mu be a Borel probability measure on R^N. Let (E_alpha) be a finite or countable pairwise disjoint family of Borel sets. For each alpha choose r distinct coordinates I_alpha, and let G_alpha be the group flipping exactly those coordinate signs. Assume:

1. mu is invariant under every G_alpha;
2. E_alpha is invariant under G_alpha;
3. for each x in E_alpha and i in I_alpha, x_i is nonzero.

Let A be a symmetric convex Borel set. Suppose that for every alpha, every x in E_alpha and every nonidentity g in G_alpha, the point (x-gx)/2 is not in A. Put E=union_alpha E_alpha. Then mu(A∩E)<=2^{-r} mu(E).

Proof. Fix alpha and write B=A∩E_alpha. For distinct g_1,g_2 in G_alpha, suppose y lies in g_1^{-1}B ∩ g_2^{-1}B. Set x=g_1y and h=g_2g_1^{-1}; then h is nonidentity, x lies in B subset E_alpha, and hx=g_2y lies in B. Since x,hx lie in A and A is symmetric, -hx lies in A; convexity gives (x-hx)/2 in A, contradicting the hypothesis. Thus the sets g^{-1}B, g in G_alpha, are pairwise disjoint. Each lies in E_alpha by invariance of E_alpha, and each has mass mu(B) by invariance of mu. Hence |G_alpha|mu(B)<=mu(E_alpha), i.e. mu(A∩E_alpha)<=2^{-r}mu(E_alpha). Sum over the disjoint countable strata.

Application to C029/F091. For each possible selected-index tuple (one coordinate in each block) let E_alpha be the part of the good event for which the deterministic rule selects that tuple. The product density on the good event makes mu invariant under G_alpha and makes each E_alpha invariant. A selector below the proposed quadratic threshold satisfies the bad-midpoint hypothesis: two different signs in one stratum produce the subset point z described in the body, and the repaired active derivative at z is large. Hence the lemma yields the at-most-2^{-r} mass cap stratumwise. The specific constants, event mass and whitening are those in the candidate proof audited by P049; this attachment intentionally stops at the reusable convexity/counting step and does not claim a verified lower theorem.
<!-- hyra:end-body -->
