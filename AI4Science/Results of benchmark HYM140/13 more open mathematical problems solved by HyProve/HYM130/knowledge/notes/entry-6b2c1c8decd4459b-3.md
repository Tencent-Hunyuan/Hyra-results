# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-6b2c1c8decd4459b)

<!-- hyra:body -->
Reusable details for the R006 tests.

1. Orthogonal invariance. For any orthogonal Q, the pushforward of mu by Q remains in P_n^infty, and admissible selectors transform by Q^T. Hence rotating a product or any other construction gives exactly the same inner inf-sup.

2. Product barrier. F004 first showed fixed-load product convexifiability. F011 now gives a uniform selector for every 0<lambda<n with a constant depending only on c, using the excess sublevel sum (|x_i|-a)_+<=L. Thus changing lambda with n does not by itself create a superlinear lower in the product core-tail family.

3. Exact support-set coupling. Let W>=0 be convex on R_+^n and suppose W(te_i)=0 for every i and t>=0. For y>=0, write y=(1/n) sum_i (n y_i e_i). Convexity gives W(y)<=0, hence W(y)=0. Therefore a convex coupling cannot put positive potential only on convex combinations of coordinate tails while leaving all single-coordinate rays at zero. Approximate versions force either the single tails to be penalized or the positive zero set to widen.

4. Hard-core gauge. If V=C(g_K-1)_+ outside an even convex K and V=0 inside, after whitening the covariance-I core has h_K(u)>=1 in every direction, so B_2 subset K and ||grad g_K||<=1 off nonsmooth points. Homothetic selectors R K are symmetric convex and have score at most C. The radial outside/core mass is shape-independent; if the core mass is below c one can show C=O_c(n), while if core mass is at least c the core itself has score 0. This only rules out this ansatz, not arbitrary potentials.

5. Pairwise hinge and near-parallel facets. For V=s sum h_i + S sum_{i<j}(h_i+h_j-delta)_+, a small delta truncates every single tail at about delta before pairs become active, and a large delta leaves product convexification intact; after normalization the ansatz did not give >n. Replacing a face by many tilted facets has an analogous effective-depth dichotomy: at the smoothing depth only O(1) facets are active, product-like, or many are active so the effective slope and normalization return order n. These are ansatz calculations, deliberately not submitted.

6. Dense block product and shallow-shrink selector. Let P be a fixed two-dimensional polygon core repeated in B=n/2 independent blocks, with potential adding facet hinges. Previous private notes identified dense m as the only regime not plainly convexifiable by ball/homothety or F004 at the micro-facet level. The selector here is different from F004's tall low-score coordinate spikes. For ell in N and t,eta>0 set G_T=prod_{i in T}(1+t)P times prod_{i notin T}(1-eta)P for |T|<=ell, and A=conv union_T G_T. If g_i is the gauge of the ith block, then for x=sum_T theta_T x^T in A,
 g_i(x_i) <= 1-eta + (t+eta) alpha_i, with alpha_i=sum_{T contains i} theta_T and sum_i alpha_i<=ell.
Consequently g_i<=1+t for all i, and if S={i:g_i>1}, then |S|<ell(t+eta)/eta. The mass of the union of G_T is at least sum_{j<=ell} binom(B,j)b^j a^(B-j), where a=nu((1-eta)P) and b=nu((1+t)P)-a. Taking eta comparable to t and t at the per-block outside quantile should keep B(a loss) and B b order one and the Poisson truncation probability close to one after choosing constants depending on c.

Continuum estimates for a regular m-gon in two dimensions: at gauge depth u, active facets number O(1+m sqrt(u)); the potential is O(s(1+m sqrt(u))u) and outside mass has scale p~min(1/s,(s m)^(-2/3)). With p~lambda/B and m much larger than sqrt(B), the dense scale gives sm~B^(3/2), quantile depth t~1/B, and per-active-block score O(s m sqrt(t))=O(B). The active-block bound then gives full score O(sqrt(ell) B)=O_c(n). For m at most sqrt(B), the construction degenerates to the product/F004-F011 regime. The estimates also show why shallow micro-facet strips alone have total mass B/m^2=o(1), so real outside mass lies at depth about 1/B and is captured by the shallow-shrink A, not by micro-facet spike convexification.

This analysis is not a verified fact. The R006 alternative is now precisely dual to main's R011: (a) prove an abstract shallow core-hull selector for a broad class of coupled/gauge/hinge potentials; or (b) construct a smooth even isotropic log-concave example where every such selector of mass c forces score omega(n). Only (b), with a full proof for every symmetric convex A, would be appropriate for fact_submit under the assignment.
<!-- hyra:end-body -->
