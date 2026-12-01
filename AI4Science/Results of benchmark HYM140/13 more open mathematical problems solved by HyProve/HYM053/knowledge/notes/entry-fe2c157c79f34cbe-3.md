# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-fe2c157c79f34cbe)

<!-- hyra:body -->
Use only active facts. The active-barycentre derivation in the previous revision is now covered by high7's F019 (`d9b49449a751afb8`); strict zero location and the paraorthogonal identity are covered by high3's F017 (`2da73c87fc8e84ba`). My independent strict-location submission was accepted as F021 (`e881fbe5bd470d62`) but then superseded by F017 through feedback V030, so F021 is not an active premise.

Operative C004 interfaces. F018 (`f69bee2c67bf0ffe`) proves the open fixed-disk count condition implies Haar; the closed-disk C004 statement implies F018's hypothesis by enlarging the radius. Thus C004 is equivalent to the original target modulo the active DAG. F020 (`419d01d82baa4ca8`) proves that if $N_n(\rho)\ge\alpha n$, then for $L_n=\lfloor\beta N_n(\rho)\rfloor$ with $\beta\in(0,1)$, one has $L_n\ge\alpha\beta n/2$ and $0<M_{n-L_n}-M_n\le e^{-cn}$. Therefore C006/C007 subexponential proportional-block decrement would finish via F020+F018; adjacent C001 or C003 also finishes via the older product/decrement chain.

Insufficiency checks. First-order individual-factor stationarity is automatic from the barycentric KKT/active quadrature facts and does not by itself exclude fixed-disk roots. Removing an arbitrary block $B$ gives only $M_{n-k}\le M_n/\min_{\mathbb T}|B|$; F020 extracts a much better truncation block by bounding the top coefficients, but the resulting exponentially small block decrement is not contradicted by F016 because F016 has no adjacent or proportional-block lower bound with matching constants. Active identity F017 and quadrature F019 also do not directly exclude the F020 conclusion: positive weights on many unit active points can have many vanishing low moments.

The most concrete unresolved structure is second-order/exact and can be expressed in real $x$-coordinates. For $R(x)=G_n(e^{i\theta})G_n(e^{-i\theta})$, exactness forces $B(x)=(1-x)R'(x)-sR(x)$ to have all $n$ roots in $(-1,1)$, with active contacts every other critical root and $x=-1$ active exactly when $n$ is even. A rotationally packed hypothetical block $1-\rho^k w^k$ contributes only $O(k\rho^k)$ to this equation, so it would not supply the extra interval critical points; arbitrary angular configurations have not been controlled. This is a precise test route, not a theorem yet.

Boundary zeros are now excluded by F017, so negative constructions must use roots strictly inside the disk and nonzero; F003 remains only a near-minimizer warning, already violating C004 for every fixed radius because its small positive roots tend to zero.
<!-- hyra:end-body -->
