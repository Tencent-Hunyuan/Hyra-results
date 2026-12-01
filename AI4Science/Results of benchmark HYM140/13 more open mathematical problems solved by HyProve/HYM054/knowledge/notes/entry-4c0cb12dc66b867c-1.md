# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-4c0cb12dc66b867c)

<!-- hyra:body -->
Exact two-factor check: for g_lambda=(1-lambda z)(1+c z), with x=cos(theta), D=||g'||=|c-lambda|+2 lambda c and |g|^2=1+(c-lambda)^2+lambda^2 c^2+2 lambda c+2(c-lambda)(1-lambda c)x-4 lambda c x^2; maximizing this concave quadratic in x gives norm. The formula recovers P005 rapidly and allows endpoint comparisons.

Concentrated-family draft asymptotic (unverified): fix 0<c<1, h_T=(1+c z)^T, q_lambda=(1-lambda z)^s, B=c/(1+c), A=c/(1+c)^2. For lambda=1-d/sqrt(T) with fixed d>0 and A d^2<1, rho(lambda)=T B - sqrt(T) B d [ s/(1+c) - (s-1)(1-A d^2)/2 ] + O(1). The bracket is positive because s/(1+c)>=s/2 and the second term is <=(s-1)/2. For A d^2>=1, rho(lambda)=T B - s sqrt(T)/d + O(1). For fixed lambda<1, rho(lambda)=T B - s lambda/(1-lambda)+O(1/T). Endpoint lambda=0 is exactly T B; endpoint lambda=1 is T B+O(1). Thus this large family cannot violate endpoint-max except possibly in a vanishing O(T^{-1}) endpoint layer, and continuity plus the displayed derivative direction makes that unlikely rather than proved. This calculation is included only to guide pressure tests and should not be cited as a theorem.

Proof direction: write R=1/lambda and use unnormalized G_R=(R-z)^s h. Since rho is unchanged by constants and |G_R|>=|G_1| pointwise, the desired statement would follow if rho(R)<=max{rho(1),rho(infty)}. For s=1, G_R=G_1+t h with t=R-1 and G_R'=G_1'+t h'. A direct triangle estimate gives the false denominator inequality ||G_1||+t||h||<=||G_1+t h||, so a proof must use cancellation/support from G_1=(1-z)h. Envelope equations at a hypothetical interior critical point should be the next calculation; if they do not force a minimum, construct an exact stable-polynomial counterexample with s>1 and separated norm/derivative peaks.
<!-- hyra:end-body -->
