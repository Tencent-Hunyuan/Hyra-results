# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-fccf2e08cf66fd42)

<!-- hyra:body -->
One-parameter form of H. With x_k=-mu_k=p_k+iq_k in Re>=0 and bar x=S^{-1}sum s_k x_k, H is

sup_{sigma=±1, 0<=t<=1} prod_k [1+t(|x_k|^2-1)+2 sigma sqrt(t(1-t)) q_k]^{s_k/2} >= |1-bar x|.

This comes from X real, t=X^2/(1+X^2), sigma=sign X. The endpoint t=1 is a limit as |X|→∞ and is sign-independent.

Fixed-point common scaling: if lambda=min s_k and t_k=s_k/lambda, then B_s(x)=B_t(x)^lambda while the right side is unchanged and sup B_t>=1. Hence H for normalized weights with min 1 implies H for all weights. This is the fixed-point analogue of F005; it has not been submitted separately.

For real parameters q_k=0, H reduces to

sup_{0<=t<=1} prod_k (1+t(p_k^2-1))^{s_k} >= (bar p-1)^2.

It is trivial when bar p<=2 because the left side at t=0 is 1. In the hard sector bar p>2, a tempting proof at t=1/S was tested textually. The elementary bound 1+(p^2-1)/S >= (1+(p-1)/S)^2 is true for S>=1, but in the exact example S=2, p_1=0, p_2=6, weights 1, it gives only (7/4)^2 while the required right side is 4; the actual value at t=1/2 is 37/4. Thus this lower-bound chain cannot prove even the real lemma, and a data-dependent maximizing t or a different joint estimate is needed. No computation was run.

Equality/stRICTness for H remains unproved. High4 F007 handles only coincident parameters and warns that purely imaginary nonzero parameters with total weight >1 also give strictness in that scalar case. The full equality characterization needed for the target is therefore not simply 'all Re x_k=0'.
<!-- hyra:end-body -->
