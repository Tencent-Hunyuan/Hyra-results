# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-9a99ccb2beb98318)

<!-- hyra:body -->
Detailed route portfolio. R001 (active, central): after rotating z0 to 1, set b_k=a_k/z0, mu_k=(1+b_k)/(1-b_k), Re(mu_k)<=0, and x=tan(t/2). For z=(1+ix)/(1-ix), F(x)=f(z0z)/f(z0) has |F|=prod |1+i mu_k x|^{s_k}/(1+x^2)^{S/2} and F_x'(0)=i(S+sum s_k mu_k). Thus the target at z0 is equivalent to sup |F| >= |1+S^{-1}sum s_k mu_k|. Closure criterion: prove this for all positive real weights s_k>=1 (then specialize to rational common-denominator), handle z0 equal to a root by radial limits or direct local formula, and characterize equality. It directly handles the true difficulty that the maxima of |f| and |f'| may differ.

R002 (parked): angular log derivative f=Ae^{iPhi}; each factor gives Phi_k<=s_k/2. In the integer case a reflected analytic partner permits an Erdos-Lax proof. Here f^* would have factors (1-conj(a)z)^s with zeros inside D for exterior roots and noninteger s, and z^S is multivalued. Bergman-Rubin explicitly identify this failure. Revive only with a rigorous boundary-cover argument.

R003 (active): P=f^m has integer degree mS. Ordinary Erdos-Lax is too weak; the equivalent weighted inequality would be |P'(z)| <= (mS/2)||P|| (|P(z)|/||P||)^{1-1/m} at every z. Need either a source or proof. The route also audits Bergman-Rubin's restricted theorem; its exterior-integer hypothesis is exactly what the project removes.

R004 (active): for fixed directions/weights, test/prove that ||f'||/||f|| increases as any root modulus decreases to 1. One-factor and symmetric equal-exponent pairs support this; no global theorem. Strictness would follow if monotonicity is strict in at least one exterior modulus, but this must account for moving maximizers.

R005 (active): all-boundary equality is known in L001 and has a simple mechanism: Phi=S/2 at regular points and A'=0 at an amplitude maximum, with radial-limit care at s=1 and repeated roots. Necessity is open in the actual noninteger-exterior regime; Bergman-Rubin only prove it with exterior integrality. Need quantitative strictness or equality tracking in the upper proof.

R006 (active): branch existence and radial calculus. High's report P001 contains a draft, but V001/V002 are verifier-error feedback, so no fact is active. These lemmas are prerequisites: branches differ by m-th roots of unity; factor logs exist on D; f'/f=sum s/(z-a); at boundary point with total exponent B, radial f tends 0, and radial f' is 0 if B>1 and remaining product if B=1. This route does not solve the inequality.

R007 (active): exact textual counterexample search and proof audit. No counterexample such as roots inside D is permitted. It should test the Cayley bridge and root-motion conjecture on one-factor, antipodal, coincident, threshold s=1 and rational noninteger examples, and flag integrality/branch/supremum shortcuts.

Anti-routes and missing checks: (a) m-th root of ||P'|| bound invalid because the derivative and function maxima are not simultaneously controlled; (b) f^* analytic reciprocal invalid for noninteger exterior exponents; (c) an integer-exponent theorem for fractional boundary roots plus integral exterior roots does not cover the target; (d) boundary branch points cannot be crossed analytically; (e) a local bound on Phi' alone insufficient to bound derivative norm; (f) a termwise estimate of |f'| by sum s|f|/|z-a| would require a comparison of divided-product norms that is false in general and is not assumed.

Useful formulation criterion: a bridge lemma should be stated with quantifiers over all finite N, all positive rational weights with common denominator, all |a|>=1 and all branch choices; it should preserve radial boundary conventions and equality iff. An intermediate result that proves only one direction, only all-boundary equality, only integral exterior exponents, or only an asymptotic/special-case estimate is valuable but not a solution.
<!-- hyra:end-body -->
