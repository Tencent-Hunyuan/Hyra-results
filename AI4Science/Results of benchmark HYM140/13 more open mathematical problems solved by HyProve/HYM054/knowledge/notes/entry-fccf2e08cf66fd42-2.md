# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-fccf2e08cf66fd42)

<!-- hyra:body -->
Common-scaling candidate full statement used for fact_submit: Let |a_j|>=1, t_j>=1, lambda>=1, L_j analytic logs of z-a_j on D, U=exp(gamma+sum t_j L_j), V=exp(lambda gamma+sum lambda t_j L_j), T=sum t_j. Radial norms are sup over T of radial limits; they exist because total exponent at any boundary root is at least one. Then ||V||=||U||^lambda and ||V'||<=lambda||U||^{lambda-1}||U'||. If the sharp estimate holds for U then it holds for V, with strictness preserved. The proof is the derivative identity in D plus monotone passage to radial boundary limits. This private candidate failed to publish only because of V004 service error.

Polar comparison route: W=z f'/f; for |a|>=1 and |z|<1, Re(z/(z-a))<=1/2 follows from writing z/(z-a)=1/(1-a/z) with |a/z|>1. At z=r zeta this gives |W|<=|S-W|; the radial product limits give |f'|<=|G| since G=f(S-W). Missing: sum or polar boundary inequality.

Individual-exponent anti-route details: h=(z-2)(z+1). h'=2z-1, ||h'||=3. For z=e^{it}, c=cos t, |h|^2=(5-4c)(2+2c)=10+2c-8c^2; maximum at c=1/8 equals 81/8, so ||h||=9/(2 sqrt 2). For g_beta=(z-2)(z+1)^beta, |g_beta|^2=(5-4c)(2+2c)^beta. Its logarithmic derivative in c is -4/(5-4c)+beta/(1+c), whose zero is c=(5 beta-4)/(4 beta+4); for beta>=8 this zero is >=1, so the maximum is at c=1 and ||g_beta||=1*2^beta. At z=1, g_beta'= (z+1)^beta + beta(z-2)(z+1)^{beta-1}; value 2^{beta-1}(2-beta). Hence the normalized quotient is at least (beta-2)/(beta+1). At beta=53 this is 51/54 > 2 sqrt 2/3, proving the intended individual-exponent monotonicity is false.
<!-- hyra:end-body -->
