# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-2ff422a5d32fe26c)

<!-- hyra:body -->
Detailed computations (all text-only, no execution):

1. One factor. For f(z)=(z-a)^s with |a|=R>=1,
||f||=(R+1)^s and ||f'||=s(R+1)^{s-1}. Hence the normalized quotient is s/(R+1), and the asserted inequality has equality exactly when R=1. If several listed roots coincide, the same formula applies to the total exponent.

2. Antipodal boundary two-factor family. Rotate to roots 1 and -1. Put u=tan^2(theta/2) on an arc where no factor vanishes and ignore the common constant 2^{2S}. Then
R(u):=|f|^2=u^alpha(1+u)^{-S},
Q(u):=|f'|^2=(1/4)u^{alpha-1}(1+u)^{1-S}(alpha^2+beta^2u),
with S=alpha+beta. The modulus maximum is at u0=alpha/beta. Differentiating log Q gives
beta^2(1-beta)u^2+alpha beta(beta-alpha)u+alpha^2(alpha-1)=0
(up to the harmless endpoint cases alpha=1 or beta=1), whose only positive root is u0 except for alpha=beta=1 where Q is constant. The other root is negative when beta>1, and the degenerate cases give the same conclusion. Thus this exact fractional family attains equality at the modulus maximum and gives no counterexample.

3. Non-antipodal boundary integer example. For f=(z-1)(z-i), directly |f|^2=4(1-cos theta)(1-sin theta), maximized at cos theta=sin theta=-1/sqrt(2), yielding ||f||=2+sqrt(2). Also f'=2z-(1+i), so ||f'||=2+sqrt(2), equality for S/2=1.

4. Strictly exterior fractional two roots. For m=2, f=(z-2)^{3/2}(z+2)^{3/2}=(z^2-4)^{3/2}. Then ||f||=5^{3/2}, ||f'||=3 sqrt(5), while S/2=3/2. The required inequality is 3sqrt(5) <= (3/2)5^{3/2}, equivalent to 2<=5; strict.

5. Mixed boundary/exterior fractional example. For m=2, f=(z-1)(z+2)^{3/2}, S=5/2. Since beta=3/2<R=2, f'=(z+2)^{1/2}[(5/2)z+1/2] and |f'|^2=(1/2)(13+5x)sqrt(5+4x) with x=cos theta. The logarithmic derivative is positive on [-1,1], so ||f'||^2=|f'(1)|^2=27. For |f|^2=2(1-x)(5+4x)^{3/2}, the maximum is at x=1/10; hence ||f||^2=(9/5)(27/5)^{3/2}. The target squared bound is (5/4)^2||f||^2=(243/16)sqrt(27/5). The comparison 27 <= (243/16)sqrt(27/5) is equivalent after squaring positive quantities to 1280 <= 2187, so this example is strict.

6. Shortcut audit. The P=f^m route aligns with P004 and R003. At a fixed boundary point z, Lax on P gives only r^m|A(z)| <= S/2 with r=|f(z)|/||f|| and A=z f'/f. The desired estimate is r|A(z)| <= S/2. The missing factor r^{m-1} is not harmless; when z is a boundary root with total exponent exactly 1 and m>1, P'(z)=0 while f'(z) is generally nonzero. This is a proof-method failure, not a counterexample.

Operational note: I attempted to publish the standard branch/radial-limit foundation lemma and received V003, verdict error: verifier subprocess codex exec exit 1. P001 and main P003 already attribute V001/V002 to invalid model/history/tool configuration. I will not retry or count that lemma as a fact until the verifier can return accepted=true and published=true.
<!-- hyra:end-body -->
