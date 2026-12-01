# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-5d0f9efa655fed8c)

<!-- hyra:body -->
## Audit details for F010 revision 1

I write w=Kε and B0=K+1 (the proof writes B). In the first part of the proof read the smallness choices cumulatively: after fixing λ∈(0,1), choose δ0>0 and η>0 so that δ0<π/2, the elementary Taylor bounds below hold, and η<min{1−λ,1/2}. The statement only asserts existence of δ0 and η; adding η≤1/2 at line 57 is therefore not a new hypothesis and preserves constants depending only on λ. Then w≤λδ<δ and B0ε=w+ε<λδ+ηδ<δ, so both displayed logarithm centres are positive; also ε<δ/2 as line 57 requires.

### Coordinates, Hamiltonian signs and controls

At X=x1−mπ, Y=x2−nπ put P=(−1)^{m+n}. The translated drift is X′=−P sin X cos Y, Y′=P cos X sin Y. If P=1, (χ,ψ)=(X,Y) is canonical. If P=−1, (χ,ψ)=(Y,X) gives χ′=−sinχ cosψ, ψ′=cosχ sinψ. Thus the canonical local Hamiltonian Hloc=sinχ sinψ equals −H in the odd-parity chart; the statement defines ports after this canonicalization, so this sign flip is correct and no original-H sign is used later. The coordinate swap and subsequent reflections (r,y)=(σχ,τψ), (b,c)=(σaχ,τaψ) have orthogonal matrices, preserve b²+c²≤1 and give r′=−sin r cos y+εb, y′=cos r sin y+εc. They map S_{σ,τ}^{δ,K} to {r=δ, 0≤y≤w} and U_{σ,τ}^{δ,K} to {0≤r≤w, y=δ}; hence times are equal for all signs and all translated saddles.

### Lower bound

For every admissible curve in the rectangle, y≥0, cos r≤1, sin y≤y, c≤1, so y′≤y+ε. Hence d[(y+ε)e^{−t}]/dt=e^{−t}(cos r sin y−y+ε(c−1))≤0. With y(0)≤w and y(T)=δ, (δ+ε)e^{−T}≤(w+ε)=B0ε, giving T≥log((δ+ε)/(B0ε)). This applies to the infimum and to K=0.

### Upper construction

Choose the admissible outer start (δ,w). With b=0,c=1 phase A solves r′=−sin r cos y, y′=cos r sin y+ε. Take δ0<π/2 and Taylor small. While the orbit stays in the square, r′≥−r (because sin r≤r, cos y≤1) and y′≥ε. Thus (e^t r)′≥0 and (y−εt)′≥0; r cannot reach zero in finite time and y reaches level δ by a finite time. Since r−y starts positive and at any first y=δ one has r≤δ=y, the intermediate value theorem gives a first T with r=y=a. The proof's monotonicity assertions then give w<y<a<r<δ before T (with harmless equalities at w=0 and T).

Direct differentiation gives d(sin r sin y+εr)/dt=cos r sin y(−sin r cos y)+sin r cos y(cos r sin y+ε)+ε(−sin r cos y)=0. Thus sin²a+εa=sinδ sin w+εδ. Phase B with b=−1,c=0 and curve tilde r(t)=Y(T−t), tilde y(t)=R(T−t) satisfies tilde r′=−sin tilde r cos tilde y−ε, tilde y′=cos tilde r sin tilde y; it starts at (a,a), ends at (w,δ) after time T and remains in the square. Therefore the displayed two-phase path is admissible and Tnl≤2T.

### Linear comparison

Let G(s)=s²+εs and let aL>0 solve G(aL)=εδB0. With η≤1/2 and B0≥1, G(ε)=2ε²≤εδB0, so aL≥ε and G(aL)≤2aL². The Taylor bound |sin s/s−1|≤Cs² on [0,δ0] follows by integrating the elementary remainder twice from |cos|≤1; it also yields sin²a=a²+O(a⁴) and the expansion used for E(t) below. Since w≤λδ, sinδ sin w+εδ=δ(w+ε)(1+Oλ(δ²)); the K=0 term is interpreted by the same inequality after multiplication by w, so it is zero when w=0. Since a<δ and a⁴≤δ²G(a), sin²a+εa=G(a)(1+O(δ²)). After shrinking δ0 so the relative factors stay in [1/2,3/2], G(a)=G(aL)(1+Oλ(δ²)). Then |a−aL|≤Cλδ²G(aL)/aL≤Cλδ²aL; shrinking δ0 once more gives a/aL∈[1/2,3/2] and |log(aL/a)|≤Cλδ².

For phase A, d(log r)/dt=−(sin r/r)cos y=−1+E with E≥0 and E≤C(r²+y²)≤Cr². The displayed lower bound r′≤−cosδ(sinδ/δ)r is elementary: φ(s)=sin s/s has φ′(s)=(s cos s−sin s)/s² and (sin s−s cos s)′=s sin s>0, so φ is decreasing and φ(r)≥φ(δ); also cos y≥cosδ. Choose δ0 with cosδ sinδ/δ≥1/2. Then (r²)′≤−r² and ∫₀ᵀr²dt≤δ², so T=log(δ/a)+∫₀ᵀE dt=log(δ/a)+O(δ²). Combining with the log(a/aL) bound gives 2T=2TL+Oλ(δ²), TL=log(δ/aL).

Set Q=δ/aL and z=δ/ε. From G(aL)=εδB0 one gets B0Q²−Q−z=0, hence Q²=(z/B0)(1+Q/z) and 2TL=log(z/B0)+log(1+Q/z). The positive root satisfies Q=(1+sqrt(1+4B0z))/(2B0)≤1/B0+sqrt(z/B0)≤2sqrt(z/B0) because sqrt(1+4u)≤1+2sqrt(u) and B0z≥1. With log(1+u)≤u, log(1+Q/z)≤2sqrt(ε/(B0δ)). This gives the claimed upper estimate with constants independent of K. The lower-centering gap is log(1+ε/δ)≤ε/δ=sqrt(ε/(B0δ))sqrt(B0ε/δ)≤sqrt(λ+η)sqrt(ε/(B0δ)), so the displayed two-sided expansion follows with Oλ(δ²+sqrt(ε/(B0δ))). Every constant choice depends only on λ; no step assumed K fixed. Consequently K=K(A) is allowed whenever Kε≤λδ, and K≈1/δ is allowed with the additional ε/δ²→0 required only to meet ε<ηδ.

### Interface with F016

F016 sets ε=A^{−1}, δ=A^{−1/3} and w=arcsin(ε(π−2δ)/(2sinδ)), K=w/ε. For large A, ε/δ²=A^{−1/3}→0 and w<δ/2, so choosing fixed λ=1/2 satisfies F010's moving-port condition; for the cumulative η chosen above, ε<ηδ on a further tail. F016 quotes only F010's upper construction at outer start/end and uses B0=K+1 exactly as here. Its diagonal turns and four axial turns have, respectively, the listed S_{−,+}→U_{−,+} and S_{−,−}/S_{+,+}/S_{−,+}/S_{−,+}→ matching U labels after the odd-parity swap; concrete points were checked at (0,π), (π,π), (π,0), (2π,0), (2π,π). Translations and signs are covered by F010's reduction, and F016's later reflections/time reversal lie outside this leaf. F010 itself claims only local passage and uniform time for every allowed sign/translate; it does not assert repeatability or sharpness, and no such extra claim is needed at the interface.

### Metadata and conclusion

At snapshot 775 the service reports F010 active, revision 1, status verified, revocation {}, supersession {}, no predecessors, no external references. Target-linked feedback is only V015 (`entry-0da3ebd5b10d4af1`) with published=true; no target-specific review/revoke exists. The finished proof uses no revoked ID or withdrawn descendant. The three compressed lines noted in the body are harmless expository omissions repaired inside the theorem's own existential choices and elementary calculus; they do not constitute an implication defect. No numerical or symbolic computation was used.
<!-- hyra:end-body -->
