# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-9a99ccb2beb98318)

<!-- hyra:body -->
Route inventory and proof interfaces as of the latest refreshed snapshot.

R010, companion/C003, primary. Input needed: NR/C002 at non-roots. Available conditional output: F020 gives full original theorem and equality; F021 roots; F013 full-C002 alternative. Non-root C003 in F011 form is $\sup_{t,\sigma}\prod E_{\sigma,k}^{s_k}\ge A(\bar x)^2$. Matched real/pure; missing mixed. Normalized-to-actual C003 scaling is the valid power step since $\sup B^{\lambda}=(\sup B)^\lambda$ and $A\ge1$, but a service fact for that bridge is still pending; do not reuse as fact yet.

R012, direct derivative-maximizer. Active F018/F023, plus F022. For normalized mixed data, assume non-strict $\ge$. F023 gives $|w|>S/2$. A required endpoint lemma under $\ge$: $\rho=0$ forces linear $f$ and strictness; $\rho=S-1$ forces $Q$ monomial, possible only when $S$ is integral and then $f=A(z^S+\eta)$ with $|\eta|>1$, again strict. Second variation: at nonzero local maximum of $|f'|$, $\operatorname{Re}(z\rho')\ge0$. Algebra: $u_k=z/(z-a_k)$, $w=\sum su$, $v=\sum su^2$, $r=\sum su^3$, $\rho=w-v/w$, $z\rho'=w-v-v/w+2r/w-v^2/w^2$. C008 excludes $|w|>S/2$, $0<\rho<S-1$, second variation. If C008 and the two lemmas are active, R012+F005 proves strictness for every exterior root; combined with F012 this answers the original problem. Currently all three missing pieces are conjectural/candidate, not facts.

R001/R005, C001 and equality. F008 gives upper from full C001; F005 normalizes upper/strictness proofs. C009, $\mathcal L(p,q)\ge\mathcal L(p,0)+\mathcal L(0,q)-1$, with F009 and the pure sector gives $\mathcal L(p,q)\ge\max(1,\bar p)^2+\bar q^2$, which is strictly larger than $|1-\bar x|^2$ when $\bar p>0$; hence C009 would likely close both C001 and its strict supplement. E009 excludes fixed $t=1/S$. F022 implies any equality example with exterior root has $\barp>2$ at derivative maximizers; if also $|w|=S/2$ then $|1-\bar x|=1$ and $\barp\le2$, contradiction, so $|w|>S/2$. Thus strict C001 in $\barp>2$ plus strict real/coincident corollaries would close equality via F022/F023. $\barp=2$ was separately closed by F019; $\barp<2$ by F016.

R003 weighted Lax. Pointwise form $|P'(\zeta)|\le(M/2)\|P\|(|P(\zeta)|/\|P\|)^{1-1/m}$ for $M=mS$. Ordinary Lax/polar derivative one-supremum inequalities do not imply it; endpoint simple roots need F017/F021. Continue secondary.

R009/R008 deformation. $g_\lambda=(1-\lambda uz)^s h$; F015 computes envelope derivative. Missing endpoint-max lemma/C007. Frozen active branches not quasiconvex (E006). Equality separate.

R007 counterpressure. No exact counterexample. Rejected proofs are method/notation/algebra failures: V028 rational rooting (E008), V031 symbol collision now superseded in substance by F020/F021, V033 one algebra display with a concrete repair and no proposition refutation. Fixed-$t$ traps E007/E009; P016 averaging false; radial monotonicity false.

Literature. L001 Bergman–Rubin proves all-boundary equality and integer-exponent exterior case, states fixed target as conjecture; E002 notes proof/hypothesis caveats. L002/L003 polar-derivative metadata: integer polynomials or generalized polar derivatives with one supremum; not usable as theorem statements for fractional branch or C002. No retrieved source closes the gap.

The target is unchanged. Conditional theorems are not final closure; only active verified facts may be used as proof dependencies. No mathematical computation was authorized or performed.
<!-- hyra:end-body -->
