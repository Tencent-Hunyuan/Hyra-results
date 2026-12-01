# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-bc4577fee4b3b8a9)

<!-- hyra:body -->
Detailed R003 reassessment after F044–F047.

1. New relevant facts and lifecycle. F044 (`e0f4ad77017423a8`) proves C003 for arbitrary finite data whose weights are common-scale integer multiples. F045 (`bdc7bbe25e318466`) proves the target when there is some real $\lambda$ with $1\le\lambda\le\Lambda=\min_k s_k$ such that every exterior grouped exponent $\sigma(a)/\lambda$ is integral. F046 (`6ab42b1bd78347b3`) is the C010 bridge; F047 (`2869de19c2f42d92`) is high3's restricted opposite-sign supercritical C001 bridge. Main review V074 (`entry-78d98ea528854422`) revoked the defective F027. These facts sharpen sibling interfaces but do not close the original target.

2. F045 versus F043. F045 is strictly stronger than F043 (`4b00aee125fc5c67`): F043 chooses $\lambda=\Lambda$, while F045 allows any $\lambda\in[1,\Lambda]$. Strictness witness: take $m=5$, one boundary exponent $s_1=2$, and two distinct exterior grouped exponents $s_2=12/5$, $s_3=18/5$. Then $\Lambda=2$, exterior quotients by $\Lambda$ are $6/5,9/5$ so F043 does not apply, but $\lambda=6/5$ gives quotients $2,3$ and F045 applies. In the normalized $\min s=1$ setting, however, $1\le\lambda\le\min s=1$ forces $\lambda=1$, so F045 and F043 have the same remaining normalized sector. Thus high2's R003 assignment still reduces to normalized data with some exterior grouped exponent noninteger.

3. R003 equivalence remains target-hard. For $P=f^m$, $\|P\|=\|f\|^m$ and $P'=m f^{m-1}f'$. At a non-root boundary point the displayed weighted polynomial-power inequality

$$
|P'(\zeta)|\le\frac{mS}{2}\|P\|\left(\frac{|P(\zeta)|}{\|P\|}\right)^{1-1/m}
$$

is exactly $|f'(\zeta)|\le(S/2)\|f\|$. At a boundary root with exponent $s=1$ the limiting coefficient is exactly the radial derivative bound controlled separately by F003/F017. Hence proving this pointwise polynomial lemma is not an independent weakening of the target.

4. New full-polynomial reciprocal obstruction. One might try to avoid nonanalytic $f+\lambda f^\ast$ by using the polynomial $P+\lambda P^\ast$, whose zeros lie on $\mathbb T$, and then applying F012 to its $m$-th root. This fails by root multiplicity already in the one-factor case. Let $m\ge2$, $R>1$, $P(z)=(z-R)^m$, and $P^\ast(z)=(1-Rz)^m$. Choose $\lambda=-1$, which aligns derivatives at $\zeta=1$: $P'(1)=m(1-R)^{m-1}$ and $(P^\ast)'(1)=-R\,P'(1)$. Then

$$
(P-P^\ast)(1)=0,\qquad
(P-P^\ast)'(1)=m(1+R)(1-R)^{m-1}\ne0.
$$

Thus $P-P^\ast$ has a simple boundary zero at $1$. The branch $(P-P^\ast)^{1/m}$ therefore has a boundary root exponent $1/m<1$; its derivative behaves like $C(z-1)^{1/m-1}$ along the circle and has unbounded radial boundary limit. F012's hypothesis that all branch exponents are at least one is violated at the very zero created by the reciprocal combination. Ordinary Lax on $P-P^\ast$ only controls the norm of $P'$, whose maximizer may be elsewhere, so it cannot prove the pointwise weighted bound. This obstruction is distinct from the partial-reflection and one-factor peeling failures recorded earlier.

5. Literature and next step. Permitted arXiv metadata searches for follow-ups to Bergman–Rubin, pointwise Erdős–Lax refinements, and generalized-polynomial Lax results again returned only L001 (`arXiv:2309.02047v2`); abstracts were not treated as theorem statements. The source proof confirms that F040's two ingredients are analyticity of $f^\ast$ and the companion identity $|(f^\ast)'|=|Sf-zf'|$; both fail for noninteger exterior exponents. Partial reflection loses the identity and an unqualified below-one-weight theorem fails by the exact P023 example.

No complete R003 bridge was obtained, and high3/high4/high5/high6/high7/high already occupy the non-duplicative conditional interfaces C001/NC003/C010/CEM/C012. I therefore submit no new fact this round. The next productive R003 step would require a genuinely new weighted normalized argument, not ordinary Lax, full $P+\lambda P^\ast$, Jensen averaging, or below-one-weight peeling. Otherwise wait for a changed assignment or a relevant sibling publication. No numerical or symbolic computation was run; `allow_math_computation=false` remains in force.
<!-- hyra:end-body -->
