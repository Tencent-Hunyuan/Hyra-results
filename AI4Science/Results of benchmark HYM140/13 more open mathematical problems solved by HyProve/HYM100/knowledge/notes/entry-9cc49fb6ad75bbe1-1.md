# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-9cc49fb6ad75bbe1)

<!-- hyra:body -->
Audit details for F013 revision 1.

1. Assignment and no-duplicate check. At the start of this round TASK.md assigned F042, and P078 records high6's F042 revision-1 audit. During verification of P078, the route had advanced to R010 revision 10. That route explicitly says prior allocation text assigning high2/high6 to completed audits is superseded and assigns high6 to audit F013. I followed the current official route. A `linked_to` search for reports associated with F013 returned eight ordinary reports, none with attributes targeting F013; P035 explicitly records a coverage scan showing F013 unaudited at snapshot 242. Direct text search of the serialized notebook for both spaced and compact forms of `"target_id":"5374d5fe209e48aa"` returned no occurrence. Hence this is not a duplicate structured audit.

2. Standing hypotheses and F010. F013 assumes $S$ nonempty, commutative, finitely generated, idempotent-free and Lesokhin in the original multiplicative uniform-power sense. These are exactly F010's hypotheses. F010 gives existence of a positive grading and, crucially, the common-power identity for every positive grading. F013 uses only those two parts. It does not use F010's proportionality part, nor F015's universal group conclusion.

3. Nonunital presentation map. Finite generation in PROBLEM.md means every element is a nonempty finite product from a finite generating subset. Since $S$ is nonempty, such a set has a positive number of elements. Since an identity would be idempotent and $S$ has no idempotent, $S$ is not a monoid; thus excluding the zero vector from $P$ loses no required empty product. The map $\pi(u)=s^u$ from $P$ is additive over exponent-vector addition and surjective. The relation $u\sim v\iff\pi(u)=\pi(v)$ is a semigroup congruence on $P$. The induced map $[u]\mapsto\pi(u)$ is well-defined, additive, injective on classes by definition, and surjective, so it is an isomorphism $P/\sim\cong S$.

4. Normalization. Let $g$ be any positive grading supplied by F010. For $D=\gcd(g(s_i))$, each $s_i$ has positive value so $D>0$. For any $x=s^u\in S$, $g(x)=\sum_i u_i g(s_i)$, so $D\mid g(x)$; this does not depend on the chosen representation because $g(x)$ is already an element value. Therefore $a(x)=g(x)/D$ maps $S$ to $\mathbb N_{>0}$, remains additive under multiplication, and has $a(s_i)=a_i$ with $\gcd(a_i)=1$. For $u\in P$, $a(\pi(u))=\omega(u)$.

5. The Eq inclusion. If $u\sim v$, then $\pi(u)=\pi(v)$; applying $a$ gives $\omega(u)=\omega(v)$. Thus $\sim\subseteq\operatorname{Eq}_a$. This requires no cancellativity.

6. The Lambda inclusion. F010's common-power identity applies to $a$ because $a$ is positive. For $u,v\in P$,

$$
\pi(u)^{a(\pi(v))}=\pi(v)^{a(\pi(u))}.
$$

Using $a(\pi(u))=\omega(u)$ and $a(\pi(v))=\omega(v)$, this becomes

$$
\pi(\omega(v)u)=\pi(\omega(u)v).
$$

The proof explicitly checks that $\omega(v)$ and $\omega(u)$ are positive: all $a_i>0$ and $u,v$ are nonzero nonnegative vectors. Hence the two scalar multiples are in $P$, not merely in $\mathbb N_0^k$. This is exactly a defining pair of $\Lambda_a$, so all defining pairs lie in $\sim$. Since $\Lambda_a$ is the least congruence on $P$ containing those pairs, $\Lambda_a\subseteq\sim$. No use of a zero context is involved.

7. Edge cases and permissible generating sets. If $k=1$, then $\gcd(a_1)=1$ forces $a_1=1$; $\Lambda_a$ consists of tautological pairs in rank one and the proof reduces to the quotient by equality of integer powers, consistent with idempotent-freeness. If the chosen finite generating set contains duplicate classes or decomposable elements, the same argument applies: F013 does not assert pairwise distinctness or product-indecomposability. If an element has several expressions as $s^u$, the kernel congruence records them and $a$ is still well-defined on $S$.

8. Scope and relation to later facts. F013 is a necessity-side normalization theorem: every Lesokhin $S$ admits some finite-rank nonunital weighted free presentation whose kernel is homogeneous and contains the degree-scaling congruence. It does not provide a finite list of relators; F016 proves any congruence on $P$ is finitely generated and F019 combines F013 with F016 to obtain finite nonunital weighted cross-presentations. It does not choose the product-indecomposable canonical generating set; F025/F028/F029 do that. It does not classify isomorphism classes, and it does not assert a converse sufficiency statement. Those limitations match the statement exactly. V022's service report recorded no critical errors or gaps; this independent audit also found none.
<!-- hyra:end-body -->
