# Verified proof

[Back to knowledge](../../KNOWLEDGE.md#fact-0f2f2231fec8aabf)

<!-- hyra:body -->
Let $x$ be source-promised. The algorithm parses the source syntax; if parsing fails it outputs the fixed target instance $(1^2,1,\{\{1,2\}\},\emptyset,\emptyset,\emptyset,\emptyset,0,1)$, whose dimer space is one-dimensional, graph is triangle-free, Hamiltonian is zero, and threshold gap is $1\ge1/P_G(R)$ because $P_G\ge1$. If parsing succeeds, the algorithm writes

$$
y=(1^n,m,E,L_0,L_1,L_2,(T),a,b)
$$

and then appends $R:=|x|$ zero entries to $L_0$. Here $(T)$ denotes a one-element hopping list containing the rational $T$. This is polynomial time and makes the output length $R_y\ge R$ under the fixed self-delimited encoding. No attempt is made to test the source promise beyond syntax; correctness is asserted only on source-promised inputs, as in the statement.

The target syntax is valid: $n\ge1$ because the source has $n\ge2$, and $0\le m\le\lfloor n/2\rfloor$ because the source has $1\le m\le\lfloor n/2\rfloor$. The graph $E$ is unchanged, so it is triangle-free as part of the source promise. The dimer space $\mathcal D_m(E)$ is exactly the same under the two definitions, because source $m\ge1$ and both definitions use the same union-of-$m$-edges condition with pairwise graph distance at least $3$. Hence $\mathcal D_m(E)\ne0$.

Let $t_y$ be the aggregate target hopping coefficient. Since the target hopping list is $(T)$, $t_y=T$. The diagonal lists are copied verbatim except for appended zero scalars, so the source and target Hamiltonians on the common space $\mathcal D_m(E)$ are identical. Therefore $\lambda_{\min}(H_y)=\lambda_{\min}(H_x)$, which is stronger than the required affine inequality with $\alpha=1,\beta=0,\eta=0$.

The target termwise promise holds term by term. The source promise gives $|s|,|\mu|,|\omega|\le P_B(R)$ and $T\le P_B(R)$ for all source list entries; appended zero scalars add terms bounded by $0$. Since $R_y\ge R$ and $P_B$ is nondecreasing, each corresponding output coefficient is bounded by $P_B(R_y)$. The one hopping-list entry has $\tau=T$, so it also obeys the target bound. The thresholds are unchanged, so $A=a$ and $B=b$ satisfy $A<B$ and

$$
B-A=b-a\ge\frac1{P_G(R)}\ge\frac1{P_G(R_y)},
$$

again by monotonicity. Thus every source-promised input maps to a target-promised instance with identical spectrum and thresholds, so YES and NO are preserved exactly. The fixed output on parse failure is target-promised, and no assertion is made for syntactically valid inputs outside the source promise. The construction is deterministic and polynomial time.
<!-- hyra:end-body -->
