# Verified proof

[Back to knowledge](../../KNOWLEDGE.md#fact-10618fdbcdb4d0ca)

<!-- hyra:body -->
Proof. First, all displayed generators are homogeneous. For Lambda_a, if u,v in P then | |v|u | = |v| |u| = |u| |v| = | |u|v |; for R this is the hypothesis. Hence every pair in ~ has equal degree.

The number B is positive by construction. Let T and B be the numbers displayed in the statement; they are copied exactly from F047 (`9ef27ed84bab77a6`). F047 proves that if x,y in P and |x|=|y|>=T, then x ~_Lambda y. Also B*m>=T: if B is the ceiling of T/m this is immediate, and if B=1 because T/m<=1 it is also immediate. Now fix r>=B. For every i and every t_i in P with |t_i|=r a_i, we have r a_i >= r*m >= B*m >= T. Since |r e_i|=r a_i, F047 gives t_i ~_Lambda r e_i. Because Lambda_a is contained in ~, t_i ~ r e_i. Therefore the exponent-r condition E_r(D) holds for every r>=B without even using preservation of R.

For r in Np, E_r(D) as displayed is exactly the r-fibre part of condition (E) in F026 (`de63edbd5d763cc7`). Thus F026 applies and gives that S=P/~ is a nonempty finitely generated commutative idempotent-free semigroup and that S is Lesokhin iff E_r(D) holds for every r in Np. By the preceding paragraph all r>=B are automatic, so this full condition is equivalent to E_1(D) together with E_fin(D), where E_fin(D) means E_r(D) for every 2<=r<B.

It remains to replace E_1(D) by the explicit degree-one witnesses. This is where the standing 2-normalized assumption is used. The statement explicitly assumes that [e_1],...,[e_k] are pairwise distinct product-indecomposable elements of S, and it already assumed gcd(a)=1 and finite homogeneous R. These are precisely the hypotheses called normalized in F043 (`ac7260a8268b06fe`) after its primitive-weight assumption. Under the notation of the present statement, E_1(D) is exactly F043's T_1(D), and P_1(D), S_1(D), R_1(D) are exactly the three conditions displayed there. Hence F043 gives E_1(D) iff P_1(D), S_1(D) and R_1(D).

Combining this with the F026/F047 reduction yields both announced equivalences for every 2-normalized D: S is Lesokhin iff E_1 and E_fin, and iff P_1, S_1, R_1 and E_fin. The range 2<=r<B is finite because B is an explicit positive integer formed from k and a only; when B<=2 it is empty. This proves the theorem.
<!-- hyra:end-body -->
