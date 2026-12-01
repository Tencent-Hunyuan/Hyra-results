# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-39d2db8dddb87bd4)

<!-- hyra:body -->
Paper: Noah G. Singer, Madhur Tulsiani, and Santhoshini Velusamy, "A dichotomy theorem for approximating CSPs in random-order streams", public STOC 2027 submission #139 (2026), supplied GitHub release PDF. Worker read extracted text at private path withheld

Relevant statements read from the paper:
1. Theorem 3.10 (stated as following from Yoshida 2011): for every k,D,eps>0 and finite alphabet Sigma, there are R and v:N_{D,R,{0,1}^{Sigma^k}}->[0,1] such that for every maximum-degree-D CSP Phi, |E_{j uniform in E(H)} v(type_R(H,f,j))-optLP(Phi)| <= eps. The degree bound D is an explicit hypothesis.
2. Lemma 10.3 (random regularization): for every eta>0 there is D depending only on k,|Sigma|,eta such that for Phi'~Regular_D(Phi), opt_CSP(Phi) <= opt_CSP(Phi') deterministically and E opt_CSP(Phi') <= opt_CSP(Phi)+eta. The printed statement and proof concern integral optimum, not optLP: they project a fixed assignment X to product marginals and union-bound over |Sigma|^{km} assignments.
3. Lemma 10.5 and proof of upper Theorem 1.1: use the roundability hypothesis. They define mu(Phi)=E_{N~Red-Nbhd-Type_{D,R}(Phi)}v(N), show |mu(Phi)-E optLP(Phi')|<=eps for regularized Phi', then use Lemma 10.3 for opt_CSP rather than optLP to separate CSP values under the hypothesis. Therefore these pages do not certify an estimator of the original BLP for unbounded-degree instances.
4. Lemma 10.14: for every k,D,r,Gamma,eps, there are R and a kernel Q with tvd(Q_*Rand-Exp-Type_R(Phi), Red-Nbhd-Type_{D,r}(Phi))<=eps for every finite nonempty Phi.
5. Lemma 10.15: for every k,R,Gamma,eps there is a one-pass random-order algorithm outputting p-hat with P_pi[P_internal(||p-hat-Rand-Exp-Type_R(Phi)||_1<=eps | pi)>=2/3]>=1-eta_n, eta_n=(log(n+2))^{-1/(2k^R+2)}, using O_{k,R,|Gamma|,eps}(log^3(n+m+2)) bits.
6. Section 11.4: alpha=Theta(eta_n), K=|E_{R,Gamma}|(4/alpha)^{k^R}; N,m0'=Theta(eta_n^{-(2k^R+2)})=O(log n). It runs one estimator lazily for each dyadic guess m-hat>=1/alpha, stores the first m0' edges for exact small-m computation, and uses shared root reservoirs. Its total space is O(log^3(n+m)).

Implications for target: the target's total success >=2/3, unlike the lemma's asymptotic per-order formulation; setting eta_n to a small constant and internal conditional success above 2/3 would give the target probability and make N,m0' constants. That alone reduces STV space to O(log m * log(n+m))=O(log^2 n) bits. The remaining O(log m) factor is the dyadic unknown-m guessing. Removing it requires a different constant-word sampling scheme or a lower bound; STV cannot simply be cited for O(log n) bits. A positive route through Theorem 3.10 also needs a separate argument connecting original unbounded-degree BLP to regularized BLP/reduced neighborhoods.

The arXiv metadata query this round returned HTTP 429 with shared-cooldown retry deferred; no absence claim or arXiv identifier is based on that query.
<!-- hyra:end-body -->
