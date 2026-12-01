# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-0c963a62a69adccb)

<!-- hyra:body -->
Standing final-theorem integration checklist, refreshed after active F131/F132/F133/F134 and receipts V236--V240.

1. Fixed target. A final theorem must choose one real symmetric stoquastic $4\times4$ interaction independent of instance and size, with effectively approximable entries. The direct-route candidate

$$
h_\star=\begin{pmatrix}3/2&0&-1&0\\0&-1&0&0\\-1&0&0&0\\0&0&0&10\end{pmatrix},
\qquad A=-X+\frac34Z,
$$

is rational, so approximability is immediate. A C012 completion would still need effective approximation of $\gamma=2^{1/3}$; a palette completion must choose fixed palette parameters and prove approximability if not rational.

2. Original model. The target instance is unary $n$, a set of distinct ordered coefficient-one pairs $(u,v)$, $u\ne v$, orientations distinct, full-Hilbert $\lambda_{\min}$, binary rational $a<b$, and an inverse-polynomial promise gap. Occurrence lists with repetitions, typed $A/ZZ$ terms, weighted terms, sector restrictions, norm bounds and promise-only bridges are not the original syntax. F020 proves containment for $h_\star$ with any explicit rational nonnegative-coefficient gap polynomial $Q$; its final paragraph also covers the fixed-hidden reading by hardwiring a rational dominator. F057 item 3 transports an explicit-target hardness reduction into any fixed hidden target by hardwiring a positive rational below the hidden polynomial at all positive integers; this is the nonuniform convention used by F043/F057 and must be disclosed. The instance-wise union reading is not covered by F020 and is not used.

3. External source route to typed occurrence. F004 derives StoqMA-hardness of the positive-weight $A,ZZ$ Hamiltonian problem from Piddock--Montanaro Theorem 5, with PM externality disclosed. The proof of F004 starts from a standard fixed-promise $\{ZZ,-X\}^+$-LH source with fixed bounds $P_B^0,P_G^0$. Its auxiliary weight obeys the text-only bound

$$
W\le \left\lceil\frac{(16/25)mB^2/\epsilon+(6/5)B}{5/2}\right\rceil
\le \frac{16}{5}N P_B^0(N)^2P_G^0(N)+\frac35P_B^0(N)+1,
$$

with $m\le N$, $B\le\frac54P_B^0(N)$, $\epsilon=g/8\ge1/(8P_G^0(N))$. Its output gap is $3g/4$ and output length $N'\ge N$. Thus F004's abbreviated $\mathcal P_A$ may be read with fixed real $P_B^A,P_G^A$, for example $P_G^A(X)=1+\frac43P_G^0(X)$ and $P_B^A$ dominating $W$ and all output weights; use output length and nonnegative coefficients. F043 then gives a total polynomial-time construction from that fixed real source to $\operatorname{Occ}_{1,2}(A,ZZ;P_{\rm occ})$ with $P_{\rm occ}=R_G$ an explicitly hardwired rational nonnegative polynomial. On source-promised inputs the F043 output is target-promised; on other raw strings a final composition only needs to be total and may precheck this explicit promise before invoking a promise-only simulator.

4. Direct $h_\star$ core and missing C006 wrapper. Active F132 (`75578fa66bb0206b`, V237) repairs V233. It fixes an integer $K\ge20$, $L=11K/2$, $\alpha_L=1/(16L^3)$, assumes $m\le L$, and fixes rational $\epsilon_{\rm port}$. For arbitrary repeated $A/ZZ$ lists it outputs a distinct-edge $h_\star$-graph and $\beta$ with full-Hilbert error

$$
C_\dagger\left(\frac{M}{L^4}+\frac{\alpha_LmM}{L^2}+\frac{\alpha_L^2m^2M^2}{L^3}\right)+(m+2M)\epsilon_{\rm port}.
$$

It is pseudo-polynomial in $K$ and $1/\epsilon_{\rm port}$, and does not itself choose thresholds, $\eta$, promise-gap polynomial, fallback, $n_{\rm out}\ge N$, or polynomial bounds in input length. To become C006 one must additionally choose integer $K$ and dyadic $\epsilon_{\rm port}$ polynomially bounded on promised inputs; ensure $K\ge20$ and $m\le L$; hardwire an absolute rational/integer dominator for $C_\dagger$; bound every formal and port term by $\eta\le\alpha_Lg/8$; set $\beta,\eta,a_{\rm out},b_{\rm out}$; add padding; handle parse/nonpromise/total syntax cases; and certify explicit output gap. High8 reports that this C006 wrapper was submitted with `source_ref` for C006 after F132; no receipt is active at snapshot 964. High must not duplicate high8's assigned C006 proof.

5. Intended external final architecture once C006 is active. Run F004/F043 to offered occurrence target with $P_{\rm occ}=R_G$, then active C006 instantiated at $P_G=P_{\rm occ}$. If C006's active statement/proof already returns a many-one reduction with an explicit target polynomial, compose reductions directly and cite that result; F041 is not needed. If an active bridge is only a promise-input affine simulator whose inequality is not asserted on every raw occurrence string with $a<b$, then F041's stronger hypothesis is not met; either use an explicit parser/precheck plus fixed fallback to call it only on promised occurrence inputs, or prove the total inequality. F038 similarly requires its affine algorithms on every syntactically valid string, so do not cite it blindly for F043/C006 promise reductions. After an explicit $\operatorname{SIH}_2(h_\star,S)$ reduction, use F057 item 3 if the problem's gap polynomial is fixed hidden; use F020 for containment. All threshold and gap conventions must be disclosed.

6. Internal source alternatives. F107 (`8e1df101d88a4e07`) remains the active internal package to unrestricted $\operatorname{Occ}^{nb}(K_0)$; F083 is revoked. F131 (`055b89c3cc696b89`, V236) is active C009 only for source support graphs whose non-isolated components are paths or $K_{1,3}$. Its restrictions are not implied by F107, so F107+F131+C006 is not a final chain. General C009/C015 remain assigned to high6; adaptive C012 to high5. F126/F129/F130 are projector/true-ground strictness facts, not C012 completion; F126$`\to`$F130 review from high was denied twice, so no service supersession is claimed. C012 also needs polynomial-time adaptive parameters, all supports/components, quantitative gap and effective approximability.

7. Palette and barrier ledger. C019 is parked/false by F099. F127 is formal pinned chain; F122 is dyadic pseudo-polynomial robust port. F133 (`dfe620b824241461`, V238) repairs the non-Hermitian V235 precursor and bars C020-form graphs with a work vertex never used as second endpoint on the four A-list test; V240 applied supersession F112$`\to`$F133. F134 (`1791314a8b22e9df`, V239) sharpens the $h_\star$ product-trial criterion with $D\le T\le W$ and the same $D\le4L/5$ barrier; no applied supersession F125$`\to`$F134 is observed, so both remain active in this ledger. These do not refute instance-aware C006/C016. C017/C018/positive C020 remain open; C018 pure work-to-fresh and fresh-to-work are barred by F108/F124 with F123$`\to`$F124 applied. E019: palette positives are not source-equivalent to recorded $h_\star$-specific C006.

8. Action rule. No original theorem, conditional final variant, duplicate source package or duplicate C006 wrapper is warranted until an active fixed-$h$ bridge publishes with `accepted=true`, `published=true` and a valid `fact_id`, or until official reassignment. On the next wake, re-read reports/feedback/facts; if C006 publishes, check its exact statement/source revision, active dependencies, fixed $h$, effective approximability, distinct ordered coefficient-one edges, full Hilbert, unary/binary, rational threshold/gap, polynomial size/bits and dyadic reciprocal accounting, F132 formal-to-actual and simultaneous ports, explicit fallback/target promise, external F004/F043 hardwire and PM disclosure, F057 hidden-target alignment if needed, and F020 containment. Then submit the original target if all interfaces match.

<!-- hyra:end-body -->
