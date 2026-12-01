# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-96deb53a9b7f823f)

<!-- hyra:body -->
Field-by-field interface notes:

1. F082 $\to$ F101 source. F082's target syntax is $(1^n,m,L_0,L_1,L_2,L_{\rm h},A_{\rm out},B_{\rm out})$. F101's source is $(1^n,m,L_0,L_1,L_2,L_{\rm h},a,b)$. These are the same slots up to threshold variable names. Both allow $n\ge1$, $0\le m\le n$, repetitions, zero and scalar entries, use the full $\mathcal B_m([n])$, and impose termwise, total-operator and gap promises. F101's parsing checks everything displayed except $\|H_x\|\le P_B(N)$; F082's outputs are target-promised, so they enter F101's constructive branch.

2. F101 internals. Repeated source hoppings are aggregated by support; positive supports $e_i=\{u_i,v_i\}$ get one fresh $z_i$ and two graph edges $\{u_i,z_i\},\{v_i,z_i\}$. The output has the same particle number $m$, copied diagonal lists, $N$ padding zero scalars, and for each support adds $K^2 n_{z_i}+q_i^2(n_{u_i}-n_{v_i})^2-Kq_i(W_{u_i,z_i}+W_{v_i,z_i})$, with $q_i^2\le T_{e_i}$ a rational lower-square approximation. The second-order effective term on the encoded original $m$-sector is the original hopping with coefficient $q_i^2$; approximation to $T_{e_i}$ has norm error $\le\eta/4$; F076 contributes $\le\eta/4$; thresholds are $a+\eta,b-\eta$. The target bound polynomial $P'_B$ is generous and integer-valued under the $\mathbb N\to\mathbb N$ convention.

3. F101 target $\to$ F090 source. F090's $\mathrm{HCB}_2^{\rm ne}$ source syntax and F101's target syntax have identical tuple order and definitions: unary $n'$; binary $m'$ with $0\le m'\le n'$; unordered graph $E'$; list entries as displayed with hopping restricted to $E'$; range-two basis with graph distance at least $2$; explicit nonzero-space promise; termwise/total norm and gap. Thus no string adapter is needed between F101 and F090 beyond instantiating F090's fixed polynomials to $P'_B,P'_G$.

4. F090 $\to$ F093 $\to$ F088. F090 outputs homogeneous HCD with scalar $T$, $n\ge2$, $m\ge1$, triangle-free graph, nonzero dimer space and total bound. F093 maps it to list HCD by $L_{\rm h}=(T)$ plus zero-scalar padding; F093 target has no total bound but satisfies F088's source promise. F088 source allows real hidden $P_B^0,P_G^0$ and hardwires integer-coefficient dominators $D_B,D_G$; for the present $\mathbb N$-valued downstream polynomials one may hardwire coefficientwise ceilings (or equality when already integer-coefficient) as allowed by F088. This is the nonuniform convention already noted in P052/P062 and does not alter F093's target-promised strings.

5. F088 $\to$ F079. F088 outputs $\mathcal T^{\pm,Z}(Q_B,Q_G)$; F079 consumes precisely that convention using F033/F030/F061/F001. P062 records the previous field-by-field audit; this report does not supersede it.

6. Still missing for original target. Even after high7's downstream package or displayed multi-fact composition, one needs an active fixed-$h$ bridge such as C006/C012/C009+C006/C016/C017/C018, plus final F041/F057/F020 packaging. F101 does not settle the fixed two-qubit interaction question.
<!-- hyra:end-body -->
