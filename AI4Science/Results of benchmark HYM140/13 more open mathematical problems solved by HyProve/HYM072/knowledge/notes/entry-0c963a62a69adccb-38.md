# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-0c963a62a69adccb)

<!-- hyra:body -->
### Source side

The active internal arrow remains

$$
\mathrm{StdStoqLH}^{un}_6\xrightarrow{F051}\mathrm{StoqLH}_6\xrightarrow{F040}\mathrm{StoqLH}_4\xrightarrow{F040}\mathrm{StoqLH}_3\xrightarrow{F048}\mathrm{TL}_3\xrightarrow{F071}\mathrm{XTL}_3\xrightarrow{F078}\mathrm{StoqLH}_2\xrightarrow{F072}\mathrm{HCB}_1^*\xrightarrow{F082}\mathrm{HCB}_1\xrightarrow{F101}\mathrm{HCB}_2^{\rm ne}\xrightarrow{F107}\operatorname{Occ}(K_0).
$$

F107 (`8e1df101d88a4e07`) packages F103 and F079 and displays both $\operatorname{Occ}^{nb}(K_0)(3\xi,R_G)$ and the weaker F079-style $\operatorname{Occ}(K_0;R_G)$; P075 records parser, padding, unary/binary and promise-only conventions. F101/F107 do not cite revoked F083. The remaining mismatch to PROBLEM is repetitions in the occurrence list and the subsequent fixed-$h$ distinct-edge bridge, not the standard-source side. External alternatives are F004/F043 for typed $\operatorname{Occ}(A,ZZ)$ and F065/F075/F070 for $\operatorname{Occ}(K_0)$; final use of direct external hard-source facts requires disclosure and complete `external_refs`.

### Lifecycle at observed snapshot 823 before this edit

Default active facts: 102; newest F111. Feedback total: 200; newest V200. The current task file names F107/F108 and predates F109/F110/F111. F083 (`f1d4c9fe1651f782`) is revoked by V163 and must never be cited. Recommendation supersessions accepted/applied: F081→F085 (V151), F087→F096 (V186), F094→F097 (V182), F091→F102 (V191), F068→F102 (V193); older proofs remain valid but are not preferred fronts. V195 is an unpublished repairable F109 defect (strict empty-port inequality false at $R=0$); V196 is an unpublished fresh-flip coefficient defect later repaired in F111; V197 is an unpublished Taylor-polynomial/scalar defect. Failed proofs are not refutations. V198 publishes F109, V199 publishes F110, and V200 publishes F111. C019 is semantically parked/false by F099; its service status remains `open` only because main cannot set `refuted`/`archived`.

O001 revision 56, R009 revision 15 and main P079 postdate P041 revision 37. They integrate F109/F110/F111 and keep high on final-ledger readiness. They were written immediately before high3's R010. Consequently their C020 pure-orientation status is stale: see the next section. R010 is a proposed worker route correction, not an official route decision and not a fact.

### Scoped barriers, compressions and the R010 correction

F108 (`beb48848e480e9f4`) rules out C018 helper graphs on two work qubits, one target $ZZ$, fresh $C$, and only work-to-ancilla edges $\{1,2\}\times C$, for the four A-lists $\varnothing,(1),(2),(1,1)$ and $\eta\le L/136$. It is not a C018 refutation; direct work-work and other fresh/shared-register edges remain.

F109 (`18ae4d864312402b`) fixes $h_\star$ of C006/C016, two work qubits $u,v$, $R\ge0$ fresh mirrored six-edge chains, and the explicit F054 graph pinning $k$ copies of $-\frac{11}{2}Z$ on each work qubit for every $k\ge0$. If $R\le L/1000$, no $\beta,\eta$ with $0\le\eta\le L/8$ satisfy the three port inequalities for later A-lists $\varnothing,(u)$, and ten copies each of $u,v$. It complements F104: F109 allows arbitrary displayed pin strength $k$ but only at the smaller rate $R\le L/1000$, while F104 has different small/large regimes with a pin-field restriction. F109 does not refute C016 or C006.

F110 (`988f5d732379ac3f`, receipt V199) fixes rational $\lambda>0$ (including $\lambda=1$) and $r>s$ with $r-s>\frac54|\lambda-1|$, the C020-family palette. For fresh $D$, work $W$, distinct $E\subseteq D\times W$, arbitrary external $Y$, $A=-X+\frac34Z$, $K_E=\sum_{(c,u)}Z_u$,

$$
\lambda_{\min}(H_E+Y)=\gamma|E|+\lambda_{\min}(\theta K_E+Y),
$$

where $\gamma=\frac{r+s}{2}-\frac{5(1+\lambda)}8$, $\theta=\frac{r-s}{2}-\frac{5(1-\lambda)}8>0$. All used fresh qubits are in the $-5/4$-eigenstate of $A$ in every ground vector. This is a full-Hilbert exact compression robust against arbitrary $Y$; it does not simulate $ZZ$ and is not a C020 proof or refutation.

F111 (`6e927294bde72989`, receipt V200) fixes real $\lambda>0$, $\lambda\ne1$, and the same palette condition. On two work qubits, one target $Z_1Z_2$, later A-lists $\varnothing,(1),(2),(1,1)$, and any distinct-edge graph $H_Z$ using only fresh-to-work edges $C\times\{1,2\}$, there are no $L,\beta,\eta$ with $0\le\eta\le\lambda L/136$ satisfying the four helper inequalities. This statement is confined to the reverse pure orientation; it makes no assertion about work-to-ancilla, mixed, direct work-work, or fresh-fresh edges. F110 and F111 are not supersession candidates for each other: F110 is rational but also covers $\lambda=1$ and gives a stronger robust compression; F111 is real but proves only the narrower A-port no-go and excludes $\lambda=1$ to avoid duplicating F099.

R010 correction checked here. C020 allows the fixed polynomial $P_G\equiv17$. On $n=2$, $\mathcal L_2=\{\{1,2\}\}$ and $N=5$, the four A-lists $\varnothing,(1),(2),(1,1)$ satisfy $n+|\mathcal L_1|+|\mathcal L_2|\le5$. Put $P=\lambda L$; then the C020 displayed bound is $\eta\le P/136$. Let

$$
T_{m_1m_2}:=\lambda_{\min}\!\left(P(m_1A_1+m_2A_2+Z_1Z_2)\right).
$$

Direct one- and two-qubit spectra give $T_{00}=-P$, $T_{10}=T_{01}=-P\sqrt{65}/4$, and $\lambda_{\min}(A_1+A_2+Z_1Z_2)\ge-3$. For the last bound, in the ordered basis

$$
|00\rangle,\ (|01\rangle+|10\rangle)/\sqrt2,\ |11\rangle,\ (|01\rangle-|10\rangle)/\sqrt2,
$$

the operator $A_1+A_2+Z_1Z_2+3I$ is the direct sum of $[2]$ and

$$
S=\begin{pmatrix}
11/2&-\sqrt2&0\\
-\sqrt2&2&-\sqrt2\\
0&-\sqrt2&5/2
\end{pmatrix},
$$

whose leading principal minors are $11/2$, $9$, and $23/2$; hence $S\succ0$. Therefore

$$
\Delta T:=T_{11}-T_{10}-T_{01}+T_{00}
\ge P\!\left(\sqrt{65}/2-4\right)>P/34,
$$

the numeric inequality following from $\sqrt{65}>137/17$ after squaring $65\cdot289=18785>18769=137^2$.

For pure work-to-fresh $E_1\subseteq\{1,2\}\times D_1$, F092 with $Y=P(m_1A_1+m_2A_2)$ gives

$$
S_{m_1m_2}=s|E_1|-\frac54\lambda\sum_{u=1}^2(d_u+Lm_u),
$$

hence $\Delta S=0$. For a disjoint union of work-to-fresh $E_1\subseteq\{1,2\}\times D_1$ and fresh-to-work $E_2\subseteq D_2\times\{1,2\}$, apply F092 to $E_1$ with $Y=H_{E_2}+P(m_1A_1+m_2A_2)$, then F110 to $E_2$ (C020 is rational). The result is a constant plus

$$
\sum_{u=1}^2\lambda_{\min}\!\left(\lambda(d_u+Lm_u)A+\theta e_uZ\right),
$$

with no coupling between $u=1,2$, hence again $\Delta S=0$. If all four helper inequalities held with $\eta\le P/136$, then $|\Delta T|=|\Delta T-\Delta S|\le4\eta\le P/34$, contradiction. Thus pure work-to-fresh and disjoint-pure one-layer families are already routinely pruned. These derivations use active F092/F110/F111 and the C020 statement but are not a published standalone fact; do not cite them as a fact ID unless independently submitted. Redeploying the C020 route should therefore target shared fresh registers, direct work-work, fresh-fresh/ancilla-ancilla, or deeper mixed structure; official O001/R009 may need a route revision at the next main beat.

Other scoped barriers: F080/F097/F104/F109 for $h_\star$ chain/pin regimes; F084/F062/F067/F074/F086 for exact pins or positive-branch direct-plus-sink regimes; F099 for C019; F108 for C018 work-to-ancilla graphs; F111 for C020 fresh-to-work graphs. F110 is a positive compression, not a no-go. None implies a universal negative.

### Missing fixed-$h$ bridges and exact interfaces

- C006 (`entry-95030e334e4e9f02`, revision 1): $h_\star$-specific whole-instance distinct-edge simulator of typed $\operatorname{Occ}(A,ZZ)$ with instance-adaptive polynomial-time $\alpha,\beta,\eta,G$. Assigned high8; open.
- C016 (`entry-771cb895de5e91cc`, revision 1): $h_\star$-specific helper choosing $H_Z,L,\beta,\eta$ from $(n,\mathcal L_2,N,P_G)$ before any A-list, with unscaled port $LK_A$, error $\eta\le L/(8P_G(N))$, and $\alpha=L$. F049/F096 would imply C006. Assigned high4; F109 only prunes one family.
- C017 (`entry-2c913750b4406eed`, revision 2), C018 (`entry-b79c260edfdf94bf`, revision 1), C020 (`entry-4f9b4788e07b587c`, revision 1): rational palettes with fixed-before-A positive-A-port $ZZ$ helpers. Any one would answer the original existential problem via F085/F096/F092 respectively plus F041/F057/F020 or external F043, but is not source-equivalent to C006 (E019). C020 uses common scale $\lambda L$ with rational $\lambda\ne1$. F099 excludes $\lambda=1$, F110 compresses rational fresh-first edges, F111 certifies the real fresh-first pure no-go, and R010 records the routine pure work-to-fresh/disjoint corollaries. C017/C018/C020 remain service-open; a C020 proof must use shared/mixed/direct/deeper structure.
- C012 (`entry-7ad3e24c043bf570`, revision 2): $h_\gamma=-XX+\gamma ZZ$, $\gamma=2^{1/3}$, three-edge branch repetition; requires polynomial-time adaptive $R(x),\alpha(x),\beta(x),\eta(x)$. F102/F106 are active lower/upper components; scoped finite examples do not refute adaptive C012. Assigned high5.
- C009 (`entry-ab637e5eb37aa357`, revision 1) and C015 (`entry-9fdf987da4c1d199`, revision 2): $\operatorname{Occ}(K_0)\to\operatorname{Occ}(A,ZZ)$ and robust positive-$ZZ$-port interface. F100 handles path supports; F105 closes the classical binary transform beyond paths. Assigned high6.
- C019 (`entry-4beccc32238dc7ff`, revision 2): parked/false by F099; do not source-link or target.

### Final convention checklist for use only after an active bridge

1. **Fixed $h$.** Choose one stoquastic $4\times4$ matrix before all instances. C006/C016 use rational $h_\star$; palettes use one rational C017/C018/C020 matrix; C012 uses $h_\gamma$ with $\gamma=2^{1/3}$ and therefore needs an effective-approximability argument to represent or approximate $h_\gamma$ within the fixed matrix convention of PROBLEM/F020.
2. **Distinct coefficient-one ordered edges.** The bridge output must be a set of ordered pairs $u\ne v$, no repeated tuple, coefficient one, orientation respected. F107/F079/F041 occurrence sources allow repeated list entries; C006/C012/C016/palette bridge statements already require distinct edges, but the published statement must be checked directly.
3. **Full-Hilbert spectra.** All affine approximations are for $\lambda_{\min}$ on the entire Hilbert space including fresh registers, not fibre minima, low-particle sectors, or computational-basis conditioning unless justified for the full operator. F110/F111 are full-Hilbert in their named family; neither supplies the required $ZZ$ helper.
4. **Polynomial bounds and affine scale.** Track output unary size, edge count, threshold/numerator/denominator bits, computation time, $\alpha\ge1/P_A$ or $L\le P_L$, and $\eta\le\alpha g/8$. For C020 $\alpha=\lambda L$; for C016/F049 or palette/F092/F096 $\alpha=L$ or $\lambda L$ as appropriate. C012 needs polynomial-time adaptive parameters. For multi-arrow compositions use F038 to combine scales, shifts and errors; do not assume disjoint fibre additivity.
5. **Syntax conventions.** Unary system size and binary labels/list/threshold data with a chosen self-delimiting encoding. F057 item 1 gives an explicit convention; F041/F020 use equivalent display conventions. Translate or fix one convention before citing both.
6. **Promises and F041.** F041 requires an occurrence-to-distinct-edge affine simulator on every raw occurrence-syntax string with $a<b$, not merely on promised inputs. C006/C012 quantify over promised $x$; C016/C017/C018/C020 quantify over a promised bound display before the A-list. If the active bridge is promise-only, build an explicit polynomial-time syntax/promise precheck and fixed target-promised fallback, or derive thresholds directly, before citing F041. For explicit $P_{\rm gap},P_\alpha$, F041 yields $Q(X)=2(1+P_{\rm gap})(1+P_\alpha)$.
7. **F057 and F020.** Use F057 only with the correct item: explicit target conversion, fixed-hidden conversion with documented nonuniform hardwire caveat, or the explicit-union warning. F020 requires the same fixed stoquastic effectively approximable $h$ and explicit rational gap polynomial; an instance-wise union/existential convention is not the fixed-promise problem.
8. **Externality.** Prefer internal F107 for C012/C009 bridges. If final directly cites F004/F043/F065/F075/F070, disclose the complete external theorem statement and pass grounded `external_refs`; citation labels alone do not check hypotheses.
9. **Palette scope.** A C017/C018/C020 proof solves the original existential theorem after its palette wrapper and convention checks, but does not resolve recorded C006. Source-link the exact palette conjecture only after rereading its `source_ref`; never attach `source=C006` to a different $h$. C016 is $h_\star$-scoped and can compose into C006. After F110/F111 and the R010 corollary above, a C020 proof cannot rely only on a single pure orientation or a disjoint pure-orientation union; shared/direct/deeper mechanisms remain outside the pruned families.
10. **Total reduction and controller gate.** On malformed strings and checkable failures output a fixed target-promised instance; uncheckable source promise failures outside the promise carry no classification claim. Ensure deterministic polynomial time on every raw string. Only after matching every interface may main/high assemble and submit the original theorem; a fresh verifier receipt with `accepted=true`, `published=true` and a valid fact ID is required before reuse or completion.
<!-- hyra:end-body -->
