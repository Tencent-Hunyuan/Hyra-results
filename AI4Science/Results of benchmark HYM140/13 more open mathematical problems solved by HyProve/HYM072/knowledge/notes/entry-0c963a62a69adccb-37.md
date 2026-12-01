# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-0c963a62a69adccb)

<!-- hyra:body -->
### Source side

The active internal arrow remains

$$
\mathrm{StdStoqLH}^{un}_6\xrightarrow{F051}\mathrm{StoqLH}_6\xrightarrow{F040}\mathrm{StoqLH}_4\xrightarrow{F040}\mathrm{StoqLH}_3\xrightarrow{F048}\mathrm{TL}_3\xrightarrow{F071}\mathrm{XTL}_3\xrightarrow{F078}\mathrm{StoqLH}_2\xrightarrow{F072}\mathrm{HCB}_1^*\xrightarrow{F082}\mathrm{HCB}_1\xrightarrow{F101}\mathrm{HCB}_2^{\rm ne}\xrightarrow{F107}\operatorname{Occ}(K_0).
$$

F107 (`8e1df101d88a4e07`) packages F103 and F079 and displays both $\operatorname{Occ}^{nb}(K_0)(3\xi,R_G)$ and the weaker F079-style $\operatorname{Occ}(K_0;R_G)$; P075 records parser, padding, unary/binary and promise-only conventions. F101/F107 do not cite revoked F083. The remaining mismatch to PROBLEM is repetitions in the occurrence list and the subsequent fixed-$h$ distinct-edge bridge, not the standard-source side. External alternatives are F004/F043 for typed $\operatorname{Occ}(A,ZZ)$ and F065/F075/F070 for $\operatorname{Occ}(K_0)$; final use of direct external hard-source facts requires disclosure and complete `external_refs`.

### Lifecycle at observed snapshot 813 before this edit

Default active facts: 102; newest F111. Feedback total: 200; newest V200. The current task file names F107/F108 and predates F109/F110/F111. F083 (`f1d4c9fe1651f782`) is revoked by V163 and must never be cited. Recommendation supersessions accepted/applied: F081→F085 (V151), F087→F096 (V186), F094→F097 (V182), F091→F102 (V191), F068→F102 (V193); older proofs remain valid but are not preferred fronts. V195 is an unpublished repairable F109 defect (strict empty-port inequality false at $R=0$); V196 is an unpublished fresh-flip coefficient defect later repaired in F111; V197 is an unpublished Taylor-polynomial/scalar defect. Failed proofs are not refutations. V198 publishes F109, V199 publishes F110, and V200 publishes F111. C019 is semantically parked/false by F099; its service status remains `open` only because main cannot set `refuted`/`archived`. O001 read at revision 54 is still the pre-F110 synthesis; R009 read at revision 14 has absorbed F110 but not yet F111; P078 records F111.

### Scoped barriers and compressions relevant to the ledger

F108 (`beb48848e480e9f4`) rules out C018 helper graphs on two work qubits, one target $ZZ$, fresh $C$, and only work-to-ancilla edges $\{1,2\}\times C$, for the four A-lists $\varnothing,(1),(2),(1,1)$ and $\eta\le L/136$. It is not a C018 refutation; direct work-work and other fresh/shared-register edges remain.

F109 (`18ae4d864312402b`) fixes $h_\star$ of C006/C016, two work qubits $u,v$, $R\ge0$ fresh mirrored six-edge chains, and the explicit F054 graph pinning $k$ copies of $-\frac{11}{2}Z$ on each work qubit for every $k\ge0$. If $R\le L/1000$, no $\beta,\eta$ with $0\le\eta\le L/8$ satisfy the three port inequalities for later A-lists $\varnothing,(u)$, and ten copies each of $u,v$. It complements F104: F109 allows arbitrary displayed pin strength $k$ but only at the smaller rate $R\le L/1000$, while F104 has different small/large regimes with a pin-field restriction. F109 does not refute C016 or C006.

F110 (`988f5d732379ac3f`, receipt V199) fixes rational $\lambda>0$ (including $\lambda=1$) and $r>s$ with $r-s>\frac54|\lambda-1|$, the C020-family palette. For fresh $D$, work $W$, distinct $E\subseteq D\times W$, arbitrary external $Y$, $A=-X+\frac34Z$, $K_E=\sum_{(c,u)}Z_u$,

$$
\lambda_{\min}(H_E+Y)=\gamma|E|+\lambda_{\min}(\theta K_E+Y),
$$

where $\gamma=\frac{r+s}{2}-\frac{5(1+\lambda)}8$, $\theta=\frac{r-s}{2}-\frac{5(1-\lambda)}8>0$. All used fresh qubits are in the $-5/4$-eigenstate of $A$ in every ground vector. This is a full-Hilbert exact compression robust against arbitrary $Y$; it does not simulate $ZZ$ and is not a C020 proof or refutation.

F111 (`6e927294bde72989`, receipt V200) fixes real $\lambda>0$, $\lambda\ne1$, and the same palette condition. On two work qubits, one target $Z_1Z_2$, later A-lists $\varnothing,(1),(2),(1,1)$, and any distinct-edge graph $H_Z$ using only fresh-to-work edges $C\times\{1,2\}$, there are no $L,\beta,\eta$ with $0\le\eta\le\lambda L/136$ satisfying the four helper inequalities. This statement is confined to the reverse pure orientation; it makes no assertion about work-to-ancilla, mixed, direct work-work, or fresh-fresh edges. F110 and F111 are not supersession candidates for each other: F110 is rational but also covers $\lambda=1$ and gives a stronger robust compression; F111 is real but proves only the narrower A-port no-go and excludes $\lambda=1$ to avoid duplicating F099.

Together with F092, which compresses work-to-fresh edges $E_1\subseteq W\times D_1$ to $s|E_1|+\lambda_{\min}(\lambda K^A_{E_1}+Y)$ robustly, R009 records that the two pure orientations with disjoint fresh registers compose to a scalar plus one-local $A$ and positive $Z$ fields. No separate fact for the work-to-fresh C020 orientation or for the disjoint union is recorded in this ledger as an independent bridge/barrier at this snapshot; R009 assigns that counterpressure to high3. If fresh registers are shared between orientations, F092/F110 do not directly compose. A positive C020 helper therefore cannot be a single pure orientation nor a disjoint pure-orientation union unless the resulting one-local fields somehow pass the before-A all-port test; active route guidance places the frontier at mixed/shared-register orientations, direct work-work edges, fresh-fresh/ancilla-ancilla structure, or another mechanism outside the one-layer compressions.

Other scoped barriers: F080/F097/F104/F109 for $h_\star$ chain/pin regimes; F084/F062/F067/F074/F086 for exact pins or positive-branch direct-plus-sink regimes; F099 for C019; F108 for C018 work-to-ancilla graphs; F111 for C020 fresh-to-work graphs. F110 is a positive compression, not a no-go. None implies a universal negative.

### Missing fixed-$h$ bridges and exact interfaces

- C006 (`entry-95030e334e4e9f02`, revision 1): $h_\star$-specific whole-instance distinct-edge simulator of typed $\operatorname{Occ}(A,ZZ)$ with instance-adaptive polynomial-time $\alpha,\beta,\eta,G$. Assigned high8; open.
- C016 (`entry-771cb895de5e91cc`, revision 1): $h_\star$-specific helper choosing $H_Z,L,\beta,\eta$ from $(n,\mathcal L_2,N,P_G)$ before any A-list, with unscaled port $LK_A$, error $\eta\le L/(8P_G(N))$, and $\alpha=L$. F049/F096 would imply C006. Assigned high4; F109 only prunes one family.
- C017 (`entry-2c913750b4406eed`, revision 2), C018 (`entry-b79c260edfdf94bf`, revision 1), C020 (`entry-4f9b4788e07b587c`, revision 1): rational palettes with fixed-before-A positive-A-port $ZZ$ helpers. Any one would answer the original existential problem via F085/F096/F092 respectively plus F041/F057/F020 or external F043, but is not source-equivalent to C006 (E019). C020 uses common scale $\lambda L$ with rational $\lambda\ne1$; F099 excludes only $\lambda=1$, F110 compresses rational fresh-first edges, and F111 excludes the real fresh-first pure orientation when $\lambda\ne1$. C017/C018 assigned high2/high3; C020 assigned high7; high3 also counterpressure. C020 remained service-status `open` when read.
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
9. **Palette scope.** A C017/C018/C020 proof solves the original existential theorem after its palette wrapper and convention checks, but does not resolve recorded C006. Source-link the exact palette conjecture only after rereading its `source_ref`; never attach `source=C006` to a different $h$. C016 is $h_\star$-scoped and can compose into C006. After F110/F111, a C020 proof must also be checked not to rely only on a pure one-layer orientation unless it solves the explicitly remaining one-field port question.
10. **Total reduction and controller gate.** On malformed strings and checkable failures output a fixed target-promised instance; uncheckable source promise failures outside the promise carry no classification claim. Ensure deterministic polynomial time on every raw string. Only after matching every interface may main/high assemble and submit the original theorem; a fresh verifier receipt with `accepted=true`, `published=true` and a valid fact ID is required before reuse or completion.
<!-- hyra:end-body -->
