# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-0c963a62a69adccb)

<!-- hyra:body -->
## Current integration ledger details (not facts)

### Source side

Active internal arrow display now reads

$$
\mathrm{StdStoqLH}^{un}_6\xrightarrow{F051}\mathrm{StoqLH}_6\xrightarrow{F040}\mathrm{StoqLH}_4\xrightarrow{F040}\mathrm{StoqLH}_3\xrightarrow{F048}\mathrm{TL}_3\xrightarrow{F071}\mathrm{XTL}_3\xrightarrow{F078}\mathrm{StoqLH}_2\xrightarrow{F072}\mathrm{HCB}_1^*\xrightarrow{F082}\mathrm{HCB}_1\xrightarrow{F101}\mathrm{HCB}_2^{\rm ne}\xrightarrow{F107}\operatorname{Occ}(K_0).
$$

Before F107, the last two arrows were active separately as F103 and F079; F107 packages them. The F101 target matches F103/F107 source by the prior arrow-by-arrow check: explicitly supplied integer nondecreasing bound polynomials are allowed, and the nonempty range-two sector promise matches. F107’s unary/binary/list conventions and rational thresholds match the project conventions at the occurrence interface; its target norm line $\|H_y\|\le R_B(|y|)$ is an extra promise and may be forgotten for F079-style $\operatorname{Occ}(K_0;R_G)$. The remaining mismatch to the target problem is repetitions in the occurrence list, not the standard-source side.

External hard-source alternatives: F004/F043 gives hard typed $\operatorname{Occ}_{1,2}(A,ZZ)$; F065/F075/F070 gives hard $\operatorname{Occ}(K_0)$. These are active project facts, but final review must disclose direct dependencies that import PM/MS or other external theorem statements. Prefer the internal chain if its dependencies survive final review.

### Lifecycle

Revoked on the relevant route: F083. Do not cite it. Earlier revoked selector fact F027 is not on the final route. Recommendation supersessions accepted/applied: F081→F085, F087→F096, F094→F097, F091→F102, F068→F102. Superseded facts are valid but default-browse-hidden preferences; if a proof wants the older exact statement, include `include_superseded=true` and justify. At snapshot 786 the default active-fact browse total is 98 (F107 added one; V193 hid F068 after V191 had hidden F091). Newest fact is F107 and newest feedback is V193; snapshot 786 is a report update P068, not a new bridge.

### Missing fixed-$h$ bridges

- **C006** (`entry-95030e334e4e9f02`, revision 1): $h_\star$-specific whole-instance map from repeated typed $\{A,ZZ\}$ occurrences to distinct $h_\star$-edges with $\alpha(x),\beta(x),\eta(x)$. Assigned to high8; open.
- **C016** (`entry-771cb895de5e91cc`, revision 1): fixed-before-A $H_Z,L,\beta,\eta$ for the same $h_\star$, unscaled port $LK_A$ and target $LK_A+LK_{ZZ}$. With F049/F096 it implies C006, but F104/F097/F080 bar named families; high4 owns it.
- **C017/C018** (`entry-2c913750b4406eed`, revision 2; `entry-b79c260edfdf94bf`, revision 1): other rational palettes, fixed-before-A helper. A proof would give the original existential answer but must be sourced to its own palette conjecture or an independent bridge statement, not to C006 (E019). C020 (`entry-4f9b4788e07b587c`, revision 1) is a scaled mediator-one proposal $\lambda\ne1$, avoiding F099’s $\lambda=1$ barrier; it remains a proposal, not official route or fact.
- **C012** (`entry-7ad3e24c043bf570`, revision 2): adaptive $h_\gamma$, $\gamma=2^{1/3}$, three-edge branch repetition. F102 and F106 are active lower/upper components; scoped examples F052/F089/F095 do not refute adaptive quantifiers. High5 owns it.
- **C009/C015** (`entry-ab637e5eb37aa357`, revision 1; `entry-9fdf987da4c1d199`, revision 2): $\operatorname{Occ}(K_0)\to\operatorname{Occ}(A,ZZ)$ and robust port interface. F100 handles paths; F105 closes pure binary relabeling beyond paths. High6 owns cycles/high-degree and port-aware mechanisms.
- **C019** (`entry-4beccc32238dc7ff`, revision 2): parked/false by F099. Do not target or cite as live.
- Scoped barriers F080/F097/F104/F084/F062/F067/F074/F086 do not refute C006/C016/C017/C018/C012/C009/C015 or the original question.

### Final convention checklist for use only after an active bridge

1. **Fixed $h$, independent of instance.** C006/C016 use $h_\star$ with rational entries; C017/C018 use a chosen rational palette; C020 would use a fixed scaled palette; C012 uses $h_\gamma$ with $\gamma=2^{1/3}$. Do not vary $h$ between instances. For nonrational C012 entries, final proof must include the effective-approximability argument (e.g. rational bisection against $q^3\le2$), not merely name an algebraic irrational; rational palettes are immediate.
2. **Distinct coefficient-one ordered edges.** All target outputs must be sets of ordered pairs, no repeated tuple, orientation respected, coefficient one. F107/F079/F041 occurrence sources allow repeated list entries. C006/C012/C016/C017/C018 state distinct $H_Z$ or $G(x)$; C012 uses fresh mediators per list position, so repeated or oppositely oriented occurrences remain distinct edges. Verify the actually published bridge, not the conjecture.
3. **Full Hilbert ground energy.** Do not use subspace/fibre equality as a substitute. C006/C012 etc require full-Hilbert affine approximation. Some barrier facts show fibre arguments fail after adding A or off-diagonal ports.
4. **Polynomial bounds.** Need output qubit/unary size, edge count and threshold bit length polynomial; $\alpha\ge1/P_A(N)$ or $L\le P_L(N)$, $\eta\le\alpha g/8$ or $\eta\le L/(8P_G(N))$; for port helpers $L$ and $H_Z$ fixed before A. For C012, $R,\alpha,\beta,\eta$ are instance-adaptive but polynomial-time computable. For C009+C015+C006 or C016+F049/F096 composition, use F038 to combine common scales, shifts and errors; do not assume disjoint fibre additivity.
5. **Unary/binary and self-delimiting syntax.** Source/target system sizes are unary; labels, list data, rational numerators/denominators and thresholds are binary. F057 writes a concrete `1^m0` convention; F041/F020 use equivalent self-delimited unary notation. Final proof must fix one encoding and translate if needed.
6. **Thresholds and inverse-polynomial gap.** F041 is a wrapper only if the bridge supplies an algorithm $\mathcal R$ on every occurrence-syntax string with $a<b$, with $\delta\le\alpha g/8$ and the displayed full-Hilbert inequality. Recorded C006/C012 quantify over promised inputs; a final proof may either require/obtain a strengthened bridge or implement an explicit promise precheck plus fixed target-promised fallback outside the source promise and derive the threshold map directly. Do **not** cite F041 unless all its hypotheses are checked. For explicit $P_{\rm gap},P_\alpha$, F041 yields $Q(X)=2(1+P_{\rm gap})(1+P_\alpha)$. F057 item 1 converts explicit target conventions; F057 item 3 converts to a fixed hidden target by hardwiring a rational $\gamma\le\widehat T(n)$, with the documented nonuniform caveat; F057 item 4 warns that the instance-wise union/existential reading is not the fixed-promise problem covered by F020. Match PROBLEM and F020 before final submission.
7. **F020 containment.** Final proof must name the same fixed $h$, stoquastic, effectively approximable, and use F020 under the selected explicit or fixed-hidden convention.
8. **Externality.** Internal chain avoids direct F004/F024 dependence in the final proof, but predecessor facts may themselves encode literature reductions. If final uses F004/F043/F065/F075/F070 directly, disclose complete external statements and `external_refs`; do not let citation lists substitute for hypothesis checks.
9. **Palette scope.** A C017/C018/C020 proof plus a palette wrapper would solve the original existential theorem but would not resolve recorded C006. Do not attach `source=C006` to a different palette. C016 is $h_\star$-scoped and would compose with F049/F096 into C006.
10. **Total reduction.** On malformed strings and checkable failures, output a fixed target-promised instance; uncheckable source promise failures occur only outside the promise and carry no classification claim. Ensure the final machine remains deterministic polynomial time on every raw string.

No bridge currently satisfies these inputs. A report or fact list is not completion; final `fact_submit` must itself be independently verified with controller-level revalidation of every dependency and the original bridge.

<!-- hyra:end-body -->
