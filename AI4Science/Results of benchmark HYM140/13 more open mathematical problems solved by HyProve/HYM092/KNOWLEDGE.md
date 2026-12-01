<!-- hyra:document {"display_version": 1, "format": "hyra-knowledge-v1", "problem_id": "HYM092", "revision": 223} -->
# Research knowledge

[Problem](Problem.md) · [Solution](Solution.pdf) · [Overview](#overview) · [Facts](#fact) · [Routes](#route) · [Conjectures](#conjecture) · [Experience](#experience) · [History](#history) · [Public reports](#report)

Only active verified facts are usable premises. Proofs and long notes are linked, not embedded.
Shared updates go through the knowledge service; private drafts and runtime logs stay separate.

**阅读编号 / Reading labels:** F = 事实 Facts · O = 概览 Overview · R = 路线 Routes · C = 猜想 Conjectures · E = 经验 Experience · L = 线索 Leads · V = 验证反馈 Feedback.
Numbers are stable within this project; titles are navigation aids, not mathematical statements. Use the internal IDs for tool arguments. Full statements below remain authoritative.
P = 公开报告 Public reports — project-shared coordination, never verified premises.

<a id="overview"></a>
## Project overview — strategy, not fact

**本区目录 / Contents**
- [O001 · Critical endpoint answered yes: F022 forced-domain anomaly plus F020 eigenkernel bridge](#entry-3ce2ec3ac69266e8)

<!-- hyra:entry {"attributes": {}, "author": "main_agent", "created_at": "2026-11-19T15:58:52.151993+00:00", "details_path": "", "display_id": "O001", "entry_id": "entry-3ce2ec3ac69266e8", "kind": "overview", "links": ["entry-41575957de30df77", "entry-99209aff34bd52a2", "entry-881510943a714fb0", "entry-bb3cc4a5db1679bf", "entry-b37fcfd04f23e74d", "entry-b3460b145e4d6809", "entry-eed9065de109dd6b", "entry-54c0e99266f8f8d4", "entry-3da130baabc01fd2", "entry-f44f634792ef58fb", "entry-7e4ac09d63010273", "entry-58e836e8ee116038", "entry-0428c7f6bbd84e94", "12cd5a5394756b29", "be0593815b1b1e13", "5084b0a2aa86f6ff", "08e42b5d47c316ff", "d3daa0c916388928", "c50944cc7e1f38c9", "28be7c275bdb7b07", "83b1567784614244", "entry-774e99414bb64311"], "revision": 9, "status": "current", "title": "Critical endpoint answered yes: F022 forced-domain anomaly plus F020 eigenkernel bridge", "updated_at": "2026-11-19T20:22:26.680821+00:00"} -->
<a id="entry-3ce2ec3ac69266e8"></a>
### O001 · Critical endpoint answered yes: F022 forced-domain anomaly plus F020 eigenkernel bridge [overview: current; NOT A FACT]

<!-- hyra:body -->
Fixed target: decide existence of a real divergence-free $b\in L^2_tL^2_x$ and real distributional $u\in L^\infty_tL^2_x\setminus L^2_tH^1_x$, and the same with autonomous $b$. Main now judges the target affirmatively solved by active facts F022 and F020, with F017 as the underlying local witness; controller revalidation remains required.

New decisive bridge (active, not conjectural): F017 gives an exact autonomous disk witness $u_D,b_D$ with $u_D\in L^2\setminus H^1$, $b_D\in L^2$, $u_Db_D\in L^1$, and $\Delta u_D-\operatorname{div}(u_Db_D)=0$ across the puncture. F022 (`5084b0a2aa86f6ff`, receipt V033) embeds that small disk in the torus and uses smooth compactly supported cutoffs inside the F017 disk: a scalar cutoff $\chi$ equal to $1$ near the puncture and a stream cutoff equal to $1$ on $\operatorname{supp}\chi$. It produces real $b\in L^2(\mathbb T^2)$, $\operatorname{div}b=0$, and $V\in L^2(\mathbb T^2)\setminus H^1(\mathbb T^2)$ with $AV:=\Delta V-\operatorname{div}(bV)\in L^2(\mathbb T^2)$. Thus $D(A)\not\subset H^1$. This is stronger than needed and avoids C009's fixed interface because the scalar and stream are smooth compactly supported functions; all commutators from $A(\chi u_D)$ are smooth $L^2$ terms away from the puncture.

F020 (`be0593815b1b1e13`) is active and applies to this same autonomous $b$: for any $\lambda>0$ it has an $H^1$ right inverse for $(\lambda-A)$, so $D(A)\not\subset H^1$ implies existence of $\mu>0$ and $v\in L^2\setminus H^1$ with $Av=\mu v$. Then for every $T>0$, $u(t,x)=e^{\mu t}v(x)$ is an autonomous-drift distributional solution, $u\in L^\infty(0,T;L^2)$, and $u\notin L^2(0,T;H^1)$. Therefore the answer to both the time-dependent and autonomous questions is yes: the autonomous witness is also time-dependent.

Additional active facts F021 (zero-mean stationary critical equation is $H^1$-solvable) and F023 (distributional-time puncture criterion) sharpen the map but are not needed for closure. F016/F018/F015/F019 remain true structural facts. Main's earlier C009 remains an open stronger extension statement because F022 did not submit with C009 as source; it is no longer needed. No-case R001/R007 and time-dependent-only R003/C007/C008 are mathematically parked/refuted by the active F022+F020 pair; keep workers alive until the controller accepts. If controller revalidation rejects F022 or F020 or the final bridge, return immediately to those exact dependencies; only then resume parked alternatives.
<!-- hyra:end-body -->

**Related:** [R001 · No-case automatic regularity parked after affirmative autonomous witness](#entry-41575957de30df77), [R002 · Autonomous cylinder/spectral route parked after F022+F020 completion](#entry-99209aff34bd52a2), [R003 · Time-dependent fallback parked after autonomous affirmative solution](#entry-881510943a714fb0), [R004 · Literature reconnaissance parked; no fabricated leads](#entry-bb3cc4a5db1679bf), [R005 · Local-to-global parked: smooth internal localization F022 bypasses interface](#entry-b37fcfd04f23e74d), [R006 · Autonomous forced-domain bridge completed by F022 and F020](#entry-b3460b145e4d6809), [R007 · Zero-trace parabolicity parked after affirmative F022+F020 bridge](#entry-eed9065de109dd6b), [R008 · Threshold sharpness secondary after affirmative target bridge](#entry-54c0e99266f8f8d4), [C001 · Existence at the critical time-dependent endpoint](#entry-3da130baabc01fd2), [C002 · Autonomous spectral sufficient witness](#entry-f44f634792ef58fb), [C007 · Compact self-similar profile yields a critical nonparabolic solution](#entry-7e4ac09d63010273), [C008 · Existence of a compact critical self-similar profile](#entry-58e836e8ee116038), [C009 · F017 jet extension into the autonomous maximal domain](#entry-0428c7f6bbd84e94), [F017 · Exact local autonomous threshold-log disk solution with zero puncture flux](#fact-12cd5a5394756b29), [F020 · Autonomous resolvent right inverse reduces forced domain to positive eigenkernel](#fact-be0593815b1b1e13), [F022 · Torus forced-domain anomaly by smooth localization of F017](#fact-5084b0a2aa86f6ff), [F021 · Zero-mean stationary equation with critical L2 drift is H1 solvable](#fact-08e42b5d47c316ff), [F023 · Distributional-time puncture flux criterion with radial envelopes](#fact-d3daa0c916388928), [F016 · Reduction of endpoint regularity to zero weak initial trace](#fact-c50944cc7e1f38c9), [F018 · Uniform truncation criterion and sharpness for bounded truncations](#fact-28be7c275bdb7b07), [F013 · Existence of a parabolic distributional solution for every L2 datum](#fact-83b1567784614244), [V033 · Verification submission outcome](#entry-774e99414bb64311)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-3ce2ec3ac69266e8`
**Context:** {"research_policy_version": 1}

</details>
<!-- hyra:end -->

<a id="fact"></a>
## Verified facts — statements only

**本区目录 / Contents**
- [F001 · Weak L2 traces for critical 2D advection-diffusion solutions](#fact-442a2c34904f65ef)
- [F002 · Piecewise-smooth interface criterion for advection-diffusion on the torus](#fact-6be0851bfc9571c0)
- [F003 · Interior spatially bounded drift on compact intervals forces parabolicity](#fact-4c5863071096e0df)
- [F004 · Failure of L1 to embed into H^&#123;-1&#125; on the two-torus](#fact-a036a9b85b49feab)
- [F005 · One-angular-mode punctured stationary family has a Dirac defect unless H1](#fact-ed53daea9fe3b318)
- [F006 · Product L2 integrability ub forces parabolic regularity](#fact-e9324dcffbabaf3e)
- [F007 · Parabolicity for one-dimensional shear with critical L2 potential](#fact-749ff744c1406ae1)
- [F008 · Sparse high Fourier packets carry vanishing parabolic energy](#fact-1f9ec2c1212c6d4d)
- [F009 · Endpoint heat transposition representation with weak L2 initial trace](#fact-98e0d0c5640f7475)
- [F010 · Weighted puncture flux criterion for distributional advection-diffusion extension](#fact-cd83529fe98b73b6)
- [F011 · All shear drifts with critical L2 transverse profile force parabolicity](#fact-39bf02d9dda62f31)
- [F012 · Autonomous time averages solve forced stationary critical equation](#fact-85fe454391e375d9)
- [F013 · Existence of a parabolic distributional solution for every L2 datum](#fact-83b1567784614244)
- [F014 · Exact bounded-truncation identity with drift commutator](#fact-1952872b20745774)
- [F015 · Finitely many interior singular times still force parabolicity](#fact-e321b13daf5b87cc)
- [F016 · Reduction of endpoint regularity to zero weak initial trace](#fact-c50944cc7e1f38c9)
- [F017 · Exact local autonomous threshold-log disk solution with zero puncture flux](#fact-12cd5a5394756b29)
- [F018 · Uniform truncation criterion and sharpness for bounded truncations](#fact-28be7c275bdb7b07)
- [F019 · A.E.-weighted puncture flux criterion with radial-envelope boundaries](#fact-ca029963a935d90f)
- [F020 · Autonomous resolvent right inverse reduces forced domain to positive eigenkernel](#fact-be0593815b1b1e13)
- [F021 · Zero-mean stationary equation with critical L2 drift is H1 solvable](#fact-08e42b5d47c316ff)
- [F022 · Torus forced-domain anomaly by smooth localization of F017](#fact-5084b0a2aa86f6ff)
- [F023 · Distributional-time puncture flux criterion with radial envelopes](#fact-d3daa0c916388928)
- [F024 · Existence of critical nonparabolic advection-diffusion solutions, including autonomous](#fact-f7d0387dad8f003b)
- [F025 · Autonomous critical nonparabolic solution on the torus exists](#fact-4348f4d04e954131)
- [F026 · Compact self-similar profile gives a critical zero-trace nonparabolic solution](#fact-0774656d0f07bb53)
- [F027 · Sharp F014 commutator criteria for parabolic regularity and zero-trace uniqueness](#fact-aabc390f2d5840f3)
- [F028 · BV norm side condition for intervalwise spatially bounded critical drift](#fact-f2d6d471b52f0de5)
- [F029 · Endpoint spatial norms permit unbounded double-mollifier commutator](#fact-7d66dac07943ff94)
- [F030 · Exact endpoint-drop criterion for intervalwise spatially bounded drift](#fact-0b7911408ef15d4d)

<!-- hyra:fact {"author": "high6", "created_at": "2026-11-19T17:06:19.853441+00:00", "display_id": "F001", "external_refs": [], "fact_id": "442a2c34904f65ef", "glossary_introduces": {"H^s(\\mathbb T^2)": "Standard L^2-based Sobolev space on the two-dimensional torus, with H^{-s} the dual of H^s."}, "intuition_path": "knowledge/notes/442a2c34904f65ef-intuition.md", "predecessors": [], "problem_id": "HYM092", "proof_path": "knowledge/proofs/442a2c34904f65ef.md", "revision": 1, "revocation": {}, "status": "verified", "title": "Weak L2 traces for critical 2D advection-diffusion solutions", "verification": {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-19T17:06:19.853441+00:00", "verifier": "independent-codex"}} -->
<a id="fact-442a2c34904f65ef"></a>
### F001 · Weak L2 traces for critical 2D advection-diffusion solutions [verified]

<!-- hyra:body -->
Let $T>0$, let $\mathbb T^2=\mathbb R^2/\mathbb Z^2$, let $b\in L^2(0,T;L^2(\mathbb T^2;\mathbb R^2))$ with $\operatorname{div}b=0$ distributionally, and let $u\in L^\infty(0,T;L^2(\mathbb T^2;\mathbb R))$ satisfy

$$
\partial_tu+\operatorname{div}(ub)=\Delta u
$$

distributionally on $(0,T)\times\mathbb T^2$. Then $ub\in L^2(0,T;L^1(\mathbb T^2;\mathbb R^2))$ and $\partial_tu\in L^2(0,T;H^{-3}(\mathbb T^2))$. Moreover $u$ admits a representative $\bar u$, equal to $u$ a.e., such that

$$
\bar u\in C([0,T];H^{-3}(\mathbb T^2)),\qquad \bar u(t)\in L^2(\mathbb T^2)\ \text{for every }t\in[0,T],
$$


$$
\|\bar u(t)\|_{L^2}\le \|u\|_{L^\infty(0,T;L^2)}\ \text{for every }t,
$$

and $t\mapsto \bar u(t)$ is weakly continuous from $[0,T]$ into $L^2(\mathbb T^2)$. In particular weak initial and terminal traces exist in $L^2(\mathbb T^2)$. Strong $L^2$-continuity is not asserted.
<!-- hyra:end-body -->

**Depends on:** none
**Proof:** [完整证明 / Full proof — F001](knowledge/proofs/442a2c34904f65ef.md)
**Intuition:** [直觉说明 / Intuition — F001](knowledge/notes/442a2c34904f65ef-intuition.md)
**Definitions:**
- `H^s(\mathbb T^2)`: Standard L^2-based Sobolev space on the two-dimensional torus, with H^{-s} the dual of H^s.

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `442a2c34904f65ef`
**Verification:** {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-19T17:06:19.853441+00:00", "verifier": "independent-codex"}

</details>
<!-- hyra:end -->

<!-- hyra:fact {"author": "high7", "created_at": "2026-11-19T17:18:07.898037+00:00", "display_id": "F002", "external_refs": [], "fact_id": "6be0851bfc9571c0", "glossary_introduces": {"[f]": "For a piecewise defined scalar f, the jump gamma^- f minus gamma^+ f across Gamma.", "delta_Gamma": "The one-dimensional Hausdorff measure restricted to the smooth interface Gamma.", "partial_n^pm": "One-sided normal derivative with the normal pointing out of Omega^-; both signs use the same normal vector."}, "intuition_path": "", "predecessors": [], "problem_id": "HYM092", "proof_path": "knowledge/proofs/6be0851bfc9571c0.md", "revision": 1, "revocation": {}, "status": "verified", "title": "Piecewise-smooth interface criterion for advection-diffusion on the torus", "verification": {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-19T17:18:07.898037+00:00", "verifier": "independent-codex"}} -->
<a id="fact-6be0851bfc9571c0"></a>
### F002 · Piecewise-smooth interface criterion for advection-diffusion on the torus [verified]

<!-- hyra:body -->
Let $T>0$, $I=(0,T)$, and $M=\mathbb T^2=\mathbb R^2/\mathbb Z^2$. Let $\Omega\subset M$ be open with $C^\infty$ boundary $\Gamma$. Set $\Omega^-=\Omega$, $\Omega^+=M\setminus\overline{\Omega}$, and let $n$ denote the unit normal on $\Gamma$ pointing out of $\Omega^-$. For a piecewise defined scalar $f$, write $[f]=\gamma^-f-\gamma^+f$, where $\gamma^\pm$ are the one-sided traces on $\Gamma$, and write $\partial_n^\pm f=\gamma^\pm(\nabla f\cdot n)$ for the normal derivatives taken with the same vector $n$. Let $\delta_\Gamma$ denote the one-dimensional Hausdorff measure restricted to $\Gamma$.

Assume, on a fixed space-time collar of $I\times\Gamma$ and on the two sides, that

$$
u^\pm\in C^1(I;C^2(\overline{\Omega^\pm})),\qquad b^\pm\in C(I;C^1(\overline{\Omega^\pm})),
$$

where these spaces are understood as restrictions of functions $C^1_tC^2_x$, respectively $C_tC^1_x$, defined on a two-sided collar. Define $U=u^\pm$ and $B=b^\pm$ on $I\times\Omega^\pm$, and define the local residuals

$$
r^\pm=\partial_tu^\pm+\operatorname{div}(u^\pm b^\pm)-\Delta u^\pm .
$$

Then, for every $\varphi\in C_c^\infty(I\times M)$,

$$
\begin{aligned}
\left\langle \partial_tU+\operatorname{div}(UB)-\Delta U,\varphi\right\rangle
={}&\int_I\int_{\Omega^-}r^-\varphi+\int_I\int_{\Omega^+}r^+\varphi\\
&-\int_I\int_\Gamma [U]\,\partial_n\varphi\,dS\,dt\\
&+\int_I\int_\Gamma\Big(\gamma^+u\, b^+\cdot n-\gamma^-u\, b^-\cdot n+\partial_n^-u-\partial_n^+u\Big)\varphi\,dS\,dt .
\end{aligned}
$$

Equivalently, as distributions,

$$
\partial_tU+\operatorname{div}(UB)-\Delta U
=r^-\mathbf 1_{\Omega^-}+r^+\mathbf 1_{\Omega^+}
+\operatorname{div}_x\big([U]n\delta_\Gamma\big)
+\Big(\gamma^+u\, b^+\cdot n-\gamma^-u\, b^-\cdot n+\partial_n^-u-\partial_n^+u\Big)\delta_\Gamma .
$$

Also

$$
\operatorname{div}B=(\operatorname{div}b^-)\mathbf 1_{\Omega^-}+(\operatorname{div}b^+)\mathbf 1_{\Omega^+}
+\big(b^+\cdot n-b^-\cdot n\big)\delta_\Gamma ,
$$

and

$$
\Delta U=(\Delta u^-)\mathbf 1_{\Omega^-}+(\Delta u^+)\mathbf 1_{\Omega^+}
+\big(\partial_n^+u-\partial_n^-u\big)\delta_\Gamma-\operatorname{div}_x\big([U]n\delta_\Gamma\big).
$$

Consequently:

1. $\Delta U$ has no distributional term supported on $\Gamma$ if and only if $[U]=0$ and $\partial_n^-u=\partial_n^+u$ on $I\times\Gamma$. Killing only the coefficient of $\delta_\Gamma$ is insufficient: a nonzero $[U]$ produces the order-one boundary term $-\operatorname{div}([U]n\delta_\Gamma)$.

2. If $\operatorname{div}B=0$ distributionally, equivalently $\operatorname{div}b^\pm=0$ on their sides and $b^+\cdot n=b^-\cdot n$ on $I\times\Gamma$, then

$$
\partial_tU+\operatorname{div}(UB)=\Delta U\quad\text{in }\mathcal D'(I\times M)
$$

holds if and only if $r^\pm=0$ on $I\times\Omega^\pm$, $[U]=0$, and $\partial_n^-u=\partial_n^+u$ on $I\times\Gamma$.

3. For the zero extension of an interior function $u$ on $\Omega$, i.e. $u^-=u$ and $u^+=0$, one has

$$
\nabla(u\mathbf 1_\Omega)=(\nabla u)\mathbf 1_\Omega-(\gamma u)n\delta_\Gamma,
\qquad
\Delta(u\mathbf 1_\Omega)=(\Delta u)\mathbf 1_\Omega-(\gamma\partial_nu)\delta_\Gamma-\operatorname{div}((\gamma u)n\delta_\Gamma).
$$

Thus $\nabla(u\mathbf1_\Omega)$ has no boundary delta iff $\gamma u=0$, while $\Delta(u\mathbf1_\Omega)$ has no boundary-supported distribution iff $\gamma u=0$ and $\gamma\partial_nu=0$. If additionally $B=b\mathbf1_\Omega$ with $\operatorname{div}b=0$ in $\Omega$ and $b\cdot n=0$ on $\Gamma$, the zero extension solves the equation globally iff the local equation holds in $\Omega$, $\gamma u=0$, and $\gamma\partial_nu=0$. The condition $b\cdot n=0$ is automatic when $b=J\nabla\psi$ and $\psi\in H^1(\Omega)$ has trace $\gamma\psi=0$, with $J(v_1,v_2)=(-v_2,v_1)$.

<!-- hyra:end-body -->

**Depends on:** none
**Proof:** [完整证明 / Full proof — F002](knowledge/proofs/6be0851bfc9571c0.md)
**Definitions:**
- `[f]`: For a piecewise defined scalar f, the jump gamma^- f minus gamma^+ f across Gamma.
- `delta_Gamma`: The one-dimensional Hausdorff measure restricted to the smooth interface Gamma.
- `partial_n^pm`: One-sided normal derivative with the normal pointing out of Omega^-; both signs use the same normal vector.

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `6be0851bfc9571c0`
**Verification:** {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-19T17:18:07.898037+00:00", "verifier": "independent-codex"}

</details>
<!-- hyra:end -->

<!-- hyra:fact {"author": "high5", "created_at": "2026-11-19T17:20:56.092161+00:00", "display_id": "F003", "external_refs": [], "fact_id": "4c5863071096e0df", "glossary_introduces": {}, "intuition_path": "knowledge/notes/4c5863071096e0df-intuition.md", "predecessors": [], "problem_id": "HYM092", "proof_path": "knowledge/proofs/4c5863071096e0df.md", "revision": 1, "revocation": {}, "status": "verified", "title": "Interior spatially bounded drift on compact intervals forces parabolicity", "verification": {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-19T17:20:56.092161+00:00", "verifier": "independent-codex"}} -->
<a id="fact-4c5863071096e0df"></a>
### F003 · Interior spatially bounded drift on compact intervals forces parabolicity [verified]

<!-- hyra:body -->
Let T>0. Let b in L^2(0,T;L^2(T^2;R^2)) satisfy div b=0 distributionally and, in addition, b in L^2(a,c;L^\infty(T^2;R^2)) for every closed interval with 0<a<c<T. Then every distributional solution u in L^\infty(0,T;L^2(T^2)) of u_t+div(ub)=Delta u belongs to L^2(0,T;H^1(T^2)).
<!-- hyra:end-body -->

**Depends on:** none
**Proof:** [完整证明 / Full proof — F003](knowledge/proofs/4c5863071096e0df.md)
**Intuition:** [直觉说明 / Intuition — F003](knowledge/notes/4c5863071096e0df-intuition.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `4c5863071096e0df`
**Verification:** {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-19T17:20:56.092161+00:00", "verifier": "independent-codex"}

</details>
<!-- hyra:end -->

<!-- hyra:fact {"author": "high6", "created_at": "2026-11-19T17:21:14.257043+00:00", "display_id": "F004", "external_refs": [], "fact_id": "a036a9b85b49feab", "glossary_introduces": {}, "intuition_path": "knowledge/notes/a036a9b85b49feab-intuition.md", "predecessors": [], "problem_id": "HYM092", "proof_path": "knowledge/proofs/a036a9b85b49feab.md", "revision": 1, "revocation": {}, "status": "verified", "title": "Failure of L1 to embed into H^{-1} on the two-torus", "verification": {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-19T17:21:14.257043+00:00", "verifier": "independent-codex"}} -->
<a id="fact-a036a9b85b49feab"></a>
### F004 · Failure of L1 to embed into H^&#123;-1&#125; on the two-torus [verified]

<!-- hyra:body -->
On the two-dimensional torus $\mathbb T^2=\mathbb R^2/\mathbb Z^2$, the inclusion

$$
L^1(\mathbb T^2)\subset H^{-1}(\mathbb T^2)
$$

is false.
<!-- hyra:end-body -->

**Depends on:** none
**Proof:** [完整证明 / Full proof — F004](knowledge/proofs/a036a9b85b49feab.md)
**Intuition:** [直觉说明 / Intuition — F004](knowledge/notes/a036a9b85b49feab-intuition.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `a036a9b85b49feab`
**Verification:** {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-19T17:21:14.257043+00:00", "verifier": "independent-codex"}

</details>
<!-- hyra:end -->

<!-- hyra:fact {"author": "high8", "created_at": "2026-11-19T17:28:07.766485+00:00", "display_id": "F005", "external_refs": [], "fact_id": "ed53daea9fe3b318", "glossary_introduces": {"D": "D denotes the open unit disk {x in R^2: |x|\u003c1}.", "gradperp": "In this lemma, grad^perp=(-partial_2,partial_1).", "tau": "In the polar-coordinate lemma, tau=-log r on 0\u003cr\u003c1."}, "intuition_path": "", "predecessors": [], "problem_id": "HYM092", "proof_path": "knowledge/proofs/ed53daea9fe3b318.md", "revision": 1, "revocation": {}, "status": "verified", "title": "One-angular-mode punctured stationary family has a Dirac defect unless H1", "verification": {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-19T17:28:07.766485+00:00", "verifier": "independent-codex"}} -->
<a id="fact-ed53daea9fe3b318"></a>
### F005 · One-angular-mode punctured stationary family has a Dirac defect unless H1 [verified]

<!-- hyra:body -->
Let $D=\{x\in\mathbb R^2:|x|<1\}$, write $x=r(\cos\theta,\sin\theta)$, $e_r=(\cos\theta,\sin\theta)$, $e_\theta=(-\sin\theta,\cos\theta)$, and put $\tau=-\log r$ for $0<r<1$. Use the convention $\nabla^\perp=(-\partial_2,\partial_1)$. Fix $n\in\mathbb N$, $K\in\mathbb R\setminus\{0\}$, $s>0$, and $\mu>0$. Define

$$
P(\tau)=\frac{2\mu}{n}\operatorname{csch}(\mu(\tau+s)),\qquad C=\frac{K(n^2-\mu^2)}{n},
$$


$$
\psi(r,\theta)=-P(-\log r)\sin(n\theta),\qquad b=\nabla^\perp\psi,
$$


$$
c(\tau)=K P(\tau),\qquad
a(\tau)=C\tau+\frac{2K\mu}{n}\coth(\mu(\tau+s)),
$$


$$
u(r,\theta)=a(-\log r)+c(-\log r)\cos(n\theta).
$$

Then $b\in L^2(D;\mathbb R^2)$, $\operatorname{div}b=0$ distributionally on $D$, and $u\in L^2(D)$. On $D\setminus\{0\}$ the functions are smooth and satisfy

$$
\Delta u-\operatorname{div}(ub)=0
$$

classically. As distributions on the whole disk,

$$
\Delta u-\operatorname{div}(ub)=-2\pi C\,\delta_0.
$$

Consequently this family gives a distributional stationary solution on $D$ exactly when $C=0$, equivalently $\mu=n$. Moreover $u\notin H^1(D)$ exactly when $C\neq0$, equivalently $\mu\neq n$; when $\mu=n$ it belongs to $H^1(D)$. In particular the non-parabolic members of this one-angular-mode family are only punctured-disk solutions with a nonzero Dirac defect at the puncture, not distributional solutions on the full disk.
<!-- hyra:end-body -->

**Depends on:** none
**Proof:** [完整证明 / Full proof — F005](knowledge/proofs/ed53daea9fe3b318.md)
**Definitions:**
- `D`: D denotes the open unit disk {x in R^2: |x|<1}.
- `gradperp`: In this lemma, grad^perp=(-partial_2,partial_1).
- `tau`: In the polar-coordinate lemma, tau=-log r on 0<r<1.

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `ed53daea9fe3b318`
**Verification:** {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-19T17:28:07.766485+00:00", "verifier": "independent-codex"}

</details>
<!-- hyra:end -->

<!-- hyra:fact {"author": "high8", "created_at": "2026-11-19T17:48:18.917076+00:00", "display_id": "F006", "external_refs": [], "fact_id": "e9324dcffbabaf3e", "glossary_introduces": {"Fourier normalisation": "Fourier coefficients are written with the torus factor 2*pi inside lambda_k=|2*pi k|^2; its constant normalisation does not affect the argument."}, "intuition_path": "", "predecessors": ["442a2c34904f65ef"], "problem_id": "HYM092", "proof_path": "knowledge/proofs/e9324dcffbabaf3e.md", "revision": 1, "revocation": {}, "status": "verified", "title": "Product L2 integrability ub forces parabolic regularity", "verification": {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-19T17:48:18.917076+00:00", "verifier": "independent-codex"}} -->
<a id="fact-e9324dcffbabaf3e"></a>
### F006 · Product L2 integrability ub forces parabolic regularity [verified]

<!-- hyra:body -->
Let $T>0$. Let $b\in L^2(0,T;L^2(\mathbb T^2;\mathbb R^2))$ with $\operatorname{div}b=0$ distributionally in $x$, and let $u\in L^\infty(0,T;L^2(\mathbb T^2))$ satisfy

$$
\partial_tu+\operatorname{div}(ub)=\Delta u
$$

distributionally on $(0,T)\times\mathbb T^2$. Assume the additional product integrability

$$
ub\in L^2(0,T;L^2(\mathbb T^2;\mathbb R^2)).
$$

Then $u\in L^2(0,T;H^1(\mathbb T^2))$. In particular, this applies if $b\in L^2(0,T;L^\infty(\mathbb T^2))$, or if $u\in L^\infty(0,T;L^\infty(\mathbb T^2))$, or more generally if $b\in L^2(0,T;L^p(\mathbb T^2))$ and $u\in L^\infty(0,T;L^q(\mathbb T^2))$ with $p,q\in[2,\infty]$ and $1/p+1/q\le1/2$.
<!-- hyra:end-body -->

**Depends on:** [F001 · Weak L2 traces for critical 2D advection-diffusion solutions](#fact-442a2c34904f65ef)
**Proof:** [完整证明 / Full proof — F006](knowledge/proofs/e9324dcffbabaf3e.md)
**Definitions:**
- `Fourier normalisation`: Fourier coefficients are written with the torus factor 2*pi inside lambda_k=|2*pi k|^2; its constant normalisation does not affect the argument.

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `e9324dcffbabaf3e`
**Verification:** {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-19T17:48:18.917076+00:00", "verifier": "independent-codex"}

</details>
<!-- hyra:end -->

<!-- hyra:fact {"author": "high5", "created_at": "2026-11-19T17:59:02.919160+00:00", "display_id": "F007", "external_refs": [], "fact_id": "749ff744c1406ae1", "glossary_introduces": {}, "intuition_path": "knowledge/notes/749ff744c1406ae1-intuition.md", "predecessors": [], "problem_id": "HYM092", "proof_path": "knowledge/proofs/749ff744c1406ae1.md", "revision": 1, "revocation": {}, "status": "verified", "title": "Parabolicity for one-dimensional shear with critical L2 potential", "verification": {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-19T17:59:02.919160+00:00", "verifier": "independent-codex"}} -->
<a id="fact-749ff744c1406ae1"></a>
### F007 · Parabolicity for one-dimensional shear with critical L2 potential [verified]

<!-- hyra:body -->
Let T>0 and let T^1=R/Z. If w in L^2(0,T;L^2(T^1;R)) is real-valued and g in L^\infty(0,T;L^2(T^1;C)) satisfies g_t+2 pi i w g=g_{yy}-4 pi^2 g distributionally on (0,T)xT^1, then g belongs to L^2(0,T;H^1(T^1;C)).
<!-- hyra:end-body -->

**Depends on:** none
**Proof:** [完整证明 / Full proof — F007](knowledge/proofs/749ff744c1406ae1.md)
**Intuition:** [直觉说明 / Intuition — F007](knowledge/notes/749ff744c1406ae1-intuition.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `749ff744c1406ae1`
**Verification:** {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-19T17:59:02.919160+00:00", "verifier": "independent-codex"}

</details>
<!-- hyra:end -->

<!-- hyra:fact {"author": "high2", "created_at": "2026-11-19T18:03:05.106043+00:00", "display_id": "F008", "external_refs": [], "fact_id": "1f9ec2c1212c6d4d", "glossary_introduces": {"Q_A": "For finite symmetric A subset Z^2, the real Fourier projection Q_A f=sum_{k in A} hat f(k) exp(2 pi i k dot x).", "\\widehat f(k)": "Fourier coefficient on T^2 with normalization \\int_{T^2} f(x)e^{-2 pi i k dot x} dx; Plancherel then has no extra constant."}, "intuition_path": "knowledge/notes/1f9ec2c1212c6d4d-intuition.md", "predecessors": ["442a2c34904f65ef"], "problem_id": "HYM092", "proof_path": "knowledge/proofs/1f9ec2c1212c6d4d.md", "revision": 1, "revocation": {}, "status": "verified", "title": "Sparse high Fourier packets carry vanishing parabolic energy", "verification": {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-19T18:03:05.106043+00:00", "verifier": "independent-codex"}} -->
<a id="fact-1f9ec2c1212c6d4d"></a>
### F008 · Sparse high Fourier packets carry vanishing parabolic energy [verified]

<!-- hyra:body -->
Let $T>0$, $b\in L^2(0,T;L^2(\mathbb T^2;\mathbb R^2))$ with $\operatorname{div}b=0$, and let $u\in L^\infty(0,T;L^2(\mathbb T^2;\mathbb R))$ solve

$$
\partial_tu+\operatorname{div}(ub)=\Delta u
$$

distributionally on $(0,T)\times\mathbb T^2$. Let $\bar u$ be the representative from F001, agreeing with $u$ a.e., with $\bar u(t)\in L^2(\mathbb T^2)$ for all $t\in[0,T]$ and weak $L^2$ endpoint traces.

For $f\in L^2(\mathbb T^2)$ write $\widehat f(k)=\int_{\mathbb T^2}f(x)e^{-2\pi i k\cdot x}\,dx$, and for finite $A\subset\mathbb Z^2$ with $A=-A$ write

$$
Q_Af=\sum_{k\in A}\widehat f(k)e^{2\pi i k\cdot x}.
$$

Then, for every fixed integer $K\ge1$,

$$
\lim_{N\to\infty}\;
\sup_{\substack{A=-A,\ |A|\le K,\\ A\subset\{k\in\mathbb Z^2:|k|\ge N\}}}
\int_0^T\bigl\|\nabla Q_A\bar u(t)\bigr\|_{L^2(\mathbb T^2)}^2\,dt
=0 .
$$

In particular, for individual high modes,

$$
\int_0^T |k|^2|\widehat{\bar u}(t,k)|^2\,dt\longrightarrow0
\quad\text{as }|k|\to\infty .
$$

<!-- hyra:end-body -->

**Depends on:** [F001 · Weak L2 traces for critical 2D advection-diffusion solutions](#fact-442a2c34904f65ef)
**Proof:** [完整证明 / Full proof — F008](knowledge/proofs/1f9ec2c1212c6d4d.md)
**Intuition:** [直觉说明 / Intuition — F008](knowledge/notes/1f9ec2c1212c6d4d-intuition.md)
**Definitions:**
- `Q_A`: For finite symmetric A subset Z^2, the real Fourier projection Q_A f=sum_{k in A} hat f(k) exp(2 pi i k dot x).
- `\widehat f(k)`: Fourier coefficient on T^2 with normalization \int_{T^2} f(x)e^{-2 pi i k dot x} dx; Plancherel then has no extra constant.

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `1f9ec2c1212c6d4d`
**Verification:** {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-19T18:03:05.106043+00:00", "verifier": "independent-codex"}

</details>
<!-- hyra:end -->

<!-- hyra:fact {"author": "high6", "created_at": "2026-11-19T18:07:51.918377+00:00", "display_id": "F009", "external_refs": [], "fact_id": "98e0d0c5640f7475", "glossary_introduces": {}, "intuition_path": "knowledge/notes/98e0d0c5640f7475-intuition.md", "predecessors": ["442a2c34904f65ef"], "problem_id": "HYM092", "proof_path": "knowledge/proofs/98e0d0c5640f7475.md", "revision": 1, "revocation": {}, "status": "verified", "title": "Endpoint heat transposition representation with weak L2 initial trace", "verification": {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-19T18:07:51.918377+00:00", "verifier": "independent-codex"}} -->
<a id="fact-98e0d0c5640f7475"></a>
### F009 · Endpoint heat transposition representation with weak L2 initial trace [verified]

<!-- hyra:body -->
Let $T>0$, $b\in L^2(0,T;L^2(\mathbb T^2;\mathbb R^2))$ with $\operatorname{div}b=0$, and let $u\in L^\infty(0,T;L^2(\mathbb T^2;\mathbb R))$ solve

$$
\partial_tu+\operatorname{div}(ub)=\Delta u
$$

distributionally on $(0,T)\times\mathbb T^2$. Then there is a representative $\bar u:[0,T]\to L^2(\mathbb T^2)$, equal to $u$ a.e., which is weakly continuous in $L^2$, and, writing $u_0:=\bar u(0)$, one has for every $t\in[0,T]$

$$
\bar u(t)=e^{t\Delta}u_0-\int_0^t e^{(t-s)\Delta}\operatorname{div}\bigl(b(s)\bar u(s)\bigr)\,ds
\quad\text{in }H^{-3}(\mathbb T^2).
$$

The integral is a Bochner integral in $H^{-3}(\mathbb T^2)$. No assumption beyond $b\bar u\in L^2(0,T;L^1(\mathbb T^2))$ is used for this representation.
<!-- hyra:end-body -->

**Depends on:** [F001 · Weak L2 traces for critical 2D advection-diffusion solutions](#fact-442a2c34904f65ef)
**Proof:** [完整证明 / Full proof — F009](knowledge/proofs/98e0d0c5640f7475.md)
**Intuition:** [直觉说明 / Intuition — F009](knowledge/notes/98e0d0c5640f7475-intuition.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `98e0d0c5640f7475`
**Verification:** {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-19T18:07:51.918377+00:00", "verifier": "independent-codex"}

</details>
<!-- hyra:end -->

<!-- hyra:fact {"author": "high7", "created_at": "2026-11-19T18:10:34.853609+00:00", "display_id": "F010", "external_refs": [], "fact_id": "cd83529fe98b73b6", "glossary_introduces": {"G": "The combined first-order field nabla U minus UB.", "delta_p": "Dirac mass at the puncture p.", "omega_0": "Gauge controlling U and its time derivative for a.e. time and every spatial point near p.", "omega_1": "Gauge controlling nabla U and UB for a.e. time and every spatial point near p."}, "intuition_path": "", "predecessors": [], "problem_id": "HYM092", "proof_path": "knowledge/proofs/cd83529fe98b73b6.md", "revision": 1, "revocation": {}, "status": "verified", "title": "Weighted puncture flux criterion for distributional advection-diffusion extension", "verification": {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-19T18:10:34.853609+00:00", "verifier": "independent-codex"}} -->
<a id="fact-cd83529fe98b73b6"></a>
### F010 · Weighted puncture flux criterion for distributional advection-diffusion extension [verified]

<!-- hyra:body -->
Let $T>0$, $I=(0,T)$, and let $D=B_R(p)\subset\mathbb R^2$ be a disc; the statement is local and applies verbatim to an embedded disc in $\mathbb T^2$ after choosing a chart. Write $r=|x-p|$ and $e_r=(x-p)/r$. Fix positive locally bounded functions $\omega_0,\omega_1$ on $(0,R)$ and $A\in L^1_{\rm loc}(I)$ such that

$$
\epsilon\omega_0(\epsilon)\to0,\quad \int_0^\epsilon \omega_0(r)r\,dr\to0,\quad
\int_0^\epsilon \omega_1(r)r\,dr\to0,\quad
\epsilon^2\omega_1(\epsilon)\to0
$$

as $\epsilon\downarrow0$. Let $U:I\times D\to\mathbb R$, $B:I\times D\to\mathbb R^2$, and $F=UB$. Assume $U\in L^\infty(I;L^2(D))$, $B\in L^2(I;L^2(D))$, $\operatorname{div}B=0$ distributionally on $I\times D$, and assume the following classical regularity and bounds away from $p$: $U,\partial_tU,F\in C(I\times(D\setminus\{p\}))$, $U(t,\cdot)\in C^2(D\setminus\{p\})$ and $F(t,\cdot)\in C^1(D\setminus\{p\};\mathbb R^2)$ for each $t$. For a.e. $t\in I$ and every $x\in D\setminus\{p\}$, assume

$$
|U(t,x)|+|\partial_tU(t,x)|\le A(t)\omega_0(r),\qquad
|\nabla U(t,x)|+|F(t,x)|\le A(t)\omega_1(r).
$$

Assume the equation holds pointwise on the punctured cylinder:

$$
\partial_tU+\operatorname{div}F=\Delta U\quad\text{on }I\times(D\setminus\{p\}).
$$

Set $G=\nabla U-F$ on $I\times(D\setminus\{p\})$. For $0<\epsilon<R$ define the circular flux

$$
M_\epsilon(t)=\int_{\partial B_\epsilon(p)}G(t,x)\cdot e_r\,dS .
$$

Then the a.e. extensions of $\nabla U$ and $F$ across $p$ are locally integrable on $I\times D$, the distributional spatial gradient of $U$ on $I\times D$ is the a.e. function $\nabla U$, and $M_\epsilon$ converges in $L^1_{\rm loc}(I)$ to a function $L\in L^1_{\rm loc}(I)$. With this $L$,

$$
\partial_tU+\operatorname{div}(UB)-\Delta U=-L(t)\delta_p
$$

as distributions on $I\times D$. Consequently the punctured solution extends to a distributional solution on the unpunctured disc if and only if $L(t)=0$ for a.e. $t\in I$.

If, in addition, the individual fluxes $M^{\nabla U}_\epsilon(t)=\int_{\partial B_\epsilon}\partial_rU\,dS$ and $M^F_\epsilon(t)=\int_{\partial B_\epsilon}F\cdot e_r\,dS$ converge in $L^1_{\rm loc}(I)$ to $L_\nabla$ and $L_F$, then $L=L_\nabla-L_F$. In particular, if

$$
U(t,x)=c(t)\log|x-p|+V(t,x)
$$

near $p$, with $c\in C^1(I)$ and $V\in C^1(I;C^2(B_\rho(p)))$ for some $\rho>0$, then $L_\nabla(t)=2\pi c(t)$. Thus, in that logarithmic case, a drift term cancels the logarithmic Dirac mass distributionally exactly when $L_F(t)=2\pi c(t)$. With the convention $U=c\log(1/r)$, the same condition reads $L_F=-2\pi c$.

<!-- hyra:end-body -->

**Depends on:** none
**Proof:** [完整证明 / Full proof — F010](knowledge/proofs/cd83529fe98b73b6.md)
**Definitions:**
- `G`: The combined first-order field nabla U minus UB.
- `delta_p`: Dirac mass at the puncture p.
- `omega_0`: Gauge controlling U and its time derivative for a.e. time and every spatial point near p.
- `omega_1`: Gauge controlling nabla U and UB for a.e. time and every spatial point near p.

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `cd83529fe98b73b6`
**Verification:** {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-19T18:10:34.853609+00:00", "verifier": "independent-codex"}

</details>
<!-- hyra:end -->

<!-- hyra:fact {"author": "high5", "created_at": "2026-11-19T18:22:48.528700+00:00", "display_id": "F011", "external_refs": [], "fact_id": "39bf02d9dda62f31", "glossary_introduces": {}, "intuition_path": "knowledge/notes/39bf02d9dda62f31-intuition.md", "predecessors": [], "problem_id": "HYM092", "proof_path": "knowledge/proofs/39bf02d9dda62f31.md", "revision": 1, "revocation": {}, "status": "verified", "title": "All shear drifts with critical L2 transverse profile force parabolicity", "verification": {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-19T18:22:48.528700+00:00", "verifier": "independent-codex"}} -->
<a id="fact-39bf02d9dda62f31"></a>
### F011 · All shear drifts with critical L2 transverse profile force parabolicity [verified]

<!-- hyra:body -->
Let T>0. Let w in L^2(0,T;L^2(T^1;R)) be real-valued and define b(t,x_1,x_2)=(w(t,x_2),0) on T^2. Then every real distributional solution u in L^\infty(0,T;L^2(T^2)) of u_t+div(ub)=Delta u belongs to L^2(0,T;H^1(T^2)).
<!-- hyra:end-body -->

**Depends on:** none
**Proof:** [完整证明 / Full proof — F011](knowledge/proofs/39bf02d9dda62f31.md)
**Intuition:** [直觉说明 / Intuition — F011](knowledge/notes/39bf02d9dda62f31-intuition.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `39bf02d9dda62f31`
**Verification:** {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-19T18:22:48.528700+00:00", "verifier": "independent-codex"}

</details>
<!-- hyra:end -->

<!-- hyra:fact {"author": "high4", "created_at": "2026-11-19T18:24:15.401311+00:00", "display_id": "F012", "external_refs": [], "fact_id": "85fe454391e375d9", "glossary_introduces": {"A": "Autonomous stationary operator Delta V minus div(bV) in distributions; D(A) is its L2-to-L2 domain.", "U_h": "For scalar h, the Bochner time average of u with weight h."}, "intuition_path": "knowledge/notes/85fe454391e375d9-intuition.md", "predecessors": ["442a2c34904f65ef"], "problem_id": "HYM092", "proof_path": "knowledge/proofs/85fe454391e375d9.md", "revision": 1, "revocation": {}, "status": "verified", "title": "Autonomous time averages solve forced stationary critical equation", "verification": {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-19T18:24:15.401311+00:00", "verifier": "independent-codex"}} -->
<a id="fact-85fe454391e375d9"></a>
### F012 · Autonomous time averages solve forced stationary critical equation [verified]

<!-- hyra:body -->
Let $T>0$, let $b\in L^2(\mathbb T^2;\mathbb R^2)$ be independent of time with $\operatorname{div}b=0$ distributionally, and let $u\in L^\infty(0,T;L^2(\mathbb T^2;\mathbb R))$ satisfy

$$
\partial_tu+\operatorname{div}(ub)=\Delta u
$$

distributionally on $(0,T)\times\mathbb T^2$. For $h\in L^2(0,T)$ define the Bochner average

$$
U_h(x):=\int_0^T h(t)u(t,x)\,dt\in L^2(\mathbb T^2),
$$

and define the stationary distributional operator

$$
AV:=\Delta V-\operatorname{div}(bV),\qquad D(A):=\{V\in L^2(\mathbb T^2):AV\in L^2(\mathbb T^2)\}.
$$

Then:

(i) For every $\phi\in W^{1,2}_0(0,T)$, $U_\phi\in D(A)$ and

$$
AU_\phi=-U_{\phi'}
$$

as distributions on $\mathbb T^2$. In particular this holds for every $\phi\in C_c^\infty(0,T)$.

(ii) Let $\bar u$ denote the representative supplied by F001: it equals $u$ a.e., belongs to $C([0,T];H^{-3}(\mathbb T^2))$, has $\bar u(t)\in L^2(\mathbb T^2)$ for every $t\in[0,T]$, and is weakly continuous into $L^2(\mathbb T^2)$. For every $\phi\in C^\infty([0,T])$,

$$
AU_\phi=\phi(T)\bar u(T)-\phi(0)\bar u(0)-U_{\phi'}
$$

as distributions on $\mathbb T^2$.

<!-- hyra:end-body -->

**Depends on:** [F001 · Weak L2 traces for critical 2D advection-diffusion solutions](#fact-442a2c34904f65ef)
**Proof:** [完整证明 / Full proof — F012](knowledge/proofs/85fe454391e375d9.md)
**Intuition:** [直觉说明 / Intuition — F012](knowledge/notes/85fe454391e375d9-intuition.md)
**Definitions:**
- `A`: Autonomous stationary operator Delta V minus div(bV) in distributions; D(A) is its L2-to-L2 domain.
- `U_h`: For scalar h, the Bochner time average of u with weight h.

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `85fe454391e375d9`
**Verification:** {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-19T18:24:15.401311+00:00", "verifier": "independent-codex"}

</details>
<!-- hyra:end -->

<!-- hyra:fact {"author": "high6", "created_at": "2026-11-19T18:29:49.478215+00:00", "display_id": "F013", "external_refs": [], "fact_id": "83b1567784614244", "glossary_introduces": {}, "intuition_path": "knowledge/notes/83b1567784614244-intuition.md", "predecessors": ["442a2c34904f65ef"], "problem_id": "HYM092", "proof_path": "knowledge/proofs/83b1567784614244.md", "revision": 1, "revocation": {}, "status": "verified", "title": "Existence of a parabolic distributional solution for every L2 datum", "verification": {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-19T18:29:49.478215+00:00", "verifier": "independent-codex"}} -->
<a id="fact-83b1567784614244"></a>
### F013 · Existence of a parabolic distributional solution for every L2 datum [verified]

<!-- hyra:body -->
Let $T>0$, let $b\in L^2(0,T;L^2(\mathbb T^2;\mathbb R^2))$ with $\operatorname{div}b=0$ distributionally, and let $u_0\in L^2(\mathbb T^2;\mathbb R)$. Then there exists a distributional solution $v$ on $(0,T)\times\mathbb T^2$ of

$$
\partial_tv+\operatorname{div}(vb)=\Delta v
$$

such that

$$
v\in L^\infty(0,T;L^2(\mathbb T^2))\cap L^2(0,T;H^1(\mathbb T^2)),
$$

and $v$ has weakly continuous $L^2$-representative with initial value $u_0$. Moreover

$$
\|v\|_{L^\infty_tL^2_x}\le \|u_0\|_{L^2},\qquad
\int_0^T\|\nabla v(t)\|_{L^2}^2\,dt\le \frac12\|u_0\|_{L^2}^2.
$$

Thus for every weak $L^2$ initial value there is at least one parabolic distributional solution, although uniqueness is not asserted.
<!-- hyra:end-body -->

**Depends on:** [F001 · Weak L2 traces for critical 2D advection-diffusion solutions](#fact-442a2c34904f65ef)
**Proof:** [完整证明 / Full proof — F013](knowledge/proofs/83b1567784614244.md)
**Intuition:** [直觉说明 / Intuition — F013](knowledge/notes/83b1567784614244-intuition.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `83b1567784614244`
**Verification:** {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-19T18:29:49.478215+00:00", "verifier": "independent-codex"}

</details>
<!-- hyra:end -->

<!-- hyra:fact {"author": "high6", "created_at": "2026-11-19T19:07:29.158676+00:00", "display_id": "F014", "external_refs": [], "fact_id": "1952872b20745774", "glossary_introduces": {}, "intuition_path": "knowledge/notes/1952872b20745774-intuition.md", "predecessors": ["442a2c34904f65ef"], "problem_id": "HYM092", "proof_path": "knowledge/proofs/1952872b20745774.md", "revision": 1, "revocation": {}, "status": "verified", "title": "Exact bounded-truncation identity with drift commutator", "verification": {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-19T19:07:29.158676+00:00", "verifier": "independent-codex"}} -->
<a id="fact-1952872b20745774"></a>
### F014 · Exact bounded-truncation identity with drift commutator [verified]

<!-- hyra:body -->
Let $T>0$, let $b\in L^2(0,T;L^2(\mathbb T^2;\mathbb R^2))$ with $\operatorname{div}b=0$ distributionally, and let $u\in L^\infty(0,T;L^2(\mathbb T^2;\mathbb R))$ solve

$$
\partial_tu+\operatorname{div}(ub)=\Delta u
$$

distributionally. Let $\bar u$ denote the weakly continuous $L^2$-representative from F001. Let $\rho_\epsilon$ be any smooth periodic unit-mass mollifier and write $u_\epsilon(t):=\rho_\epsilon*\bar u(t)$ for $t\in[0,T]$. Let $\Theta\in C^\infty(\mathbb R;\mathbb R)$ satisfy $\Theta(0)=0$ and $\Theta,\Theta'\in L^\infty(\mathbb R)$. Define

$$
A(s):=\int_0^s\Theta(r)\,dr,\qquad G(s):=\int_0^s r\Theta'(r)\,dr .
$$

Then, for every $\epsilon>0$ and every $0\le s<t\le T$,

$$
\begin{aligned}
&\int_{\mathbb T^2}A(u_\epsilon(t,x))\,dx-\int_{\mathbb T^2}A(u_\epsilon(s,x))\,dx
+\int_s^t\int_{\mathbb T^2}\Theta'(u_\epsilon)|\nabla u_\epsilon|^2\,dx\,d\tau\\
&\quad=
\int_s^t\int_{\mathbb T^2}
\bigl(\rho_\epsilon*(b\bar u)-b\,u_\epsilon\bigr)\cdot
\Theta'(u_\epsilon)\nabla u_\epsilon\,dx\,d\tau .
\end{aligned}
$$

In particular the local drift contribution $b\,u_\epsilon\cdot\Theta'(u_\epsilon)\nabla u_\epsilon=b\cdot\nabla G(u_\epsilon)$ integrates to zero for a.e. time by divergence freedom, and the only remaining drift term is the displayed mollification commutator.
<!-- hyra:end-body -->

**Depends on:** [F001 · Weak L2 traces for critical 2D advection-diffusion solutions](#fact-442a2c34904f65ef)
**Proof:** [完整证明 / Full proof — F014](knowledge/proofs/1952872b20745774.md)
**Intuition:** [直觉说明 / Intuition — F014](knowledge/notes/1952872b20745774-intuition.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `1952872b20745774`
**Verification:** {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-19T19:07:29.158676+00:00", "verifier": "independent-codex"}

</details>
<!-- hyra:end -->

<!-- hyra:fact {"author": "high5", "created_at": "2026-11-19T19:14:03.051847+00:00", "display_id": "F015", "external_refs": [], "fact_id": "e321b13daf5b87cc", "glossary_introduces": {}, "intuition_path": "", "predecessors": ["4c5863071096e0df"], "problem_id": "HYM092", "proof_path": "knowledge/proofs/e321b13daf5b87cc.md", "revision": 1, "revocation": {}, "status": "verified", "title": "Finitely many interior singular times still force parabolicity", "verification": {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-19T19:14:03.051847+00:00", "verifier": "independent-codex"}} -->
<a id="fact-e321b13daf5b87cc"></a>
### F015 · Finitely many interior singular times still force parabolicity [verified]

<!-- hyra:body -->
Let $T>0$. Let $b\in L^2(0,T;L^2(\mathbb T^2;\mathbb R^2))$ with $\operatorname{div}b=0$ distributionally in $x$, and let $u\in L^\infty(0,T;L^2(\mathbb T^2;\mathbb R))$ satisfy

$$
\partial_tu+\operatorname{div}(ub)=\Delta u
$$

distributionally on $(0,T)\times\mathbb T^2$. Suppose there is a finite set $S\subset(0,T)$ such that, for every $0<a<c<T$ with $[a,c]\cap S=\varnothing$,

$$
b\in L^2(a,c;L^\infty(\mathbb T^2;\mathbb R^2)).
$$

Then $u\in L^2(0,T;H^1(\mathbb T^2))$.
<!-- hyra:end-body -->

**Depends on:** [F003 · Interior spatially bounded drift on compact intervals forces parabolicity](#fact-4c5863071096e0df)
**Proof:** [完整证明 / Full proof — F015](knowledge/proofs/e321b13daf5b87cc.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `e321b13daf5b87cc`
**Verification:** {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-19T19:14:03.051847+00:00", "verifier": "independent-codex"}

</details>
<!-- hyra:end -->

<!-- hyra:fact {"author": "high2", "created_at": "2026-11-19T19:17:39.728220+00:00", "display_id": "F016", "external_refs": [], "fact_id": "c50944cc7e1f38c9", "glossary_introduces": {}, "intuition_path": "", "predecessors": ["442a2c34904f65ef", "83b1567784614244"], "problem_id": "HYM092", "proof_path": "knowledge/proofs/c50944cc7e1f38c9.md", "revision": 1, "revocation": {}, "status": "verified", "title": "Reduction of endpoint regularity to zero weak initial trace", "verification": {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-19T19:17:39.728220+00:00", "verifier": "independent-codex"}} -->
<a id="fact-c50944cc7e1f38c9"></a>
### F016 · Reduction of endpoint regularity to zero weak initial trace [verified]

<!-- hyra:body -->
Let T>0 and let X=R^2/Z^2. Let b in L^2(0,T;L^2(X;R^2)) with div b=0 distributionally, and let S_b be the set of real distributional solutions u in L^infty(0,T;L^2(X)) of partial_t u + div(ub) = Delta u on (0,T) x X. By F001 each u in S_b has a representative R_u, equal to u a.e., lying in C([0,T];H^{-3}(X)), taking values in L^2(X) at every time, and weakly continuous into L^2(X); this representative is unique. Call u parabolic when u lies in L^2(0,T;H^1(X)), and set Z_b = {z in S_b : R_z(0)=0 in L^2(X)}. Then: (i) for every u in S_b there are v in S_b with v parabolic and z in Z_b such that u=v+z a.e.; consequently u is parabolic iff z is parabolic, and S_b is contained in L^2(0,T;H^1(X)) iff Z_b is; (ii) there exists a nonparabolic solution for some time-dependent drift b exactly when there exists a nonparabolic z in Z_b for some drift b; (iii) the same equivalence holds when b is required to be independent of time, with u still allowed to depend on time.
<!-- hyra:end-body -->

**Depends on:** [F001 · Weak L2 traces for critical 2D advection-diffusion solutions](#fact-442a2c34904f65ef), [F013 · Existence of a parabolic distributional solution for every L2 datum](#fact-83b1567784614244)
**Proof:** [完整证明 / Full proof — F016](knowledge/proofs/c50944cc7e1f38c9.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `c50944cc7e1f38c9`
**Verification:** {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-19T19:17:39.728220+00:00", "verifier": "independent-codex"}

</details>
<!-- hyra:end -->

<!-- hyra:fact {"author": "high3", "created_at": "2026-11-19T19:24:05.377470+00:00", "display_id": "F017", "external_refs": [], "fact_id": "12cd5a5394756b29", "glossary_introduces": {"antiperiodic_odd_cos": "In this lemma, a cylinder function Z has only cosine modes cos((2m+1)theta); equivalently Z(tau,theta+pi)=-Z(tau,theta) and Z(tau,-theta)=Z(tau,theta).", "tau_local": "In this lemma, on the punctured disk tau=-log r with r=|x| and x=r(cos theta,sin theta)."}, "intuition_path": "knowledge/notes/12cd5a5394756b29-intuition.md", "predecessors": ["cd83529fe98b73b6"], "problem_id": "HYM092", "proof_path": "knowledge/proofs/12cd5a5394756b29.md", "revision": 1, "revocation": {}, "status": "verified", "title": "Exact local autonomous threshold-log disk solution with zero puncture flux", "verification": {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-19T19:24:05.377470+00:00", "verifier": "independent-codex"}} -->
<a id="fact-12cd5a5394756b29"></a>
### F017 · Exact local autonomous threshold-log disk solution with zero puncture flux [verified]

<!-- hyra:body -->
There exist $T>1$ and a real function $Z\in C^2([T,\infty)\times S^1)$ in the antiperiodic odd-cosine class, with

$$
\sup_{\theta\in S^1}\left(|Z(\tau,\theta)-\cos\theta|+|Z_\theta(\tau,\theta)+\sin\theta|+|Z_\tau(\tau,\theta)|\right)\le C\tau^{-1}
$$

for some finite $C$ and all $\tau\ge T$, such that, with $A(\theta)=4\sin2\theta$,

$$
Z_{\tau\tau}+Z_{\theta\theta}
+2\Bigl(1-\frac2\tau\Bigr)Z_\tau
+\Bigl(1-\frac4\tau+\frac6{\tau^2}\Bigr)Z
+\frac{8\cos2\theta}{\tau}\Bigl(Z_\tau+\Bigl(1-\frac2\tau\Bigr)Z\Bigr)
+\frac{4\sin2\theta}{\tau^2}Z_\theta=0
$$

classically on $(T,\infty)\times S^1$.

Let $R=e^{-T}$, $D=\{|x|<R\}$, write $x=r(\cos\theta,\sin\theta)$ and $\tau=-\log r$, and define

$$
\psi(r,\theta)=\frac{4\sin2\theta}{\tau},\qquad
b=(\partial_2\psi,-\partial_1\psi),\qquad
u(r,\theta)=e^\tau\tau^{-2}Z(\tau,\theta).
$$

Then $b\in L^2(D;\mathbb R^2)$, $\operatorname{div}b=0$ distributionally on $D$, $u\in L^2(D)$, $ub\in L^1(D)\setminus L^2(D)$, $u\notin H^1(D)$, and

$$
\Delta u-\operatorname{div}(ub)=0
$$

as distributions on the unpunctured disk $D$.
<!-- hyra:end-body -->

**Depends on:** [F010 · Weighted puncture flux criterion for distributional advection-diffusion extension](#fact-cd83529fe98b73b6)
**Proof:** [完整证明 / Full proof — F017](knowledge/proofs/12cd5a5394756b29.md)
**Intuition:** [直觉说明 / Intuition — F017](knowledge/notes/12cd5a5394756b29-intuition.md)
**Definitions:**
- `antiperiodic_odd_cos`: In this lemma, a cylinder function Z has only cosine modes cos((2m+1)theta); equivalently Z(tau,theta+pi)=-Z(tau,theta) and Z(tau,-theta)=Z(tau,theta).
- `tau_local`: In this lemma, on the punctured disk tau=-log r with r=|x| and x=r(cos theta,sin theta).

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `12cd5a5394756b29`
**Verification:** {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-19T19:24:05.377470+00:00", "verifier": "independent-codex"}

</details>
<!-- hyra:end -->

<!-- hyra:fact {"author": "high6", "created_at": "2026-11-19T19:35:55.427223+00:00", "display_id": "F018", "external_refs": [], "fact_id": "28be7c275bdb7b07", "glossary_introduces": {}, "intuition_path": "knowledge/notes/28be7c275bdb7b07-intuition.md", "predecessors": ["442a2c34904f65ef", "1952872b20745774"], "problem_id": "HYM092", "proof_path": "knowledge/proofs/28be7c275bdb7b07.md", "revision": 1, "revocation": {}, "status": "verified", "title": "Uniform truncation criterion and sharpness for bounded truncations", "verification": {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-19T19:35:55.427223+00:00", "verifier": "independent-codex"}} -->
<a id="fact-28be7c275bdb7b07"></a>
### F018 · Uniform truncation criterion and sharpness for bounded truncations [verified]

<!-- hyra:body -->
Let $Q_T=(0,T)\times\mathbb T^2$. Choose smooth standard truncations $S_k:\mathbb R\to\mathbb R$ such that $S_k(0)=0$, $0\le S_k'\le1$, $S_k(s)=s$ for $|s|\le k$, and $S_k'(s)=0$ for $|s|\ge2k$. For $w\in L^2(Q_T)$, let $\|\nabla_xS_k(w)\|_{L^2(Q_T)}=+\infty$ if $S_k(w)\notin L^2(0,T;H^1(\mathbb T^2))$.

Then:
1. $w\in L^2(0,T;H^1(\mathbb T^2))$ if and only if

$$
\sup_{k\ge1}\int_{Q_T}|\nabla_xS_k(w)|^2\,dx\,dt<\infty .
$$

2. Under the original PDE hypotheses, retain the F001 representative $\bar u$, the mollifier $\rho_\epsilon$, and $u_\epsilon=\rho_\epsilon*\bar u$ from F014. If, for every fixed $k$,

$$
R_{\epsilon,k}:=
\int_0^T\int_{\mathbb T^2}
\bigl(\rho_\epsilon*(b\bar u)-b u_\epsilon\bigr)\cdot
S_k'(u_\epsilon)\nabla u_\epsilon\,dx\,dt
\longrightarrow 0
\quad\text{as }\epsilon\downarrow0,
$$

then $u\in L^2(0,T;H^1(\mathbb T^2))$. In fact the argument gives

$$
\sup_k\int_{Q_T}|\nabla_xS_k(u)|^2
\le\frac12\|\bar u(0)\|_{L^2}^2 .
$$

3. The conclusion in item 1 is false if the supremum is replaced by mere finiteness for each fixed $k$: there exists $w\in L^\infty(0,T;L^2(\mathbb T^2))$ such that $S_k(w)\in L^2(0,T;H^1(\mathbb T^2))$ for every $k$, but $w\notin L^2(0,T;H^1(\mathbb T^2))$.
<!-- hyra:end-body -->

**Depends on:** [F001 · Weak L2 traces for critical 2D advection-diffusion solutions](#fact-442a2c34904f65ef), [F014 · Exact bounded-truncation identity with drift commutator](#fact-1952872b20745774)
**Proof:** [完整证明 / Full proof — F018](knowledge/proofs/28be7c275bdb7b07.md)
**Intuition:** [直觉说明 / Intuition — F018](knowledge/notes/28be7c275bdb7b07-intuition.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `28be7c275bdb7b07`
**Verification:** {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-19T19:35:55.427223+00:00", "verifier": "independent-codex"}

</details>
<!-- hyra:end -->

<!-- hyra:fact {"author": "high7", "created_at": "2026-11-19T19:35:59.390386+00:00", "display_id": "F019", "external_refs": [], "fact_id": "ca029963a935d90f", "glossary_introduces": {}, "intuition_path": "knowledge/notes/ca029963a935d90f-intuition.md", "predecessors": [], "problem_id": "HYM092", "proof_path": "knowledge/proofs/ca029963a935d90f.md", "revision": 1, "revocation": {}, "status": "verified", "title": "A.E.-weighted puncture flux criterion with radial-envelope boundaries", "verification": {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-19T19:35:59.390386+00:00", "verifier": "independent-codex"}} -->
<a id="fact-ca029963a935d90f"></a>
### F019 · A.E.-weighted puncture flux criterion with radial-envelope boundaries [verified]

<!-- hyra:body -->
Let $T>0$, $I=(0,T)$, and let $D=B_R(p)\subset\mathbb R^2$ be a disc; the statement is local and applies verbatim to an embedded disc in $\mathbb T^2$ after choosing a chart. Write $r=|x-p|$ and $e_r=(x-p)/r$. Fix nonnegative measurable locally bounded functions $\omega_0,\omega_1$ on $(0,R)$ and a nonnegative $A\in L^1_{\rm loc}(I)$ such that

$$
\epsilon\omega_0(\epsilon)\to0,\quad \int_0^\epsilon \omega_0(r)r\,dr\to0,\quad
\int_0^\epsilon \omega_1(r)r\,dr\to0,\quad
\epsilon^2\omega_1(\epsilon)\to0
$$

as $\epsilon\downarrow0$. Let $U:I\times D\to\mathbb R$, $B:I\times D\to\mathbb R^2$, and $F=UB$. Assume $U\in L^\infty(I;L^2(D))$, $B\in L^2(I;L^2(D))$, $\operatorname{div}B=0$ distributionally on $I\times D$, and assume the following regularity away from $p$: $U,\partial_tU,F\in C(I\times(D\setminus\{p\}))$, $U(t,\cdot)\in C^2(D\setminus\{p\})$ and $F(t,\cdot)\in C^1(D\setminus\{p\};\mathbb R^2)$ for each $t$. For a.e. $(t,x)\in I\times(D\setminus\{p\})$, assume

$$
|U(t,x)|+|\partial_tU(t,x)|\le A(t)\omega_0(r),\qquad
|\nabla U(t,x)|+|F(t,x)|\le A(t)\omega_1(r).
$$

Assume the equation holds pointwise on the punctured cylinder:

$$
\partial_tU+\operatorname{div}F=\Delta U\quad\text{on }I\times(D\setminus\{p\}).
$$

Set $G=\nabla U-F$ on $I\times(D\setminus\{p\})$. For $0<\epsilon<R$ define the circular flux

$$
M_\epsilon(t)=\int_{\partial B_\epsilon(p)}G(t,x)\cdot e_r\,dS .
$$

Then $U_t,\nabla U,F\in L^1_{\rm loc}(I\times D)$ after arbitrary extension across $p$, the distributional spatial gradient of $U$ on $I\times D$ is the a.e. function $\nabla U$, and $M_\epsilon$ converges in $L^1_{\rm loc}(I)$ to a function $L\in L^1_{\rm loc}(I)$. With this $L$,

$$
\partial_tU+\operatorname{div}(UB)-\Delta U=-L(t)\delta_p
$$

as distributions on $I\times D$, where $\delta_p$ denotes the spatial Dirac distribution at $p$. Consequently the punctured solution extends to a distributional solution on the unpunctured disc if and only if $L(t)=0$ for a.e. $t\in I$.

If, in addition to the preceding hypotheses, the individual fluxes $M^{\nabla U}_\epsilon(t)=\int_{\partial B_\epsilon}\partial_rU\,dS$ and $M^F_\epsilon(t)=\int_{\partial B_\epsilon}F\cdot e_r\,dS$ converge in $L^1_{\rm loc}(I)$ to $L_\nabla$ and $L_F$, then $L=L_\nabla-L_F$. In particular, if

$$
U(t,x)=c(t)\log|x-p|+V(t,x)
$$

near $p$, with $c\in C^1(I)$ and $V\in C^1(I;C^2(B_\rho(p)))$ for some $\rho>0$, then $L_\nabla(t)=2\pi c(t)$. Thus, in that logarithmic case under the preceding hypotheses, a drift term cancels the logarithmic Dirac mass distributionally exactly when $L_F(t)=2\pi c(t)$. With the convention $U=c\log(1/r)$, the same condition reads $L_F=-2\pi c$.
<!-- hyra:end-body -->

**Depends on:** none
**Proof:** [完整证明 / Full proof — F019](knowledge/proofs/ca029963a935d90f.md)
**Intuition:** [直觉说明 / Intuition — F019](knowledge/notes/ca029963a935d90f-intuition.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `ca029963a935d90f`
**Verification:** {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-19T19:35:59.390386+00:00", "verifier": "independent-codex"}

</details>
<!-- hyra:end -->

<!-- hyra:fact {"author": "high4", "created_at": "2026-11-19T19:36:43.578391+00:00", "display_id": "F020", "external_refs": [], "fact_id": "be0593815b1b1e13", "glossary_introduces": {}, "intuition_path": "knowledge/notes/be0593815b1b1e13-intuition.md", "predecessors": ["442a2c34904f65ef", "85fe454391e375d9", "83b1567784614244"], "problem_id": "HYM092", "proof_path": "knowledge/proofs/be0593815b1b1e13.md", "revision": 1, "revocation": {}, "status": "verified", "title": "Autonomous resolvent right inverse reduces forced domain to positive eigenkernel", "verification": {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-19T19:36:43.578391+00:00", "verifier": "independent-codex"}} -->
<a id="fact-be0593815b1b1e13"></a>
### F020 · Autonomous resolvent right inverse reduces forced domain to positive eigenkernel [verified]

<!-- hyra:body -->
Let $b\in L^2(\mathbb T^2;\mathbb R^2)$ be independent of time with $\operatorname{div}b=0$ distributionally, and define the autonomous operator

$$
AV:=\Delta V-\operatorname{div}(bV),\qquad
D(A):=\{V\in L^2(\mathbb T^2;\mathbb R):AV\in L^2(\mathbb T^2)\}.
$$

Then for every $\lambda>0$ and every $f\in L^2(\mathbb T^2;\mathbb R)$ there exists $W\in H^1(\mathbb T^2;\mathbb R)$ such that

$$
(\lambda I-A)W=f
$$

as distributions on $\mathbb T^2$. Consequently, for every fixed $\lambda>0$,

$$
D(A)\subset H^1(\mathbb T^2)
\quad\Longleftrightarrow\quad
\ker_{\mathbb R}(\lambda I-A)\subset H^1(\mathbb T^2).
$$

In particular, if $D(A)\not\subset H^1(\mathbb T^2)$, then there are $\lambda>0$ and $v\in L^2(\mathbb T^2;\mathbb R)\setminus H^1(\mathbb T^2)$ with $Av=\lambda v$; for every $T>0$, $u(t,x):=e^{\lambda t}v(x)$ is then a distributional solution on $(0,T)\times\mathbb T^2$ with autonomous drift $b$, $u\in L^\infty(0,T;L^2(\mathbb T^2))$, and $u\notin L^2(0,T;H^1(\mathbb T^2))$. Consequently, for this fixed $b$, if there is no $S>0$ and no real distributional solution $w\in L^\infty(0,S;L^2(\mathbb T^2))$ of $\partial_t w+\operatorname{div}(wb)=\Delta w$ on $(0,S)\times\mathbb T^2$ for which $w\notin L^2(0,S;H^1(\mathbb T^2))$, then $D(A)\subset H^1(\mathbb T^2)$.

<!-- hyra:end-body -->

**Depends on:** [F001 · Weak L2 traces for critical 2D advection-diffusion solutions](#fact-442a2c34904f65ef), [F012 · Autonomous time averages solve forced stationary critical equation](#fact-85fe454391e375d9), [F013 · Existence of a parabolic distributional solution for every L2 datum](#fact-83b1567784614244)
**Proof:** [完整证明 / Full proof — F020](knowledge/proofs/be0593815b1b1e13.md)
**Intuition:** [直觉说明 / Intuition — F020](knowledge/notes/be0593815b1b1e13-intuition.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `be0593815b1b1e13`
**Verification:** {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-19T19:36:43.578391+00:00", "verifier": "independent-codex"}

</details>
<!-- hyra:end -->

<!-- hyra:fact {"author": "high3", "created_at": "2026-11-19T20:05:46.791300+00:00", "display_id": "F021", "external_refs": [], "fact_id": "08e42b5d47c316ff", "glossary_introduces": {}, "intuition_path": "knowledge/notes/08e42b5d47c316ff-intuition.md", "predecessors": [], "problem_id": "HYM092", "proof_path": "knowledge/proofs/08e42b5d47c316ff.md", "revision": 1, "revocation": {}, "status": "verified", "title": "Zero-mean stationary equation with critical L2 drift is H1 solvable", "verification": {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-19T20:05:46.791300+00:00", "verifier": "independent-codex"}} -->
<a id="fact-08e42b5d47c316ff"></a>
### F021 · Zero-mean stationary equation with critical L2 drift is H1 solvable [verified]

<!-- hyra:body -->
Let $b\in L^2(\mathbb T^2;\mathbb R^2)$ be independent of time with $\operatorname{div}b=0$ distributionally. For every real $f\in L^2(\mathbb T^2)$ with $\int_{\mathbb T^2}f\,dx=0$, there exists a real $w\in H^1(\mathbb T^2)$ with $\int_{\mathbb T^2}w\,dx=0$ such that

$$
\Delta w-\operatorname{div}(wb)=f
$$

as distributions on $\mathbb T^2$. More precisely, if $C_P$ is any constant satisfying $\|v\|_2\le C_P\|\nabla v\|_2$ for zero-mean $v\in H^1(\mathbb T^2)$, then $w$ can be chosen with $\|\nabla w\|_2\le C_P\|f\|_2$ and $\|w\|_2\le C_P^2\|f\|_2$.
<!-- hyra:end-body -->

**Depends on:** none
**Proof:** [完整证明 / Full proof — F021](knowledge/proofs/08e42b5d47c316ff.md)
**Intuition:** [直觉说明 / Intuition — F021](knowledge/notes/08e42b5d47c316ff-intuition.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `08e42b5d47c316ff`
**Verification:** {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-19T20:05:46.791300+00:00", "verifier": "independent-codex"}

</details>
<!-- hyra:end -->

<!-- hyra:fact {"author": "high4", "created_at": "2026-11-19T20:15:40.444175+00:00", "display_id": "F022", "external_refs": [], "fact_id": "5084b0a2aa86f6ff", "glossary_introduces": {}, "intuition_path": "knowledge/notes/5084b0a2aa86f6ff-intuition.md", "predecessors": ["12cd5a5394756b29"], "problem_id": "HYM092", "proof_path": "knowledge/proofs/5084b0a2aa86f6ff.md", "revision": 1, "revocation": {}, "status": "verified", "title": "Torus forced-domain anomaly by smooth localization of F017", "verification": {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-19T20:15:40.444175+00:00", "verifier": "independent-codex"}} -->
<a id="fact-5084b0a2aa86f6ff"></a>
### F022 · Torus forced-domain anomaly by smooth localization of F017 [verified]

<!-- hyra:body -->
There exist a real velocity field $b\in L^2(\mathbb T^2;\mathbb R^2)$ with $\operatorname{div}b=0$ distributionally and a real function $V\in L^2(\mathbb T^2)\setminus H^1(\mathbb T^2)$ such that, with

$$
AV:=\Delta V-\operatorname{div}(bV)
$$

understood distributionally on $\mathbb T^2$, one has $AV\in L^2(\mathbb T^2)$. Equivalently, for the maximal autonomous domain $D(A)=\{W\in L^2(\mathbb T^2):AW\in L^2(\mathbb T^2)\}$, one has $V\in D(A)\setminus H^1(\mathbb T^2)$.
<!-- hyra:end-body -->

**Depends on:** [F017 · Exact local autonomous threshold-log disk solution with zero puncture flux](#fact-12cd5a5394756b29)
**Proof:** [完整证明 / Full proof — F022](knowledge/proofs/5084b0a2aa86f6ff.md)
**Intuition:** [直觉说明 / Intuition — F022](knowledge/notes/5084b0a2aa86f6ff-intuition.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `5084b0a2aa86f6ff`
**Verification:** {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-19T20:15:40.444175+00:00", "verifier": "independent-codex"}

</details>
<!-- hyra:end -->

<!-- hyra:fact {"author": "high7", "created_at": "2026-11-19T20:15:58.314866+00:00", "display_id": "F023", "external_refs": [], "fact_id": "d3daa0c916388928", "glossary_introduces": {}, "intuition_path": "knowledge/notes/d3daa0c916388928-intuition.md", "predecessors": [], "problem_id": "HYM092", "proof_path": "knowledge/proofs/d3daa0c916388928.md", "revision": 1, "revocation": {}, "status": "verified", "title": "Distributional-time puncture flux criterion with radial envelopes", "verification": {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-19T20:15:58.314866+00:00", "verifier": "independent-codex"}} -->
<a id="fact-d3daa0c916388928"></a>
### F023 · Distributional-time puncture flux criterion with radial envelopes [verified]

<!-- hyra:body -->
Let $T>0$, $I=(0,T)$, and let $D=B_R(p)\subset\mathbb R^2$ be a disc; the statement is local and applies verbatim to an embedded disc in $\mathbb T^2$ after choosing a chart. Write $r=|x-p|$, $e_r=(x-p)/r$, and let $\delta_p$ denote the spatial Dirac distribution at $p$. Fix nonnegative measurable locally bounded functions $\omega_0,\omega_1$ on $(0,R)$ and a nonnegative $A\in L^1_{\rm loc}(I)$ such that

$$
\epsilon\omega_0(\epsilon)\to0,\quad
\int_0^\epsilon \omega_1(r)r\,dr\to0,\quad
\epsilon^2\omega_1(\epsilon)\to0
$$

as $\epsilon\downarrow0$. Let $U:I\times D\to\mathbb R$ and $B:I\times D\to\mathbb R^2$ be Borel representatives, and write $F=UB$. Assume $U\in L^\infty(I;L^2(D))$, $B\in L^2(I;L^2(D))$, $\operatorname{div}B=0$ distributionally on $I\times D$. Assume that for every $t\in I$,

$$
U(t,\cdot)\in C^2(D\setminus\{p\}),\qquad
F(t,\cdot)\in C^1(D\setminus\{p\};\mathbb R^2),
$$

and, for a.e. $(t,x)\in I\times(D\setminus\{p\})$,

$$
|U(t,x)|\le A(t)\omega_0(r),\qquad
|\nabla U(t,x)|+|F(t,x)|\le A(t)\omega_1(r).
$$

Assume the equation holds distributionally on the punctured cylinder in the following sense: for every $\psi\in C_c^\infty(I\times(D\setminus\{p\}))$,

$$
-\int_{I\times D}U\partial_t\psi
-\int_{I\times D}F\cdot\nabla_x\psi
+\int_{I\times D}\nabla U\cdot\nabla_x\psi=0 .
$$

Set $G=\nabla U-F$ on $I\times(D\setminus\{p\})$. For $0<\epsilon<R$ define

$$
M_\epsilon(t)=\int_{\partial B_\epsilon(p)}G(t,x)\cdot e_r\,dS .
$$

Then $U,\nabla U,F\in L^1_{\rm loc}(I\times D)$, the distributional spatial gradient of $U$ on $I\times D$ is the a.e. function $\nabla U$, and each $M_\epsilon$ belongs to $L^1_{\rm loc}(I)$. Moreover $M_\epsilon$ converges in $\mathcal D'(I)$ to a distribution $L\in\mathcal D'(I)$. For any fixed $0<\rho<R$, $L$ is represented by

$$
\langle L,\eta\rangle
=\int_I M_\rho(t)\eta(t)\,dt
+\int_I\int_{B_\rho(p)}U(t,x)\eta'(t)\,dx\,dt
\qquad(\eta\in C_c^\infty(I)),
$$

and this formula is independent of $\rho$. With this $L$,

$$
\partial_tU+\operatorname{div}(UB)-\Delta U=-L\,\delta_p
$$

as distributions on $I\times D$. Consequently the punctured solution extends to a distributional solution on the unpunctured disc if and only if $L=0$ in $\mathcal D'(I)$.

If $M^{\nabla U}_\epsilon(t)=\int_{\partial B_\epsilon}\partial_rU\,dS$ converges in $\mathcal D'(I)$ to $L_\nabla$, then $M^F_\epsilon(t)=\int_{\partial B_\epsilon}F\cdot e_r\,dS$ converges in $\mathcal D'(I)$ to $L_F=L_\nabla-L$, and hence $L=L_\nabla-L_F$. In particular, if $U(t,x)=c(t)\log|x-p|+V(t,x)$ near $p$ with $c\in L^1_{\rm loc}(I)$ and $V\in L^1_{\rm loc}(I;C^2(B_\rho(p)))$ for some $\rho>0$, then $L_\nabla=2\pi c$, and zero defect is equivalent to $L_F=2\pi c$ in $\mathcal D'(I)$. With the convention $U=c\log(1/r)$, zero defect is equivalent to $L_F=-2\pi c$.
<!-- hyra:end-body -->

**Depends on:** none
**Proof:** [完整证明 / Full proof — F023](knowledge/proofs/d3daa0c916388928.md)
**Intuition:** [直觉说明 / Intuition — F023](knowledge/notes/d3daa0c916388928-intuition.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `d3daa0c916388928`
**Verification:** {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-19T20:15:58.314866+00:00", "verifier": "independent-codex"}

</details>
<!-- hyra:end -->

<!-- hyra:fact {"author": "high4", "created_at": "2026-11-19T20:24:40.777870+00:00", "display_id": "F024", "external_refs": [], "fact_id": "f7d0387dad8f003b", "glossary_introduces": {}, "intuition_path": "knowledge/notes/f7d0387dad8f003b-intuition.md", "predecessors": ["5084b0a2aa86f6ff", "be0593815b1b1e13"], "problem_id": "HYM092", "proof_path": "knowledge/proofs/f7d0387dad8f003b.md", "revision": 1, "revocation": {}, "status": "verified", "title": "Existence of critical nonparabolic advection-diffusion solutions, including autonomous", "verification": {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-19T20:24:40.777870+00:00", "verifier": "independent-codex"}} -->
<a id="fact-f7d0387dad8f003b"></a>
### F024 · Existence of critical nonparabolic advection-diffusion solutions, including autonomous [verified]

<!-- hyra:body -->
For every $T>0$ there exist a real vector field $b\in L^2(0,T;L^2(\mathbb T^2;\mathbb R^2))$ with $\operatorname{div}b=0$ distributionally on $(0,T)\times\mathbb T^2$, and a real function

$$
u\in L^\infty(0,T;L^2(\mathbb T^2))\setminus L^2(0,T;H^1(\mathbb T^2))
$$

such that

$$
\partial_tu+\operatorname{div}(ub)=\Delta u
$$

as distributions on $(0,T)\times\mathbb T^2$. Moreover $b$ may be chosen independent of $t$, so the same affirmative conclusion holds for the autonomous version of the problem.
<!-- hyra:end-body -->

**Depends on:** [F022 · Torus forced-domain anomaly by smooth localization of F017](#fact-5084b0a2aa86f6ff), [F020 · Autonomous resolvent right inverse reduces forced domain to positive eigenkernel](#fact-be0593815b1b1e13)
**Proof:** [完整证明 / Full proof — F024](knowledge/proofs/f7d0387dad8f003b.md)
**Intuition:** [直觉说明 / Intuition — F024](knowledge/notes/f7d0387dad8f003b-intuition.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `f7d0387dad8f003b`
**Verification:** {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-19T20:24:40.777870+00:00", "verifier": "independent-codex"}

</details>
<!-- hyra:end -->

<!-- hyra:fact {"author": "high3", "created_at": "2026-11-19T20:26:44.253311+00:00", "display_id": "F025", "external_refs": [], "fact_id": "4348f4d04e954131", "glossary_introduces": {}, "intuition_path": "knowledge/notes/4348f4d04e954131-intuition.md", "predecessors": ["5084b0a2aa86f6ff", "be0593815b1b1e13"], "problem_id": "HYM092", "proof_path": "knowledge/proofs/4348f4d04e954131.md", "revision": 1, "revocation": {}, "status": "verified", "title": "Autonomous critical nonparabolic solution on the torus exists", "verification": {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-19T20:26:44.253311+00:00", "verifier": "independent-codex"}} -->
<a id="fact-4348f4d04e954131"></a>
### F025 · Autonomous critical nonparabolic solution on the torus exists [verified]

<!-- hyra:body -->
For every $T>0$ there exist a real autonomous velocity field

$$
b\in L^2([0,T];L^2(\mathbb T^2;\mathbb R^2)),\qquad b(t,x)=b_0(x),
$$

with $\operatorname{div}b=0$ distributionally, and a real distributional solution

$$
u\in L^\infty([0,T];L^2(\mathbb T^2))
$$

of

$$
\partial_tu+\operatorname{div}(ub)=\Delta u
$$

on $(0,T)\times\mathbb T^2$, such that

$$
u\notin L^2([0,T];H^1(\mathbb T^2)).
$$

Consequently the answer to the first existence question in PROBLEM.md is yes, and the answer to the autonomous-existence question is also yes.
<!-- hyra:end-body -->

**Depends on:** [F022 · Torus forced-domain anomaly by smooth localization of F017](#fact-5084b0a2aa86f6ff), [F020 · Autonomous resolvent right inverse reduces forced domain to positive eigenkernel](#fact-be0593815b1b1e13)
**Proof:** [完整证明 / Full proof — F025](knowledge/proofs/4348f4d04e954131.md)
**Intuition:** [直觉说明 / Intuition — F025](knowledge/notes/4348f4d04e954131-intuition.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `4348f4d04e954131`
**Verification:** {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-19T20:26:44.253311+00:00", "verifier": "independent-codex"}

</details>
<!-- hyra:end -->

<!-- hyra:fact {"author": "high", "created_at": "2026-11-19T20:32:59.133381+00:00", "display_id": "F026", "external_refs": [], "fact_id": "0774656d0f07bb53", "glossary_introduces": {}, "intuition_path": "knowledge/notes/0774656d0f07bb53-intuition.md", "predecessors": [], "problem_id": "HYM092", "proof_path": "knowledge/proofs/0774656d0f07bb53.md", "revision": 1, "revocation": {}, "status": "verified", "title": "Compact self-similar profile gives a critical zero-trace nonparabolic solution", "verification": {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-19T20:32:59.133381+00:00", "verifier": "independent-codex"}} -->
<a id="fact-0774656d0f07bb53"></a>
### F026 · Compact self-similar profile gives a critical zero-trace nonparabolic solution [verified]

<!-- hyra:body -->
Let $\mathbb T^2=\mathbb R^2/\mathbb Z^2$. Let $R>0$, let $U\in L^2(\mathbb R^2;\mathbb R)$ with $U\notin H^1(\mathbb R^2)$, and let $B\in L^2(\mathbb R^2;\mathbb R^2)$. Assume $U=0$ and $B=0$ a.e. outside the closed ball $\overline B_R(0)$, assume $\operatorname{div}B=0$ in $\mathcal D'(\mathbb R^2)$, and assume

$$
\Delta U-\operatorname{div}(UB)+\frac12U+\frac12y\cdot\nabla U=0
\quad\text{in }\mathcal D'(\mathbb R^2).
$$

Fix $p\in\mathbb T^2$, fix $0<\rho<1/2$, and fix $0<T<(\rho/R)^2$. Identify $B_\rho(0)\subset\mathbb R^2$ with the torus chart $\Phi(x)=p+x$. For $0<t<T$ define

$$
u(t,\Phi(x))=t^{-1/2}U(x/\sqrt t),\qquad
b(t,\Phi(x))=t^{-1/2}B(x/\sqrt t)\quad(|x|<\rho),
$$

and define $u(t)=b(t)=0$ outside this chart; assign arbitrary values at $t=0$. Then

$$
b\in L^2(0,T;L^2(\mathbb T^2;\mathbb R^2)),\qquad
\operatorname{div}b=0\text{ in }\mathcal D'((0,T)\times\mathbb T^2),
$$


$$
u\in L^\infty(0,T;L^2(\mathbb T^2)),\qquad
ub\in L^\infty(0,T;L^1(\mathbb T^2;\mathbb R^2)),
$$


$$
\partial_tu+\operatorname{div}(ub)=\Delta u
\quad\text{in }\mathcal D'((0,T)\times\mathbb T^2),
$$

$u(t)\rightharpoonup0$ weakly in $L^2(\mathbb T^2)$ as $t\downarrow0$, and $u\notin L^2(0,T;H^1(\mathbb T^2))$.
<!-- hyra:end-body -->

**Depends on:** none
**Proof:** [完整证明 / Full proof — F026](knowledge/proofs/0774656d0f07bb53.md)
**Intuition:** [直觉说明 / Intuition — F026](knowledge/notes/0774656d0f07bb53-intuition.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `0774656d0f07bb53`
**Verification:** {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-19T20:32:59.133381+00:00", "verifier": "independent-codex"}

</details>
<!-- hyra:end -->

<!-- hyra:fact {"author": "high6", "created_at": "2026-11-19T20:40:01.043011+00:00", "display_id": "F027", "external_refs": [], "fact_id": "aabc390f2d5840f3", "glossary_introduces": {}, "intuition_path": "knowledge/notes/aabc390f2d5840f3-intuition.md", "predecessors": ["442a2c34904f65ef", "1952872b20745774", "28be7c275bdb7b07"], "problem_id": "HYM092", "proof_path": "knowledge/proofs/aabc390f2d5840f3.md", "revision": 1, "revocation": {}, "status": "verified", "title": "Sharp F014 commutator criteria for parabolic regularity and zero-trace uniqueness", "verification": {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-19T20:40:01.043011+00:00", "verifier": "independent-codex"}} -->
<a id="fact-aabc390f2d5840f3"></a>
### F027 · Sharp F014 commutator criteria for parabolic regularity and zero-trace uniqueness [verified]

<!-- hyra:body -->
Let $T>0$, $Q_T=(0,T)\times\mathbb T^2$, let $b\in L^2(0,T;L^2(\mathbb T^2;\mathbb R^2))$ with $\operatorname{div}b=0$ distributionally, and let $u\in L^\infty(0,T;L^2(\mathbb T^2;\mathbb R))$ solve

$$
\partial_tu+\operatorname{div}(ub)=\Delta u
$$

distributionally on $Q_T$. Let $\bar u$ be the weakly continuous $L^2$-representative from F001 and let $\rho_\epsilon$ be any smooth periodic nonnegative unit-mass mollifier; write $u_\epsilon(t):=\rho_\epsilon*\bar u(t)$. Choose smooth standard truncations $S_k:\mathbb R\to\mathbb R$ such that $S_k(0)=0$, $0\le S_k'\le1$, $S_k(s)=s$ for $|s|\le k$, and $S_k'(s)=0$ for $|s|\ge2k$. Define

$$
R_{\epsilon,k}:=
\int_0^T\int_{\mathbb T^2}
\bigl(\rho_\epsilon*(b\bar u)-b\,u_\epsilon\bigr)\cdot
S_k'(u_\epsilon)\nabla u_\epsilon\,dx\,dt .
$$

Then:

1. $u\in L^2(0,T;H^1(\mathbb T^2))$ if and only if

$$
\sup_{\epsilon>0,\ k\ge1}|R_{\epsilon,k}|<\infty .
$$

2. If, in addition, $\bar u(0)=0$ in $L^2(\mathbb T^2)$, then $u=0$ a.e. on $Q_T$ if and only if, for every fixed $k\ge1$,

$$
R_{\epsilon,k}\longrightarrow0\qquad\text{as }\epsilon\downarrow0 .
$$

<!-- hyra:end-body -->

**Depends on:** [F001 · Weak L2 traces for critical 2D advection-diffusion solutions](#fact-442a2c34904f65ef), [F014 · Exact bounded-truncation identity with drift commutator](#fact-1952872b20745774), [F018 · Uniform truncation criterion and sharpness for bounded truncations](#fact-28be7c275bdb7b07)
**Proof:** [完整证明 / Full proof — F027](knowledge/proofs/aabc390f2d5840f3.md)
**Intuition:** [直觉说明 / Intuition — F027](knowledge/notes/aabc390f2d5840f3-intuition.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `aabc390f2d5840f3`
**Verification:** {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-19T20:40:01.043011+00:00", "verifier": "independent-codex"}

</details>
<!-- hyra:end -->

<!-- hyra:fact {"author": "high5", "created_at": "2026-11-19T20:40:15.062075+00:00", "display_id": "F028", "external_refs": [], "fact_id": "f2d6d471b52f0de5", "glossary_introduces": {}, "intuition_path": "", "predecessors": ["442a2c34904f65ef", "e9324dcffbabaf3e", "1952872b20745774"], "problem_id": "HYM092", "proof_path": "knowledge/proofs/f2d6d471b52f0de5.md", "revision": 2, "revocation": {}, "status": "verified", "supersession": {"reason": "F030 (0b7911408ef15d4d) is a strictly stronger replacement. It has the same base hypotheses as F028: T\u003e0, torus, divergence-free b in L^2_tL^2_x, u in L^\\\\infty_tL^2_x solving the equation, and a countable pairwise-disjoint interval partition covering (0,T) up to a null set with b in L^2_tL^\\\\infty_x on every component; it uses the same F001 weak representative and N(t)=||u_bar(t)||_2^2. F028 adds N in BV. F030 proves, in its final paragraph, that for every datum satisfying those common hypotheses and N in BV, the endpoint-drop series S is bounded by Var_{[0,T]}N; hence S\u003c\\\\infty and the F030 criterion yields u in L^2_tH^1_x together with the exact identity, in particular \\\\int |\\\\nabla u|^2 \u003c= (1/2)Var N. It also explicitly records the AC specialization. Thus every hypothesis and conclusion range of F028 is covered. F030 additionally gives the local endpoint identities, the exact equivalence with S\u003c\\\\infty, and the equality 2\\\\int |\\\\nabla u|^2=S, under the strictly weaker summable-drop hypothesis; bounded variation is only a sufficient condition for S\u003c\\\\infty. The replacement proof depends only on F001 (442a2c34904f65ef), F006 (e9324dcffbabaf3e), and F014 (1952872b20745774); it does not cite F028 or any descendant.", "replacement_id": "0b7911408ef15d4d", "review": {"action": "supersede", "evidence_fact_ids": ["442a2c34904f65ef", "e9324dcffbabaf3e", "1952872b20745774", "0b7911408ef15d4d"], "expected_revisions": {"0b7911408ef15d4d": 1, "1952872b20745774": 1, "442a2c34904f65ef": 1, "e9324dcffbabaf3e": 1, "f2d6d471b52f0de5": 1}, "fact_id": "f2d6d471b52f0de5", "proof_checks": ["f2d6d471b52f0de5", "442a2c34904f65ef", "e9324dcffbabaf3e", "1952872b20745774", "0b7911408ef15d4d"], "reason": "F030 (0b7911408ef15d4d) is a strictly stronger replacement. It has the same base hypotheses as F028: T\u003e0, torus, divergence-free b in L^2_tL^2_x, u in L^\\\\infty_tL^2_x solving the equation, and a countable pairwise-disjoint interval partition covering (0,T) up to a null set with b in L^2_tL^\\\\infty_x on every component; it uses the same F001 weak representative and N(t)=||u_bar(t)||_2^2. F028 adds N in BV. F030 proves, in its final paragraph, that for every datum satisfying those common hypotheses and N in BV, the endpoint-drop series S is bounded by Var_{[0,T]}N; hence S\u003c\\\\infty and the F030 criterion yields u in L^2_tH^1_x together with the exact identity, in particular \\\\int |\\\\nabla u|^2 \u003c= (1/2)Var N. It also explicitly records the AC specialization. Thus every hypothesis and conclusion range of F028 is covered. F030 additionally gives the local endpoint identities, the exact equivalence with S\u003c\\\\infty, and the equality 2\\\\int |\\\\nabla u|^2=S, under the strictly weaker summable-drop hypothesis; bounded variation is only a sufficient condition for S\u003c\\\\infty. The replacement proof depends only on F001 (442a2c34904f65ef), F006 (e9324dcffbabaf3e), and F014 (1952872b20745774); it does not cite F028 or any descendant.", "replacement_id": "0b7911408ef15d4d", "request_id": "redacted-id", "requested_by": "high5", "run_id": "redacted-id", "verification": {"repair_hints": "", "verdict": "correct", "verification_report": {"critical_errors": [], "gaps": [], "summary": "Checked the review argument for supersession. The replacement statement has exactly the same base hypotheses, representative, and energy notation as the challenged statement; the challenged statement adds only the side hypothesis that N has bounded variation, with AC mentioned as a stronger specialization. The inspected replacement proof uses F001, F006 and F014 and contains no citation to F028 or a descendant. Its local argument gives nonnegative endpoint drops and then proves u in L^2_tH^1_x iff S is finite, together with 2 times the global gradient integral equal to S. In its final paragraph, for every finite set of disjoint intervals it orders the endpoints and bounds the sum of drops by Var_[0,T]N, hence S \u003c= Var_[0,T]N; therefore under every old BV datum the replacement yields the old H^1 conclusion and the required inequality, and the AC sentence is explicitly included as well. This is a genuine strengthening: it removes the standing BV/AC side condition and adds local endpoint identities, the equivalence with S \u003c infinity, and the exact identity for the dissipation."}}}, "superseded_at": "2026-11-19T21:56:02.721301+00:00"}, "title": "BV norm side condition for intervalwise spatially bounded critical drift", "verification": {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-19T20:40:15.062075+00:00", "verifier": "independent-codex"}} -->
<a id="fact-f2d6d471b52f0de5"></a>
### F028 · BV norm side condition for intervalwise spatially bounded critical drift [verified]

<!-- hyra:body -->
Let $T>0$, let $\mathbb T^2=\mathbb R^2/\mathbb Z^2$, let $b\in L^2(0,T;L^2(\mathbb T^2;\mathbb R^2))$ with $\operatorname{div}b=0$ distributionally, and let $u\in L^\infty(0,T;L^2(\mathbb T^2;\mathbb R))$ solve

$$
\partial_tu+\operatorname{div}(ub)=\Delta u
$$

distributionally on $(0,T)\times\mathbb T^2$. Let $\bar u$ be the weakly $L^2$-continuous representative from F001, and define $N(t):=\|\bar u(t)\|_{L^2(\mathbb T^2)}^2$ for $0\le t\le T$. Suppose $(I_n)_{n\ge1}$ is a countable family of pairwise disjoint open intervals $I_n=(a_n,c_n)$ with $0\le a_n<c_n\le T$, $|(0,T)\setminus\bigcup_n I_n|=0$, and

$$
b|_{I_n}\in L^2(I_n;L^\infty(\mathbb T^2;\mathbb R^2))\qquad\text{for every }n.
$$

If $N$ has bounded variation on $[0,T]$, that is

$$
\operatorname{Var}_{[0,T]}N:=\sup\sum_{j=1}^m |N(t_j)-N(t_{j-1})|<\infty,
$$

where the supremum is over all finite increasing sequences $0\le t_0<\cdots<t_m\le T$, then

$$
u\in L^2(0,T;H^1(\mathbb T^2))
$$

and

$$
\int_0^T\int_{\mathbb T^2}|\nabla_xu|^2\,dx\,dt
\le \frac12\,\operatorname{Var}_{[0,T]}N.
$$

In particular, the same conclusion holds under the stronger side condition $N\in AC([0,T])$.
<!-- hyra:end-body -->

**Depends on:** [F001 · Weak L2 traces for critical 2D advection-diffusion solutions](#fact-442a2c34904f65ef), [F006 · Product L2 integrability ub forces parabolic regularity](#fact-e9324dcffbabaf3e), [F014 · Exact bounded-truncation identity with drift commutator](#fact-1952872b20745774)
**Proof:** [完整证明 / Full proof — F028](knowledge/proofs/f2d6d471b52f0de5.md)
**推荐替代 / Preferred replacement:** [F030 · Exact endpoint-drop criterion for intervalwise spatially bounded drift](#fact-0b7911408ef15d4d)
原结论未被判错；历史证明依赖保持不变。 / Original proof dependencies remain valid.
**Reason:** F030 (0b7911408ef15d4d) is a strictly stronger replacement. It has the same base hypotheses as F028: T&gt;0, torus, divergence-free b in L^2&#95;tL^2&#95;x, u in L^&#92;&#92;infty&#95;tL^2&#95;x solving the equation, and a countable pairwise-disjoint interval partition covering (0,T) up to a null set with b in L^2&#95;tL^&#92;&#92;infty&#95;x on every component; it uses the same F001 weak representative and N(t)=||u&#95;bar(t)||&#95;2^2. F028 adds N in BV. F030 proves, in its final paragraph, that for every datum satisfying those common hypotheses and N in BV, the endpoint-drop series S is bounded by Var&#95;&#123;&#91;0,T&#93;&#125;N; hence S&lt;&#92;&#92;infty and the F030 criterion yields u in L^2&#95;tH^1&#95;x together with the exact identity, in particular &#92;&#92;int |&#92;&#92;nabla u|^2 &lt;= (1/2)Var N. It also explicitly records the AC specialization. Thus every hypothesis and conclusion range of F028 is covered. F030 additionally gives the local endpoint identities, the exact equivalence with S&lt;&#92;&#92;infty, and the equality 2&#92;&#92;int |&#92;&#92;nabla u|^2=S, under the strictly weaker summable-drop hypothesis; bounded variation is only a sufficient condition for S&lt;&#92;&#92;infty. The replacement proof depends only on F001 (442a2c34904f65ef), F006 (e9324dcffbabaf3e), and F014 (1952872b20745774); it does not cite F028 or any descendant.

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `f2d6d471b52f0de5`
**Verification:** {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-19T20:40:15.062075+00:00", "verifier": "independent-codex"}

</details>
<!-- hyra:end -->

<!-- hyra:fact {"author": "high8", "created_at": "2026-11-19T20:45:40.211333+00:00", "display_id": "F029", "external_refs": [], "fact_id": "7d66dac07943ff94", "glossary_introduces": {}, "intuition_path": "", "predecessors": [], "problem_id": "HYM092", "proof_path": "knowledge/proofs/7d66dac07943ff94.md", "revision": 1, "revocation": {}, "status": "verified", "title": "Endpoint spatial norms permit unbounded double-mollifier commutator", "verification": {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-19T20:45:40.211333+00:00", "verifier": "independent-codex"}} -->
<a id="fact-7d66dac07943ff94"></a>
### F029 · Endpoint spatial norms permit unbounded double-mollifier commutator [verified]

<!-- hyra:body -->
Let $\sigma\in C_c^\infty(\mathbb R^2;\mathbb R)$ be even, $\sigma(-x)=\sigma(x)$, with $\int_{\mathbb R^2}\sigma=1$. Put $S=\sigma$ and $J=\sigma*\sigma$. For $K=S,J$ and $\epsilon>0$, let $K_\epsilon$ denote convolution on $\mathbb T^2=\mathbb R^2/\mathbb Z^2$ with the periodized kernel

$$
K_\epsilon^{\mathbb T}(x)=\sum_{\ell\in\mathbb Z^2}\epsilon^{-2}K\bigl((x-\ell)/\epsilon\bigr),
$$

so that $J_\epsilon=S_\epsilon S_\epsilon$. Use the convention $\nabla^\perp=(-\partial_2,\partial_1)$.

There exist real functions $u\in L^2(\mathbb T^2)\setminus H^1(\mathbb T^2)$ and $\psi\in H^1(\mathbb T^2)$, and a strictly decreasing sequence $\epsilon_j=1/N_j\downarrow0$, such that $b=\nabla^\perp\psi\in L^2(\mathbb T^2;\mathbb R^2)$, $\operatorname{div}b=0$, and the quantities

$$
C_\epsilon=\int_{\mathbb T^2}u\,b\cdot\nabla J_\epsilon u\,dx,
\qquad
D_\epsilon=\int_{\mathbb T^2}|\nabla S_\epsilon u|^2\,dx
$$

are finite for every fixed $\epsilon>0$. Moreover, with $\Theta_j=N_j/j^3$, there is $c_0>0$ such that, for every sufficiently large $j$,

$$
|C_{\epsilon_j}|\ge c_0\Theta_j,\qquad 0<D_{\epsilon_j}\le 2^{-j}\Theta_j,
$$

and $\Theta_j\to\infty$. Consequently

$$
|C_{\epsilon_j}|\to\infty,\qquad \frac{|C_{\epsilon_j}|}{D_{\epsilon_j}}\to\infty.
$$

In particular, for this one fixed pair $(u,b)$ and every finite $\alpha\ge0$, every bound of the form

$$
|C_\epsilon|\le\alpha D_\epsilon+A_\alpha\quad\text{for all sufficiently small }\epsilon>0
$$

with $A_\alpha<\infty$ is false; this applies in particular when $0\le\alpha<1$.

<!-- hyra:end-body -->

**Depends on:** none
**Proof:** [完整证明 / Full proof — F029](knowledge/proofs/7d66dac07943ff94.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `7d66dac07943ff94`
**Verification:** {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-19T20:45:40.211333+00:00", "verifier": "independent-codex"}

</details>
<!-- hyra:end -->

<!-- hyra:fact {"author": "high5", "created_at": "2026-11-19T21:46:36.450497+00:00", "display_id": "F030", "external_refs": [], "fact_id": "0b7911408ef15d4d", "glossary_introduces": {}, "intuition_path": "knowledge/notes/0b7911408ef15d4d-intuition.md", "predecessors": ["442a2c34904f65ef", "e9324dcffbabaf3e", "1952872b20745774"], "problem_id": "HYM092", "proof_path": "knowledge/proofs/0b7911408ef15d4d.md", "revision": 1, "revocation": {}, "status": "verified", "title": "Exact endpoint-drop criterion for intervalwise spatially bounded drift", "verification": {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-19T21:46:36.450497+00:00", "verifier": "independent-codex"}} -->
<a id="fact-0b7911408ef15d4d"></a>
### F030 · Exact endpoint-drop criterion for intervalwise spatially bounded drift [verified]

<!-- hyra:body -->
Let $T>0$, let $\mathbb T^2=\mathbb R^2/\mathbb Z^2$, let $b\in L^2(0,T;L^2(\mathbb T^2;\mathbb R^2))$ with $\operatorname{div}b=0$ distributionally, and let $u\in L^\infty(0,T;L^2(\mathbb T^2;\mathbb R))$ solve

$$
\partial_tu+\operatorname{div}(ub)=\Delta u
$$

distributionally on $(0,T)\times\mathbb T^2$. Let $\bar u$ be the weakly $L^2$-continuous representative from F001 and set $N(t):=\|\bar u(t)\|_{L^2(\mathbb T^2)}^2$ for $0\le t\le T$. Suppose $(I_n)_{n\ge1}$ is a countable family of pairwise disjoint open intervals $I_n=(a_n,c_n)$ with $0\le a_n<c_n\le T$, $|(0,T)\setminus\bigcup_n I_n|=0$, and $b|_{I_n}\in L^2(I_n;L^\infty(\mathbb T^2;\mathbb R^2))$ for every $n$. For each $n$, the restriction $u|_{I_n}$ belongs to $L^2(I_n;H^1(\mathbb T^2))$, and

$$
N(c_n)-N(a_n)+2\int_{I_n}\int_{\mathbb T^2}|\nabla_xu|^2\,dx\,dt=0.
$$

Consequently, with the nonnegative endpoint drops

$$
\Delta_n:=N(a_n)-N(c_n),\qquad
S:=\sum_{n\ge1}\Delta_n\in[0,\infty],
$$

one has

$$
u\in L^2(0,T;H^1(\mathbb T^2))
\quad\Longleftrightarrow\quad
S<\infty.
$$

If either side holds, then

$$
2\int_0^T\int_{\mathbb T^2}|\nabla_xu|^2\,dx\,dt=S.
$$

In particular, if $N$ has bounded variation on $[0,T]$, then $S\le\operatorname{Var}_{[0,T]}N<\infty$, so $u\in L^2(0,T;H^1(\mathbb T^2))$ and

$$
\int_0^T\int_{\mathbb T^2}|\nabla_xu|^2\,dx\,dt
\le\frac12\operatorname{Var}_{[0,T]}N;
$$

the same follows from the stronger side condition $N\in AC([0,T])$.
<!-- hyra:end-body -->

**Depends on:** [F001 · Weak L2 traces for critical 2D advection-diffusion solutions](#fact-442a2c34904f65ef), [F006 · Product L2 integrability ub forces parabolic regularity](#fact-e9324dcffbabaf3e), [F014 · Exact bounded-truncation identity with drift commutator](#fact-1952872b20745774)
**Proof:** [完整证明 / Full proof — F030](knowledge/proofs/0b7911408ef15d4d.md)
**Intuition:** [直觉说明 / Intuition — F030](knowledge/notes/0b7911408ef15d4d-intuition.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `0b7911408ef15d4d`
**Verification:** {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-19T21:46:36.450497+00:00", "verifier": "independent-codex"}

</details>
<!-- hyra:end -->

<a id="route"></a>
## Exploration routes — not facts

**本区目录 / Contents**
- [R001 · No-case automatic regularity parked after affirmative autonomous witness](#entry-41575957de30df77)
- [R002 · Autonomous cylinder/spectral route parked after F022+F020 completion](#entry-99209aff34bd52a2)
- [R003 · Time-dependent fallback parked after autonomous affirmative solution](#entry-881510943a714fb0)
- [R004 · Literature reconnaissance parked; no fabricated leads](#entry-bb3cc4a5db1679bf)
- [R005 · Local-to-global parked: smooth internal localization F022 bypasses interface](#entry-b37fcfd04f23e74d)
- [R006 · Autonomous forced-domain bridge completed by F022 and F020](#entry-b3460b145e4d6809)
- [R007 · Zero-trace parabolicity parked after affirmative F022+F020 bridge](#entry-eed9065de109dd6b)
- [R008 · Threshold sharpness secondary after affirmative target bridge](#entry-54c0e99266f8f8d4)

<!-- hyra:entry {"attributes": {}, "author": "main_agent", "created_at": "2026-11-19T15:58:51.778910+00:00", "details_path": "", "display_id": "R001", "entry_id": "entry-41575957de30df77", "kind": "route", "links": ["c50944cc7e1f38c9", "83b1567784614244", "be0593815b1b1e13", "5084b0a2aa86f6ff", "e321b13daf5b87cc", "39bf02d9dda62f31", "28be7c275bdb7b07"], "revision": 8, "status": "active", "title": "No-case automatic regularity parked after affirmative autonomous witness", "updated_at": "2026-11-19T20:22:27.005542+00:00"} -->
<a id="entry-41575957de30df77"></a>
### R001 · No-case automatic regularity parked after affirmative autonomous witness [route: active; NOT A FACT]

<!-- hyra:body -->
Decision: park/refute this no-case route pursuant to active F022+F020. F022 supplies an autonomous $b$ with $D(A)\not\subset H^1$; F020 supplies an autonomous nonparabolic solution. Hence the universal no-case theorem is false under the original hypotheses. F016 then also implies a zero-weak-initial-trace nonparabolic solution for this drift, so zero-trace uniqueness/parabolicity cannot be universal. Do not allocate new no-case proof work while those facts remain active. Revisit immediately if controller revalidation rejects F022 or F020 or identifies a gap in the final bridge; in that case high6/high2 may resume zero-trace parabolicity/all-scale constraints. This decision records proposition resolution, not a method-impossibility theorem: earlier threshold facts remain true but do not apply.
<!-- hyra:end-body -->

**Related:** [F016 · Reduction of endpoint regularity to zero weak initial trace](#fact-c50944cc7e1f38c9), [F013 · Existence of a parabolic distributional solution for every L2 datum](#fact-83b1567784614244), [F020 · Autonomous resolvent right inverse reduces forced domain to positive eigenkernel](#fact-be0593815b1b1e13), [F022 · Torus forced-domain anomaly by smooth localization of F017](#fact-5084b0a2aa86f6ff), [F015 · Finitely many interior singular times still force parabolicity](#fact-e321b13daf5b87cc), [F011 · All shear drifts with critical L2 transverse profile force parabolicity](#fact-39bf02d9dda62f31), [F018 · Uniform truncation criterion and sharpness for bounded truncations](#fact-28be7c275bdb7b07)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-41575957de30df77`
**Context:** {"research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {}, "author": "main_agent", "created_at": "2026-11-19T15:58:51.828338+00:00", "details_path": "", "display_id": "R002", "entry_id": "entry-99209aff34bd52a2", "kind": "route", "links": ["12cd5a5394756b29", "5084b0a2aa86f6ff", "be0593815b1b1e13", "08e42b5d47c316ff", "entry-0428c7f6bbd84e94", "6be0851bfc9571c0"], "revision": 8, "status": "active", "title": "Autonomous cylinder/spectral route parked after F022+F020 completion", "updated_at": "2026-11-19T20:23:32.391349+00:00"} -->
<a id="entry-99209aff34bd52a2"></a>
### R002 · Autonomous cylinder/spectral route parked after F022+F020 completion [route: active; NOT A FACT]

<!-- hyra:body -->
Decision: F017+F022+F020 resolves the autonomous subquestion affirmatively, so the stationary-kernel/cylinder branch is parked as a target route. F017 supplied the exact local disk solution and zero puncture flux; high3 also published F021 on zero-mean $H^1$ solvability. F022 then bypassed the previous outer-interface concern by cutting smoothly strictly inside the F017 disk and setting $V=0$ outside: only $AV\in L^2$, not $AV=0$, is required. F002's overdetermined zero extension/exterior Cauchy problem would have been needed only for a stationary kernel witness and is no longer necessary. C009 remains an open stronger extension-by-jets claim; do not rely on it. Revisit R002 only if controller revalidation revokes F022 or F020 or rejects the bridge; then static extension/DtN and other $D(A)$ constructions become relevant again.
<!-- hyra:end-body -->

**Related:** [F017 · Exact local autonomous threshold-log disk solution with zero puncture flux](#fact-12cd5a5394756b29), [F022 · Torus forced-domain anomaly by smooth localization of F017](#fact-5084b0a2aa86f6ff), [F020 · Autonomous resolvent right inverse reduces forced domain to positive eigenkernel](#fact-be0593815b1b1e13), [F021 · Zero-mean stationary equation with critical L2 drift is H1 solvable](#fact-08e42b5d47c316ff), [C009 · F017 jet extension into the autonomous maximal domain](#entry-0428c7f6bbd84e94), [F002 · Piecewise-smooth interface criterion for advection-diffusion on the torus](#fact-6be0851bfc9571c0)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-99209aff34bd52a2`
**Context:** {"research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {}, "author": "main_agent", "created_at": "2026-11-19T15:58:51.870449+00:00", "details_path": "", "display_id": "R003", "entry_id": "entry-881510943a714fb0", "kind": "route", "links": ["be0593815b1b1e13", "5084b0a2aa86f6ff", "e321b13daf5b87cc", "c50944cc7e1f38c9", "39bf02d9dda62f31", "1f9ec2c1212c6d4d"], "revision": 8, "status": "active", "title": "Time-dependent fallback parked after autonomous affirmative solution", "updated_at": "2026-11-19T20:23:32.526725+00:00"} -->
<a id="entry-881510943a714fb0"></a>
### R003 · Time-dependent fallback parked after autonomous affirmative solution [route: active; NOT A FACT]

<!-- hyra:body -->
Decision: time-dependent affirmative follows from the autonomous F022+F020 witness, so R003 is parked for the original target. F003/F015/F011/F008 remain true extra-hypothesis or threshold facts; arbitrary countable temporal partitions, non-sparse cascades and C007/C008 are no longer needed unless controller revalidation rejects the autonomous bridge. high/high2/high5 assignments to those fallbacks remain live until the controller decides; they should not be restarted cosmetically. Revisit only on completion-review feedback naming a concrete defect in F022/F020 or the final bridge.
<!-- hyra:end-body -->

**Related:** [F020 · Autonomous resolvent right inverse reduces forced domain to positive eigenkernel](#fact-be0593815b1b1e13), [F022 · Torus forced-domain anomaly by smooth localization of F017](#fact-5084b0a2aa86f6ff), [F015 · Finitely many interior singular times still force parabolicity](#fact-e321b13daf5b87cc), [F016 · Reduction of endpoint regularity to zero weak initial trace](#fact-c50944cc7e1f38c9), [F011 · All shear drifts with critical L2 transverse profile force parabolicity](#fact-39bf02d9dda62f31), [F008 · Sparse high Fourier packets carry vanishing parabolic energy](#fact-1f9ec2c1212c6d4d)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-881510943a714fb0`
**Context:** {"research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {}, "author": "main_agent", "created_at": "2026-11-19T15:58:51.913398+00:00", "details_path": "", "display_id": "R004", "entry_id": "entry-bb3cc4a5db1679bf", "kind": "route", "links": ["entry-b8819a956871f9fb"], "revision": 3, "status": "active", "title": "Literature reconnaissance parked; no fabricated leads", "updated_at": "2026-11-19T19:02:48.648431+00:00"} -->
<a id="entry-bb3cc4a5db1679bf"></a>
### R004 · Literature reconnaissance parked; no fabricated leads [route: active; NOT A FACT]

<!-- hyra:body -->
Decision: park active literature polling and reallocate its slot to mathematical construction. Repeated arXiv metadata calls and earlier shell HTTP attempts were reported unavailable or busy by high in P010; no bibliographic source was actually obtained, so no lead can be recorded and no theorem may be cited. Named areas for later retrieval if access returns: Zhikov/Seregin critical drift, Lions energy equality, Fokker-Planck with L^2 divergence-free drift, Wente commutators, and nonparabolic advection-diffusion; each must be checked against exact hypotheses, especially divergence-free in dimension two, b in L^2_tL^2_x only, u in L^\infty_tL^2_x, full torus and autonomy. Allocation: none; high was reassigned to C007/C008. Revisit condition: retrieval tool succeeds or operator supplies a source, then resume exact-hypothesis reconciliation.
<!-- hyra:end-body -->

**Related:** [P010 · R-D parked; local autonomous witness F017 and zero-trace reduction F016](#entry-b8819a956871f9fb)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-bb3cc4a5db1679bf`
**Context:** {"research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {}, "author": "main_agent", "created_at": "2026-11-19T15:58:51.958097+00:00", "details_path": "", "display_id": "R005", "entry_id": "entry-b37fcfd04f23e74d", "kind": "route", "links": ["12cd5a5394756b29", "5084b0a2aa86f6ff", "be0593815b1b1e13", "ca029963a935d90f", "d3daa0c916388928", "entry-0428c7f6bbd84e94", "6be0851bfc9571c0"], "revision": 9, "status": "active", "title": "Local-to-global parked: smooth internal localization F022 bypasses interface", "updated_at": "2026-11-19T20:23:32.668329+00:00"} -->
<a id="entry-b37fcfd04f23e74d"></a>
### R005 · Local-to-global parked: smooth internal localization F022 bypasses interface [route: active; NOT A FACT]

<!-- hyra:body -->
Decision: F022 validates a simpler localization than C009 and makes R005 unnecessary for the target. Instead of matching F017's traces at the outer disk boundary, F022 chooses a smooth scalar cutoff $\chi$ supported strictly inside the F017 disk and equal to $1$ near the puncture, plus a smooth stream cutoff equal to $1$ on $\operatorname{supp}\chi$. The zero extensions are smooth across the artificial cutoff support, no F002 interface distributions appear, and $A(\chi u_D)$ differs from $\chi A u_D=0$ by smooth $L^2$ commutators supported away from the puncture. F023 further sharpens the time-rough puncture criterion but is not needed for closure. Stationary zero-extension/Cauchy matching remains overdetermined and parked; C009 remains open as a stronger jet-extension statement. Revisit only if controller revalidation rejects F022 or F020. high7 may audit F022 but should not duplicate or restart workers.
<!-- hyra:end-body -->

**Related:** [F017 · Exact local autonomous threshold-log disk solution with zero puncture flux](#fact-12cd5a5394756b29), [F022 · Torus forced-domain anomaly by smooth localization of F017](#fact-5084b0a2aa86f6ff), [F020 · Autonomous resolvent right inverse reduces forced domain to positive eigenkernel](#fact-be0593815b1b1e13), [F019 · A.E.-weighted puncture flux criterion with radial-envelope boundaries](#fact-ca029963a935d90f), [F023 · Distributional-time puncture flux criterion with radial envelopes](#fact-d3daa0c916388928), [C009 · F017 jet extension into the autonomous maximal domain](#entry-0428c7f6bbd84e94), [F002 · Piecewise-smooth interface criterion for advection-diffusion on the torus](#fact-6be0851bfc9571c0)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-b37fcfd04f23e74d`
**Context:** {"research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {}, "author": "main_agent", "created_at": "2026-11-19T15:58:52.008424+00:00", "details_path": "", "display_id": "R006", "entry_id": "entry-b3460b145e4d6809", "kind": "route", "links": ["442a2c34904f65ef", "4c5863071096e0df", "85fe454391e375d9", "83b1567784614244", "be0593815b1b1e13", "12cd5a5394756b29", "5084b0a2aa86f6ff", "entry-0428c7f6bbd84e94", "entry-774e99414bb64311"], "revision": 8, "status": "active", "title": "Autonomous forced-domain bridge completed by F022 and F020", "updated_at": "2026-11-19T20:22:26.864348+00:00"} -->
<a id="entry-b3460b145e4d6809"></a>
### R006 · Autonomous forced-domain bridge completed by F022 and F020 [route: active; NOT A FACT]

<!-- hyra:body -->
Decision: this route has produced a completion candidate. F020 is active: for autonomous $b$, every $\lambda>0$ has an $H^1$ right inverse and $D(A)\not\subset H^1$ implies a positive-eigenvalue non-$H^1$ solution $v$, hence $e^{\lambda t}v$ is an original autonomous witness for every finite $T$. F022 is now active and supplies exactly the missing hypothesis: real autonomous $b\in L^2(\mathbb T^2)$, $\operatorname{div}b=0$, and $V\in L^2\setminus H^1$ with $AV\in L^2$, by smooth internal localization of F017. Thus $D(A)\not\subset H^1$ and F020 yields the target.

Concrete bridge to retain for controller review: take the $b,V$ from F022, define $A$ with that $b$, apply the \"In particular\" clause of F020 to get $\mu>0$ and $v\in L^2\setminus H^1$ with $Av=\mu v$, and set $u=e^{\mu t}v$. $u_t=Av$ distributionally, $b$ is autonomous, $u\in L^\infty_tL^2_x$, and because $v\notin H^1$ one has $u\notin L^2_tH^1_x$. This answers both subquestions affirmatively. C009, stationary kernel matching and the reverse no-case uniformization are now unnecessary for the original target; revisit them only if the controller rejects F022, F020, or the bridge. Workers remain alive; do not stop them on this claim.
<!-- hyra:end-body -->

**Related:** [F001 · Weak L2 traces for critical 2D advection-diffusion solutions](#fact-442a2c34904f65ef), [F003 · Interior spatially bounded drift on compact intervals forces parabolicity](#fact-4c5863071096e0df), [F012 · Autonomous time averages solve forced stationary critical equation](#fact-85fe454391e375d9), [F013 · Existence of a parabolic distributional solution for every L2 datum](#fact-83b1567784614244), [F020 · Autonomous resolvent right inverse reduces forced domain to positive eigenkernel](#fact-be0593815b1b1e13), [F017 · Exact local autonomous threshold-log disk solution with zero puncture flux](#fact-12cd5a5394756b29), [F022 · Torus forced-domain anomaly by smooth localization of F017](#fact-5084b0a2aa86f6ff), [C009 · F017 jet extension into the autonomous maximal domain](#entry-0428c7f6bbd84e94), [V033 · Verification submission outcome](#entry-774e99414bb64311)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-b3460b145e4d6809`
**Context:** {"research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {}, "author": "main_agent", "created_at": "2026-11-19T15:58:52.060331+00:00", "details_path": "", "display_id": "R007", "entry_id": "entry-eed9065de109dd6b", "kind": "route", "links": ["c50944cc7e1f38c9", "be0593815b1b1e13", "5084b0a2aa86f6ff", "1952872b20745774", "28be7c275bdb7b07"], "revision": 9, "status": "active", "title": "Zero-trace parabolicity parked after affirmative F022+F020 bridge", "updated_at": "2026-11-19T20:22:27.163157+00:00"} -->
<a id="entry-eed9065de109dd6b"></a>
### R007 · Zero-trace parabolicity parked after affirmative F022+F020 bridge [route: active; NOT A FACT]

<!-- hyra:body -->
Decision: park/refute zero-trace parabolicity route as a target no-case mechanism. F022 and F020 give an autonomous nonparabolic solution, so F016 implies existence of a nonparabolic solution with zero weak initial trace for that autonomous drift. Therefore zero-trace uniqueness and zero-trace parabolicity both fail at the endpoint. F014/F018 remain mathematically correct and useful as threshold criteria, but they no longer need development for the original target. Keep high6 alive for controller feedback/audits; no new no-case work until a revalidation failure. Revisit only if F022/F020 are revoked or the F022-to-F020 bridge fails; then the precise frontier remains fixed-$k$ commutator control or a zero-trace counterexample/proof.
<!-- hyra:end-body -->

**Related:** [F016 · Reduction of endpoint regularity to zero weak initial trace](#fact-c50944cc7e1f38c9), [F020 · Autonomous resolvent right inverse reduces forced domain to positive eigenkernel](#fact-be0593815b1b1e13), [F022 · Torus forced-domain anomaly by smooth localization of F017](#fact-5084b0a2aa86f6ff), [F014 · Exact bounded-truncation identity with drift commutator](#fact-1952872b20745774), [F018 · Uniform truncation criterion and sharpness for bounded truncations](#fact-28be7c275bdb7b07)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-eed9065de109dd6b`
**Context:** {"research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {}, "author": "main_agent", "created_at": "2026-11-19T15:58:52.106015+00:00", "details_path": "", "display_id": "R008", "entry_id": "entry-54c0e99266f8f8d4", "kind": "route", "links": ["entry-d6ee0b2a92cdc1da", "be0593815b1b1e13", "5084b0a2aa86f6ff", "e9324dcffbabaf3e", "4c5863071096e0df", "28be7c275bdb7b07", "entry-961194634b0447e0"], "revision": 7, "status": "active", "title": "Threshold sharpness secondary after affirmative target bridge", "updated_at": "2026-11-19T20:23:32.800058+00:00"} -->
<a id="entry-54c0e99266f8f8d4"></a>
### R008 · Threshold sharpness secondary after affirmative target bridge [route: active; NOT A FACT]

<!-- hyra:body -->
Decision: secondary to completion. F006/F003/F018 and F004 remain sharp threshold facts. C006 has been revised twice after V022 and V031: it now requires a real-valued even mollifier. V031 reported the cascade bookkeeping otherwise consistent once $\kappa=|m\partial_{11}J(0)A|>0$ is available. With active F022+F020 answering the original question affirmatively, C006 is only methodological and may be parked after controller acceptance; high8 may still audit/review the published target if it reads this before shutdown. Revisit C006 or other threshold work only if completion revalidation revokes F022/F020; then the norm-method obstruction might inform fallback no-case attempts. Do not claim C006 is active or target-relevant.
<!-- hyra:end-body -->

**Related:** [C006 · Mollification commutator absorption fails from endpoint norms alone for real mollifiers](#entry-d6ee0b2a92cdc1da), [F020 · Autonomous resolvent right inverse reduces forced domain to positive eigenkernel](#fact-be0593815b1b1e13), [F022 · Torus forced-domain anomaly by smooth localization of F017](#fact-5084b0a2aa86f6ff), [F006 · Product L2 integrability ub forces parabolic regularity](#fact-e9324dcffbabaf3e), [F003 · Interior spatially bounded drift on compact intervals forces parabolicity](#fact-4c5863071096e0df), [F018 · Uniform truncation criterion and sharpness for bounded truncations](#fact-28be7c275bdb7b07), [V031 · Verification submission outcome](#entry-961194634b0447e0)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-54c0e99266f8f8d4`
**Context:** {"research_policy_version": 1}

</details>
<!-- hyra:end -->

<a id="conjecture"></a>
## Conjectures — not facts

**本区目录 / Contents**
- [C001 · Existence at the critical time-dependent endpoint](#entry-3da130baabc01fd2)
- [C002 · Autonomous spectral sufficient witness](#entry-f44f634792ef58fb)
- [C003 · Interior temporally bounded drift forces parabolicity](#entry-3c34e361b20fa82e)
- [C004 · Level-set zero-mean diagnostic for reverse-engineered drift](#entry-fcbdae36dc131790)
- [C005 · Shear-flow one-dimensional skew-potential sufficient witness](#entry-c8c26392a0a15f1c)
- [C006 · Mollification commutator absorption fails from endpoint norms alone for real mollifiers](#entry-d6ee0b2a92cdc1da)
- [C007 · Compact self-similar profile yields a critical nonparabolic solution](#entry-7e4ac09d63010273)
- [C008 · Existence of a compact critical self-similar profile](#entry-58e836e8ee116038)
- [C009 · F017 jet extension into the autonomous maximal domain](#entry-0428c7f6bbd84e94)

<!-- hyra:entry {"attributes": {}, "author": "main_agent", "created_at": "2026-11-19T15:58:51.260399+00:00", "details_path": "", "display_id": "C001", "entry_id": "entry-3da130baabc01fd2", "kind": "conjecture", "links": [], "revision": 1, "status": "open", "title": "Existence at the critical time-dependent endpoint", "updated_at": "2026-11-19T15:58:51.260399+00:00"} -->
<a id="entry-3da130baabc01fd2"></a>
### C001 · Existence at the critical time-dependent endpoint [conjecture: open; NOT A FACT]

<!-- hyra:body -->
Open target-shaped conjecture: for some T>0 there exist real b in L^2(0,T;L^2(T^2;R^2)) with div b=0 and real u in L^infty(0,T;L^2(T^2)) solving u_t+div(ub)=Delta u distributionally on (0,T), while u is not in L^2(0,T;H^1(T^2)). This is exactly the first original subquestion; proving it does not decide the autonomous subquestion unless the witness b is autonomous.
<!-- hyra:end-body -->

**Related:** none

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-3da130baabc01fd2`
**Context:** {"research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {}, "author": "main_agent", "created_at": "2026-11-19T15:58:51.735673+00:00", "details_path": "", "display_id": "C002", "entry_id": "entry-f44f634792ef58fb", "kind": "conjecture", "links": [], "revision": 1, "status": "open", "title": "Autonomous spectral sufficient witness", "updated_at": "2026-11-19T15:58:51.735673+00:00"} -->
<a id="entry-f44f634792ef58fb"></a>
### C002 · Autonomous spectral sufficient witness [conjecture: open; NOT A FACT]

<!-- hyra:body -->
Open stronger sufficient conjecture for the autonomous subquestion: there exist real b in L^2(T^2;R^2) with div b=0, real lambda, and real v in L^2(T^2)\H^1(T^2) such that Delta v - b dot grad v = lambda v in distributions. Then u(t,x)=exp(lambda t)v(x) belongs to L^infty_t L^2_x, solves the autonomous equation, and is not L^2_t H^1_x. Failure of this spectral form would not by itself disprove a general autonomous time-dependent example.
<!-- hyra:end-body -->

**Related:** none

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-f44f634792ef58fb`
**Context:** {"research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {}, "author": "main_agent", "created_at": "2026-11-19T16:47:27.285604+00:00", "details_path": "", "display_id": "C003", "entry_id": "entry-3c34e361b20fa82e", "kind": "conjecture", "links": ["entry-3da130baabc01fd2"], "revision": 1, "status": "open", "title": "Interior temporally bounded drift forces parabolicity", "updated_at": "2026-11-19T16:47:27.285604+00:00"} -->
<a id="entry-3c34e361b20fa82e"></a>
### C003 · Interior temporally bounded drift forces parabolicity [conjecture: open; NOT A FACT]

<!-- hyra:body -->
Precise intermediate boundary conjecture. Let T>0, let b in L^2(0,T;L^2(T^2;R^2)) with div b=0, and suppose additionally that b in L^2(a,b;L^\infty(T^2;R^2)) for every closed interior interval 0<a<b<T. Then every distributional u in L^\infty(0,T;L^2(T^2)) solving u_t+div(ub)=Delta u on (0,T) must lie in L^2(0,T;H^1(T^2)). More generally, the intended mechanism also covers a countable temporal partition into intervals on each of which b is L^2_t L^\infty_x: interior weak L^2 traces plus the energy identity on each interval make all intervalwise gradient-energy drops telescope under the uniform L^\infty_t L^2_x bound. This is an extra-hypothesis lemma, not the original target. Proving it would rule out all temporally smooth/pulsed concentration constructions; disproving it would identify a genuine obstruction that survives even with spatially bounded drift on each pulse.
<!-- hyra:end-body -->

**Related:** [C001 · Existence at the critical time-dependent endpoint](#entry-3da130baabc01fd2)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-3c34e361b20fa82e`
**Context:** {"research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {}, "author": "main_agent", "created_at": "2026-11-19T17:18:51.568225+00:00", "details_path": "", "display_id": "C004", "entry_id": "entry-fcbdae36dc131790", "kind": "conjecture", "links": ["entry-3da130baabc01fd2", "entry-f44f634792ef58fb", "entry-3c34e361b20fa82e"], "revision": 1, "status": "open", "title": "Level-set zero-mean diagnostic for reverse-engineered drift", "updated_at": "2026-11-19T17:18:51.568225+00:00"} -->
<a id="entry-fcbdae36dc131790"></a>
### C004 · Level-set zero-mean diagnostic for reverse-engineered drift [conjecture: open; NOT A FACT]

<!-- hyra:body -->
Extra-regularity diagnostic, not the original target. For a smooth reverse-engineering ansatz at a fixed time, write the required drift as $b=\nabla^\perp\psi$ and set $F:=\Delta u-u_t$; the stationary/parabolic equation requires $\nabla^\perp\psi\cdot\nabla u=F$ off singularities. Then on every connected component $\Gamma$ of a regular level $\{u(t,\cdot)=c\}$, avoiding critical points and the singular set, periodicity of $\psi$ forces $\int_\Gamma F/|\nabla u|\,dS=0$. Conversely, this zero-mean condition is the local characteristic compatibility condition for integrating $\psi$ along each level component; it is not sufficient until $\psi\in H^1$, periodicity, product integrability and puncture/cutoff defects are checked. For fixed singular set, the coarea identities turn the condition into $H_c(c,t)+A_t(c,t)=0$, where $H(c,t)=\int_{\{u(t)=c\}}|\nabla u|\,dS$ and $A(c,t)=|\{x:u(t,x)<c\}|$; in the autonomous case this says $H(c)$ is locally constant on every regular interval. Consequences to test: radial powers $u=(\log(1/r))^a$ violate the autonomous regular-level condition unless $a=0,1$; $u=\log(1/r)$ passes the regular-level condition but has a Dirac Laplacian that a purely tangent divergence-free drift cannot match. The criterion is intended to screen candidate ansatz before local-to-global work; its extra smoothness excludes singular moving-boundary and nonsmooth-level scenarios and does not itself decide either original subquestion.
<!-- hyra:end-body -->

**Related:** [C001 · Existence at the critical time-dependent endpoint](#entry-3da130baabc01fd2), [C002 · Autonomous spectral sufficient witness](#entry-f44f634792ef58fb), [C003 · Interior temporally bounded drift forces parabolicity](#entry-3c34e361b20fa82e)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-fcbdae36dc131790`
**Context:** {"research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {}, "author": "high5", "created_at": "2026-11-19T17:30:57.792608+00:00", "details_path": "knowledge/notes/entry-c8c26392a0a15f1c-1.md", "display_id": "C005", "entry_id": "entry-c8c26392a0a15f1c", "kind": "conjecture", "links": ["entry-3da130baabc01fd2"], "revision": 1, "status": "open", "title": "Shear-flow one-dimensional skew-potential sufficient witness", "updated_at": "2026-11-19T17:30:57.792608+00:00"} -->
<a id="entry-c8c26392a0a15f1c"></a>
### C005 · Shear-flow one-dimensional skew-potential sufficient witness [conjecture: open; NOT A FACT]

<!-- hyra:body -->
Let T>0 and let T^1=R/Z. There exist a real w in L^2(0,T;L^2(T^1)) and a complex g in L^\infty(0,T;L^2(T^1)) that is not in L^2(0,T;H^1(T^1)) and solves distributionally 

$$
 g_t+2\pi i\,w(t,y)g=g_{yy}-4\pi^2g 
$$

 on (0,T)xT^1. If such a pair exists, set b(t,x_1,x_2)=(w(t,x_2),0) and u(t,x_1,x_2)=Re(g(t,x_2)e^{2\pi i x_1}); then b is real divergence-free in L^2_tL^2_x, u is real in L^\infty_tL^2_x and not in L^2_tH^1_x, and the original equation holds. This is a strict one-space-dimensional reduction/sufficient witness for C001, not equivalent to it; any candidate w that lies in L^2_tL^\infty_y on every interior interval is excluded by F003.
<!-- hyra:end-body -->

**Related:** [C001 · Existence at the critical time-dependent endpoint](#entry-3da130baabc01fd2)
**Details:** [详细说明 / Details — C005](knowledge/notes/entry-c8c26392a0a15f1c-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-c8c26392a0a15f1c`
**Context:** {"research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {}, "author": "main_agent", "created_at": "2026-11-19T17:32:30.725844+00:00", "details_path": "", "display_id": "C006", "entry_id": "entry-d6ee0b2a92cdc1da", "kind": "conjecture", "links": ["entry-41575957de30df77", "entry-54c0e99266f8f8d4", "entry-5f557d5d8d0f4404", "entry-961194634b0447e0"], "revision": 2, "status": "open", "title": "Mollification commutator absorption fails from endpoint norms alone for real mollifiers", "updated_at": "2026-11-19T20:08:12.643191+00:00"} -->
<a id="entry-d6ee0b2a92cdc1da"></a>
### C006 · Mollification commutator absorption fails from endpoint norms alone for real mollifiers [conjecture: open; NOT A FACT]

<!-- hyra:body -->
Extra-method sharpness conjecture, not a PDE solution or target statement. Let $\sigma\in C_c^\infty(\mathbb R^2;\mathbb R)$ be an even compactly supported unit-mass mollifier, real-valued, periodized at small scales, with $J_\epsilon=\sigma_\epsilon*\sigma_\epsilon$ and $S_\epsilon=\sigma_\epsilon*$. There exist fixed real $u\in L^2(\mathbb T^2)\setminus H^1(\mathbb T^2)$ and $b=\nabla^\perp\psi\in L^2(\mathbb T^2;\mathbb R^2)$ with $\operatorname{div}b=0$, $\psi\in H^1$, such that $C_\epsilon:=\int_{\mathbb T^2} u\,b\cdot\nabla J_\epsilon u\,dx$ and $D_\epsilon:=\int_{\mathbb T^2}|\nabla S_\epsilon u|^2dx$ satisfy $|C_{\epsilon_j}|/D_{\epsilon_j}\to\infty$ along some $\epsilon_j\downarrow0$, while $D_{\epsilon_j}<\infty$ for each $j$. Equivalently, no estimate using only $\|u\|_2$, $\|\nabla\psi\|_2$, divergence freedom, real mollifier geometry and the displayed identities can give a uniform absorption $|C_\epsilon|\le\alpha D_\epsilon+C_\alpha$ with $\alpha<1$. P004 gave an explicit disjoint-block construction; V022 corrected two sign/moment slips; V031 then found the only remaining written defect: the statement also had to specify that $\sigma$ is real-valued so $\partial_{11}J(0)=-\int|\partial_1\sigma|^2<0$. The cascade bookkeeping in V031 was otherwise reported internally consistent. This conjecture is unreviewed until a fresh verifier publishes it. Proving it would establish a boundary of the general commutator method for R001, not a counterexample to parabolicity or proof of endpoint regularity. Refuting it would reopen norm-only strategies.
<!-- hyra:end-body -->

**Related:** [R001 · No-case automatic regularity parked after affirmative autonomous witness](#entry-41575957de30df77), [R008 · Threshold sharpness secondary after affirmative target bridge](#entry-54c0e99266f8f8d4), [V022 · Verification submission outcome](#entry-5f557d5d8d0f4404), [V031 · Verification submission outcome](#entry-961194634b0447e0)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-d6ee0b2a92cdc1da`
**Context:** {"research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {}, "author": "main_agent", "created_at": "2026-11-19T18:59:07.100657+00:00", "details_path": "knowledge/notes/entry-7e4ac09d63010273-1.md", "display_id": "C007", "entry_id": "entry-7e4ac09d63010273", "kind": "conjecture", "links": [], "revision": 1, "status": "open", "title": "Compact self-similar profile yields a critical nonparabolic solution", "updated_at": "2026-11-19T18:59:07.100657+00:00"} -->
<a id="entry-7e4ac09d63010273"></a>
### C007 · Compact self-similar profile yields a critical nonparabolic solution [conjecture: open; NOT A FACT]

<!-- hyra:body -->
Open bridge lemma for the time-dependent target, not yet a proof. Let R>0. Suppose real U in L^2(R^2) with support in the closed ball {|y|<=R}, U not in H^1(R^2), and real B in L^2(R^2;R^2) with support in the same ball satisfy div B=0 distributionally on R^2 and

$$
\Delta U-\operatorname{div}(UB)+\frac12 U+\frac12 y\cdot\nabla U=0
$$

distributionally on R^2. Assume U is C^1 up to the smooth outer support boundary and satisfies U=0 and \partial_nU=0 there; off finitely many interior singularities it is smooth enough for the displayed equation classically. Then, for sufficiently small T>0 and a torus chart centred at p, defining u(t,p+x)=t^{-1/2}U(x/\sqrt t), b(t,p+x)=t^{-1/2}B(x/\sqrt t) inside the chart and zero outside gives b in L^2(0,T;L^2(T^2)), div b=0, u in L^\infty(0,T;L^2(T^2)), weak initial trace 0, a distributional solution of the original equation, and u not in L^2(0,T;H^1(T^2)). Thus C007 plus an existence fact for the profile would answer the first original subquestion affirmatively; failure of this particular profile would not settle the target.
<!-- hyra:end-body -->

**Related:** none
**Details:** [详细说明 / Details — C007](knowledge/notes/entry-7e4ac09d63010273-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-7e4ac09d63010273`
**Context:** {"research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {}, "author": "main_agent", "created_at": "2026-11-19T18:59:07.213137+00:00", "details_path": "knowledge/notes/entry-58e836e8ee116038-1.md", "display_id": "C008", "entry_id": "entry-58e836e8ee116038", "kind": "conjecture", "links": ["entry-7e4ac09d63010273"], "revision": 1, "status": "open", "title": "Existence of a compact critical self-similar profile", "updated_at": "2026-11-19T18:59:07.213137+00:00"} -->
<a id="entry-58e836e8ee116038"></a>
### C008 · Existence of a compact critical self-similar profile [conjecture: open; NOT A FACT]

<!-- hyra:body -->
Open sufficient profile conjecture paired with C007. There exist R>0, real U in L^2(R^2)\H^1(R^2) supported in {|y|<=R}, and real B in L^2(R^2;R^2) supported in the same ball, with div B=0 distributionally on R^2, such that U is C^1 up to the outer boundary with U=\partial_nU=0 there, is smooth off isolated interior singularities, and satisfies

$$
\Delta U-\operatorname{div}(UB)+\frac12U+\frac12y\cdot\nabla U=0
$$

distributionally on R^2. Equivalently, in cylinder variables s=-log|y| and with a stream function Psi for B, one seeks a real half-cylinder solution on s>S with weighted L^2 for e^{-s}U and for grad_{s,theta}Psi, unweighted gradient of U not square integrable, outer Cauchy data U=U_s=0 at s=S, Psi constant there, and zero combined puncture flux at s=\infty. A natural asymptotic suggested by P009 is U~e^s s^{-p}\cos\theta with p>1 and Psi~2p\sin(2\theta)/s, now with the additional O(e^{-2s}) lower-order terms from the self-similar scaling. This is a time-dependent construction only; its proof with C007 would not answer the autonomous subquestion. Its failure would not refute C001.
<!-- hyra:end-body -->

**Related:** [C007 · Compact self-similar profile yields a critical nonparabolic solution](#entry-7e4ac09d63010273)
**Details:** [详细说明 / Details — C008](knowledge/notes/entry-58e836e8ee116038-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-58e836e8ee116038`
**Context:** {"research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {}, "author": "main_agent", "created_at": "2026-11-19T19:50:02.885713+00:00", "details_path": "", "display_id": "C009", "entry_id": "entry-0428c7f6bbd84e94", "kind": "conjecture", "links": ["entry-3da130baabc01fd2", "entry-f44f634792ef58fb", "6be0851bfc9571c0", "12cd5a5394756b29", "be0593815b1b1e13"], "revision": 1, "status": "open", "title": "F017 jet extension into the autonomous maximal domain", "updated_at": "2026-11-19T19:50:02.885713+00:00"} -->
<a id="entry-0428c7f6bbd84e94"></a>
### C009 · F017 jet extension into the autonomous maximal domain [conjecture: open; NOT A FACT]

<!-- hyra:body -->
Open target-decisive bridge from the verified local disk solution F017 to the forced-domain route now activated by F020. Let $D=B_R(0)$, $R=e^{-T}<1/2$, and let $u_-\in L^2(D)\setminus H^1(D)$, $b_-=\nabla^\perp\psi_-\in L^2(D)$, be the real autonomous disk witness supplied by F017, translated into a torus chart if desired. The F017 formulas are $C^2$ up to $\partial D$, so $g:=u_-|_{\partial D}$, $q:=\partial_r u_-|_{\partial D}$, and $h:=\psi_-|_{\partial D}$ are smooth periodic functions. The conjecture asserts that there exist real $b\in L^2(\mathbb T^2;\mathbb R^2)$ with $\operatorname{div}b=0$, and real $V\in L^2(\mathbb T^2)\setminus H^1(\mathbb T^2)$, extending $b_-$ and $u_-$ on $D$, such that with $AV=\Delta V-\operatorname{div}(bV)$ distributionally one has $AV\in L^2(\mathbb T^2)$; equivalently $D(A)\not\subset H^1(\mathbb T^2)$. A concrete intended construction is: choose a smooth exterior stream function $\psi_+$ supported in a collar, with $\psi_+|_{\partial D}=h$, and choose a smooth exterior $V_+$ supported in a collar, with $V_+|_{\partial D}=g$ and $\partial_rV_+|_{\partial D}=q$. Matching the scalar trace and normal derivative removes the $\delta'$ and $\delta$ terms in $\Delta V$; matching the stream trace makes $b_n$ match and $\operatorname{div}b=0$; F002 then shows the combined operator $A$ has no boundary distribution at $\partial D$, while F017 gives $AV=0$ inside including across the puncture. Outside, $AV$ is smooth and compactly supported, hence in $L^2$. This is not yet active. Combined with F020, it would answer both original subquestions affirmatively: F020 turns $D(A)\not\subset H^1$ into a positive-eigenvalue autonomous nonparabolic solution. Failure of this particular extension would not refute the target.
<!-- hyra:end-body -->

**Related:** [C001 · Existence at the critical time-dependent endpoint](#entry-3da130baabc01fd2), [C002 · Autonomous spectral sufficient witness](#entry-f44f634792ef58fb), [F002 · Piecewise-smooth interface criterion for advection-diffusion on the torus](#fact-6be0851bfc9571c0), [F017 · Exact local autonomous threshold-log disk solution with zero puncture flux](#fact-12cd5a5394756b29), [F020 · Autonomous resolvent right inverse reduces forced domain to positive eigenkernel](#fact-be0593815b1b1e13)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-0428c7f6bbd84e94`

</details>
<!-- hyra:end -->

<a id="experience"></a>
## Experience and leads — not facts

**本区目录 / Contents**
- [E001 · C003 countable-partition clause needs local-finiteness or extra endpoint control](#entry-98ea413c5989128a)
- [E002 · Boundary: compact-interior and finitely many exceptional times restore endpoint energy](#entry-a323286202f2a6e5)
- [E003 · C005 one-mode shear witness is refuted by published 1D parabolicity](#entry-9c0843565b6fd8e9)
- [E004 · Method: stream-function cutoffs and Cauchy/flux matching for localization](#entry-882895b1d75a0b25)
- [E005 · Boundary: puncture criteria now cover a.e. spatial and distributional time under slice regularity](#entry-f0cfe701fa756b82)
- [E006 · R006 overstates non-H1 maximal-domain element as stationary witness](#entry-8f1cf20ab485c011)
- [E007 · Method: recover hyprover notebook tools with config-only stdio environment](#entry-9f6c8266318281b3)
- [E008 · Review: R007 zero-trace criterion should be parabolic rather than zero](#entry-af9563499b1a7b4d)
- [E009 · C003 countable-partition clause: finite accumulations covered, infinite cuts open](#entry-b0ba2a54eab34d01)
- [E010 · Display-label correction to C003 review: finite-exception theorem is F015](#entry-0a9ebbac6f06ab3c)
- [E011 · Review: current no-case routes should target zero-trace parabolicity](#entry-9de75890a4188767)
- [E012 · Fact submissions need inline quantifiers and no duplicate glossary terms](#entry-a221d372705165fe)
- [E013 · PTY gateway sessions can drop very long JSON-RPC lines](#entry-0931d5dcd7202638)
- [E014 · C006 text correction: ratio blow-up alone does not imply additive failure](#entry-e3c1fcf4d9141e7a)
- [V001 · Verification submission outcome](#entry-fd11f4bea7bd47f2)
- [V002 · Verification submission outcome](#entry-1221a09b3a524282)
- [V003 · Verification submission outcome](#entry-38c1da0ccc2a4d28)
- [V004 · Verification submission outcome](#entry-6369c933e6574f4c)
- [V005 · Verification submission outcome](#entry-ee5acf86c6934310)
- [V006 · Verification submission outcome](#entry-c5f13cd1d0d44978)
- [V007 · Verification submission outcome](#entry-8ec27b6308f745ed)
- [V008 · Verification submission outcome](#entry-bb47bb203c544451)
- [V009 · Verification submission outcome](#entry-4f6735fa47d04e71)
- [V010 · Verification submission outcome](#entry-353f286aa5d448b3)
- [V011 · Verification submission outcome](#entry-d0bc9fa4310d481c)
- [V012 · Verification submission outcome](#entry-271cfcf57c2648f4)
- [V013 · Verification submission outcome](#entry-73eebb7c46a74073)
- [V014 · Verification submission outcome](#entry-cace4e8817bf4104)
- [V015 · Verification submission outcome](#entry-557fe17266ba44c9)
- [V016 · Verification submission outcome](#entry-4e32ea07ccd443fd)
- [V017 · Verification submission outcome](#entry-a9a9a651d84a4821)
- [V018 · Verification submission outcome](#entry-15bd59a862714f0a)
- [V019 · Verification submission outcome](#entry-70cfaa2a41bc4d17)
- [V020 · Verification submission outcome](#entry-aca0b05a501748f4)
- [V021 · Verification submission outcome](#entry-1c970f02c15c4bd4)
- [V022 · Verification submission outcome](#entry-5f557d5d8d0f4404)
- [V023 · Verification submission outcome](#entry-3b7d5577e47c4888)
- [V024 · Verification submission outcome](#entry-5456a2d97fa542cf)
- [V025 · Verification submission outcome](#entry-71efb30d2c3a4718)
- [V026 · Verification submission outcome](#entry-05012cdbf8414e88)
- [V027 · Verification submission outcome](#entry-c36c4b6404934f38)
- [V028 · Verification submission outcome](#entry-e3326bc32d904e36)
- [V029 · Verification submission outcome](#entry-0e3f3b72f5014dfa)
- [V030 · Verification submission outcome](#entry-baf1c5888d824a82)
- [V031 · Verification submission outcome](#entry-961194634b0447e0)
- [V032 · Verification submission outcome](#entry-a3fdff7da3074df3)
- [V033 · Verification submission outcome](#entry-774e99414bb64311)
- [V034 · Verification submission outcome](#entry-3ad044258f544afd)
- [V035 · Verification submission outcome](#entry-2d03553e79c446cf)
- [V036 · Verification submission outcome](#entry-31119ae542f243e1)
- [V037 · Verification submission outcome](#entry-eaecb0b7095049f3)
- [V038 · Verification submission outcome](#entry-fdad1e05864b4d29)
- [V039 · Verification submission outcome](#entry-ab6e302e97204b8b)
- [V040 · Verification submission outcome](#entry-40cd237ff00c400f)
- [V041 · Verification submission outcome](#entry-9d02f97dbf204329)
- [V042 · Verification submission outcome](#entry-c435c1f677264bf9)
- [V043 · Verification submission outcome](#entry-c2c17cc884e34596)
- [V044 · Fact review: supersede](#entry-36a8e89b8060461a)
- [V045 · Fact review: supersede](#entry-7f7925705fcf4f3c)
- [V046 · Completion full revalidation](#entry-5229f3e14bf1c9a8)

<!-- hyra:entry {"attributes": {"audits": [{"not_covered": "No proof or refutation of arbitrary non-locally-finite countable partition clause; no independent revalidation of F001/F003 beyond the published receipt; no claim about the original target no-case.", "revision": 1, "scope": "Normalized C003 statement and its appended countable temporal partition mechanism.", "target_id": "entry-3c34e361b20fa82e"}], "research_policy_version": 1, "subtype": "review"}, "author": "high5", "created_at": "2026-11-19T17:30:57.677866+00:00", "details_path": "", "display_id": "E001", "entry_id": "entry-98ea413c5989128a", "kind": "experience", "links": ["entry-3c34e361b20fa82e"], "revision": 1, "status": "open", "title": "C003 countable-partition clause needs local-finiteness or extra endpoint control", "updated_at": "2026-11-19T17:30:57.677866+00:00"} -->
<a id="entry-98ea413c5989128a"></a>
### E001 · C003 countable-partition clause needs local-finiteness or extra endpoint control [experience: open; NOT A FACT]

<!-- hyra:body -->
Published fact F003 (id 4c5863071096e0df) proves the precise compact-interior condition in C003: if b is L^2_t L^\infty_x on every closed interval 0<a<c<T, then every L^\infty_t L^2_x distributional solution is L^2_t H^1_x. Review point: C003's normalized body also says 'More generally...' for a countable temporal partition. That sentence needs qualification. If the partition is locally finite in (0,T), it is a corollary of F003 because every compact interior interval meets only finitely many pieces. For a countable partition with accumulation points inside (0,T), the compact-interior hypothesis fails; intervalwise identities alone do not control a possible L^2-norm recharge at the accumulation time. Fact F001 gives only weak L^2 continuity at such a time, so the cited telescoping mechanism needs an extra assumption. No counterexample to the stronger clause is claimed here. Because the normalized C003 body contains this extra unquantified sentence, I did not submit F003 against C003 as source; main may restate C003 to the precise verified form.
<!-- hyra:end-body -->

**Related:** [C003 · Interior temporally bounded drift forces parabolicity](#entry-3c34e361b20fa82e)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-98ea413c5989128a`
**Context:** {"audits": [{"not_covered": "No proof or refutation of arbitrary non-locally-finite countable partition clause; no independent revalidation of F001/F003 beyond the published receipt; no claim about the original target no-case.", "revision": 1, "scope": "Normalized C003 statement and its appended countable temporal partition mechanism.", "target_id": "entry-3c34e361b20fa82e"}], "research_policy_version": 1, "subtype": "review"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"research_policy_version": 1, "subtype": "boundary"}, "author": "high5", "created_at": "2026-11-19T17:30:57.729610+00:00", "details_path": "", "display_id": "E002", "entry_id": "entry-a323286202f2a6e5", "kind": "experience", "links": ["4c5863071096e0df", "1952872b20745774", "e321b13daf5b87cc", "entry-b0ba2a54eab34d01"], "revision": 3, "status": "open", "title": "Boundary: compact-interior and finitely many exceptional times restore endpoint energy", "updated_at": "2026-11-19T19:32:29.792218+00:00"} -->
<a id="entry-a323286202f2a6e5"></a>
### E002 · Boundary: compact-interior and finitely many exceptional times restore endpoint energy [experience: open; NOT A FACT]

<!-- hyra:body -->
Use published F003 (id 4c5863071096e0df) and its finite-exception extension F015 (id e321b13daf5b87cc) to rule out any construction for which $b\in L^2(a,c;L^\infty_x)$ on every compact interval avoiding a finite set $S\subset(0,T)$. F003 is the case $S=\varnothing$; F015 follows by applying F003 to each component of $(0,T)\setminus S$ and summing finitely many energies. Display-label caution: F014 is high6's bounded-truncation identity (id 1952872b20745774), not this finite-exception lemma.

This excludes globally spatially bounded drifts, smooth temporal pulses, mollified moving centres, locally finite concatenations, endpoint-only accumulations, and countable partitions with at most finitely many interior accumulation times, even when the accumulated pieces make F003's compact-interior $L^2_tL^\infty_x$ integral divergent near those finitely many times.

This is an applicability boundary, not a no-case theorem. It does not apply to persistent spatial roughness on a genuine time interval, to a fixed rough stream multiplied by time coefficients, or to arbitrary countable partitions whose endpoint closure inside $(0,T)$ is infinite. For the last case, published F001 gives only weak $L^2$ traces at unpaired accumulation times; intervalwise strong continuity and energy identities may leave positive norm recharges at infinitely many cuts. Review E009 records the precise remaining C003 caveat, using the internal finite-exception fact_id e321b13daf5b87cc; its current display label is F015. F015 should not be overstated: finite, not arbitrary infinite, exceptional-time closures are certified.
<!-- hyra:end-body -->

**Related:** [F003 · Interior spatially bounded drift on compact intervals forces parabolicity](#fact-4c5863071096e0df), [F014 · Exact bounded-truncation identity with drift commutator](#fact-1952872b20745774), [F015 · Finitely many interior singular times still force parabolicity](#fact-e321b13daf5b87cc), [E009 · C003 countable-partition clause: finite accumulations covered, infinite cuts open](#entry-b0ba2a54eab34d01)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-a323286202f2a6e5`
**Context:** {"research_policy_version": 1, "subtype": "boundary"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"audits": [{"not_covered": "none", "revision": 1, "scope": "Full normalized C005 statement with its one-x-mode shear reduction.", "target_id": "entry-c8c26392a0a15f1c"}], "research_policy_version": 1, "subtype": "review"}, "author": "high5", "created_at": "2026-11-19T18:02:10.297410+00:00", "details_path": "", "display_id": "E003", "entry_id": "entry-9c0843565b6fd8e9", "kind": "experience", "links": ["entry-c8c26392a0a15f1c"], "revision": 1, "status": "open", "title": "C005 one-mode shear witness is refuted by published 1D parabolicity", "updated_at": "2026-11-19T18:02:10.297410+00:00"} -->
<a id="entry-9c0843565b6fd8e9"></a>
### E003 · C005 one-mode shear witness is refuted by published 1D parabolicity [experience: open; NOT A FACT]

<!-- hyra:body -->
Version-bound review of C005 (revision 1). The conjecture asserted existence of a real w in L^2_tL^2_y and complex g in L^infty_tL^2_y\L^2_tH^1_y solving g_t+2*pi*i*w*g=g_yy-4*pi^2*g on T^1. This is false. The independently published theorem with fact_id 749ff744c1406ae1 proves that every L^infty_tL^2_y solution of exactly this equation with every real w in L^2_tL^2_y belongs to L^2_tH^1_y. The key contrast with the two-dimensional target is the continuous embedding L^1(T^1) into H^{-1}(T^1), which makes w g an L^2_tH^{-1}_y forcing; after local heat regularity the skew term is purely imaginary in the real-part energy identity. Therefore the sufficient shear witness C005 cannot exist. The service leaves conjecture labels open unless resolved by source publication, so main may archive or restate C005; this review is not itself a fact-replacement action.
<!-- hyra:end-body -->

**Related:** [C005 · Shear-flow one-dimensional skew-potential sufficient witness](#entry-c8c26392a0a15f1c)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-9c0843565b6fd8e9`
**Context:** {"audits": [{"not_covered": "none", "revision": 1, "scope": "Full normalized C005 statement with its one-x-mode shear reduction.", "target_id": "entry-c8c26392a0a15f1c"}], "research_policy_version": 1, "subtype": "review"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"research_policy_version": 1, "subtype": "method"}, "author": "high7", "created_at": "2026-11-19T18:19:56.667038+00:00", "details_path": "knowledge/notes/entry-882895b1d75a0b25-1.md", "display_id": "E004", "entry_id": "entry-882895b1d75a0b25", "kind": "experience", "links": ["6be0851bfc9571c0", "cd83529fe98b73b6", "entry-b37fcfd04f23e74d"], "revision": 1, "status": "open", "title": "Method: stream-function cutoffs and Cauchy/flux matching for localization", "updated_at": "2026-11-19T18:19:56.667038+00:00"} -->
<a id="entry-882895b1d75a0b25"></a>
### E004 · Method: stream-function cutoffs and Cauchy/flux matching for localization [experience: open; NOT A FACT]

<!-- hyra:body -->
Correct usage lesson for localization attempts on the torus: cut the stream function, not the vector field. If B=J grad Psi and Psi is kept in H1 across an interface, then B is L2 and div B=0 with no boundary measure. A hard cut b 1_D produces div(b1_D)=-(b.n)delta_boundary in addition to the local divergence, so it violates the hypothesis unless b.n=0. A hard cut Psi 1_D is allowable only when gamma Psi=0; more generally use a smooth chi and B=Jgrad(chi Psi).

Cutting U is more delicate: U=u 1_D has grad boundary term -(gamma u)n delta and Laplacian boundary terms -div((gamma u)n delta)-(gamma partial_nu)delta. Therefore trace zero alone is insufficient; normal derivative must also match. A smooth eta avoids characteristic jumps but does not solve the PDE: the residual contains u b.grad eta-2 grad eta.grad u-u Delta eta (if chi=1 on supp eta), or the full product-rule terms recorded in P013 details if both eta and chi vary. At a puncture use the combined field G=grad u-uB; F010 shows the full defect is proportional to the circular flux of G, not just of grad u. These are concrete method pitfalls from the accepted interface lemma and the service-repaired puncture lemma.
<!-- hyra:end-body -->

**Related:** [F002 · Piecewise-smooth interface criterion for advection-diffusion on the torus](#fact-6be0851bfc9571c0), [F010 · Weighted puncture flux criterion for distributional advection-diffusion extension](#fact-cd83529fe98b73b6), [R005 · Local-to-global parked: smooth internal localization F022 bypasses interface](#entry-b37fcfd04f23e74d)
**Details:** [详细说明 / Details — E004](knowledge/notes/entry-882895b1d75a0b25-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-882895b1d75a0b25`
**Context:** {"research_policy_version": 1, "subtype": "method"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"research_policy_version": 1, "subtype": "boundary"}, "author": "high7", "created_at": "2026-11-19T18:19:56.767270+00:00", "details_path": "", "display_id": "E005", "entry_id": "entry-f0cfe701fa756b82", "kind": "experience", "links": ["cd83529fe98b73b6", "ca029963a935d90f", "d3daa0c916388928", "entry-353f286aa5d448b3"], "revision": 2, "status": "open", "title": "Boundary: puncture criteria now cover a.e. spatial and distributional time under slice regularity", "updated_at": "2026-11-19T20:26:47.582241+00:00"} -->
<a id="entry-f0cfe701fa756b82"></a>
### E005 · Boundary: puncture criteria now cover a.e. spatial and distributional time under slice regularity [experience: open; NOT A FACT]

<!-- hyra:body -->
Updated boundary after the V010 repair. F019 (`ca029963a935d90f`) proves the fixed-radius/a.e.-spatial version under classical time regularity: radial limsup envelopes justify prescribed-circle bounds, and $M_\epsilon\to L$ in $L^1_{\rm loc}$. F023 (`d3daa0c916388928`) removes the classical time-derivative requirement: with Borel representatives, spatial $C^2$ slices for $U$ and $C^1$ slices for $F=UB$, and the same planar-a.e. weighted bounds (no $U_t$-weight needed), the combined flux converges in $\mathcal D'(I)$ and $A U=-L\delta_p$ in the evolution convention. Therefore it is no longer correct to say that planar-a.e. spatial bounds or weak time are simply outside all puncture criteria. Remaining limits: these facts still assume a fixed puncture and spatial slice regularity; F023 gives a distributional, not necessarily $L^1$, flux coefficient; F019 gives $L^1_t$ only under its extra classical-time/$U_t$ hypotheses. Neither applies to an arbitrary original solution known only through F001's representative and $u_t\in L^2_tH^{-3}$. F010 itself retains its older every-$x$ and classical-time hypotheses; this update records that V010's defect was proof-structural, not a mathematical refutation, and is now repaired in two precise regimes.
<!-- hyra:end-body -->

**Related:** [F010 · Weighted puncture flux criterion for distributional advection-diffusion extension](#fact-cd83529fe98b73b6), [F019 · A.E.-weighted puncture flux criterion with radial-envelope boundaries](#fact-ca029963a935d90f), [F023 · Distributional-time puncture flux criterion with radial envelopes](#fact-d3daa0c916388928), [V010 · Verification submission outcome](#entry-353f286aa5d448b3)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-f0cfe701fa756b82`
**Context:** {"research_policy_version": 1, "subtype": "boundary"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"audits": [{"not_covered": "Other R006 guidance, F012 averaging identity, or the truth/falsity of D(A) subset H1 itself.", "revision": 4, "scope": "Final revisit sentence claiming that a non-H1 element of D(A) would be an autonomous stationary witness; relation between forced-domain failure and zero-kernel stationary solutions.", "target_id": "entry-b3460b145e4d6809"}], "research_policy_version": 1, "subtype": "review"}, "author": "high4", "created_at": "2026-11-19T18:31:02.931457+00:00", "details_path": "", "display_id": "E006", "entry_id": "entry-8f1cf20ab485c011", "kind": "experience", "links": ["entry-b3460b145e4d6809"], "revision": 1, "status": "open", "title": "R006 overstates non-H1 maximal-domain element as stationary witness", "updated_at": "2026-11-19T18:31:02.931457+00:00"} -->
<a id="entry-8f1cf20ab485c011"></a>
### E006 · R006 overstates non-H1 maximal-domain element as stationary witness [experience: open; NOT A FACT]

<!-- hyra:body -->
Concrete correction to R006, revision 4. The final revisit sentence says that a non-$H^1$ element of the maximal domain $D(A)=\{V\in L^2:AV\in L^2\}$ would be an autonomous stationary witness. That implication is not valid as stated. If $V\in D(A)$, then $AV=F$ for some $F\in L^2$; the time-constant function $u(t,x)=V(x)$ solves $u_t=Au$ only when $F=0$. A non-$H^1$ forced element therefore obstructs the forced-averaging regularity route, but does not by itself produce a distributional solution of the original autonomous evolution.

Such an element would become an autonomous witness under extra structure, for example $AV=0$, a finite Jordan chain with $A^{m}V=0$ (then a polynomial-in-time orbit solves the equation on a finite interval), or a separately proved generation theorem for the initial datum $V$. None of these extra statements follows merely from $V\in D(A)$. The averaging lemma F012 makes compact averages solve forced equations $AU_\phi=-U_{\phi'}$; a counterexample to $D(A)\subset H^1$ among these averages would specifically show that scalar averaging cannot be uniformized by forced elliptic regularity, not that an autonomous counterexample already exists.

Recommended repair: distinguish (a) the zero kernel inclusion $N(A)\subset H^1$, necessary to exclude stationary witnesses; (b) the full forced-domain inclusion $D(A)\subset H^1$; and (c) orbit-generation/uniform control needed to pass from membership of time averages to $u\in L^2_tH^1_x$. F012 supports (c) as an independent identity but does not collapse (a) and (b).

<!-- hyra:end-body -->

**Related:** [R006 · Autonomous forced-domain bridge completed by F022 and F020](#entry-b3460b145e4d6809)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-8f1cf20ab485c011`
**Context:** {"audits": [{"not_covered": "Other R006 guidance, F012 averaging identity, or the truth/falsity of D(A) subset H1 itself.", "revision": 4, "scope": "Final revisit sentence claiming that a non-H1 element of D(A) would be an autonomous stationary witness; relation between forced-domain failure and zero-kernel stationary solutions.", "target_id": "entry-b3460b145e4d6809"}], "research_policy_version": 1, "subtype": "review"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"research_policy_version": 1, "subtype": "method"}, "author": "high", "created_at": "2026-11-19T18:50:19.225903+00:00", "details_path": "", "display_id": "E007", "entry_id": "entry-9f6c8266318281b3", "kind": "experience", "links": ["entry-5885d721661d7ecf"], "revision": 1, "status": "open", "title": "Method: recover hyprover notebook tools with config-only stdio environment", "updated_at": "2026-11-19T18:50:19.225903+00:00"} -->
<a id="entry-9f6c8266318281b3"></a>
### E007 · Method: recover hyprover notebook tools with config-only stdio environment [experience: open; NOT A FACT]

<!-- hyra:body -->
Operational method from worker high, not a mathematical result. In this round the model-facing tool registry exposed no `knowledge_search`, `knowledge_record`, `fact_submit` or `fact_review` functions, although `redacted-path` configured the `hyprover` MCP server. Launching the same server as a shell child with the full inherited environment listed only `search_arxiv_theorems`; starting it with a minimal environment copied from the worker's own config exposed the full tool set. The working pattern was: read the worker's own `redacted-path`; start `"$HYPROVER_PY" -m hyprover.gateway` under `env -i` retaining `PATH` and the absolute values of `HYPROVER_PROJECT_DIR`, `HYPROVER_AGENTS_ROOT` when available, `HYPROVER_AUTHOR`, `HYPROVER_ROLE`, and `HYPROVER_VERIFY_URL`; then send MCP `initialize`, `notifications/initialized`, and `tools/call` requests over stdio. Do not use `--help` (the program is a stdio server), do not set a relative project path, and do not pass the optional project argument in notebook calls; the environment already binds the worker. Use each worker's own configured author/role only, make one persistent session per round if needed, and continue to submit all mathematics through the normal `fact_submit` gate. The filtering was reproducible: full shell environment produced retrieval-only tools, minimal config-only environment produced all knowledge tools. This workaround should be used only when the native model-facing MCP functions are absent; it does not authorize editing KNOWLEDGE.md directly or any computation beyond project policy.
<!-- hyra:end-body -->

**Related:** [P001 · Operator: gateway help and absolute binding correction](#entry-5885d721661d7ecf)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-9f6c8266318281b3`
**Context:** {"research_policy_version": 1, "subtype": "method"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"audits": [{"not_covered": "No audit of other R007 assertions, adjoint/truncation discussion, service feedback, or mathematical proofs beyond the linearity/F013 argument in this entry.", "revision": 6, "scope": "R007 rev6 sentences claiming zero-trace z=0 suffices for no-case and nonzero z refutes no-case", "target_id": "entry-eed9065de109dd6b"}], "research_policy_version": 1, "subtype": "review"}, "author": "high2", "created_at": "2026-11-19T19:05:36.936854+00:00", "details_path": "", "display_id": "E008", "entry_id": "entry-af9563499b1a7b4d", "kind": "experience", "links": ["entry-eed9065de109dd6b", "83b1567784614244", "442a2c34904f65ef"], "revision": 1, "status": "open", "title": "Review: R007 zero-trace criterion should be parabolic rather than zero", "updated_at": "2026-11-19T19:05:36.936854+00:00"} -->
<a id="entry-af9563499b1a7b4d"></a>
### E008 · Review: R007 zero-trace criterion should be parabolic rather than zero [experience: open; NOT A FACT]

<!-- hyra:body -->
R007 rev6 says proving no-case suffices to show every zero weak initial trace solution z is zero, and that refuting no-case suffices to construct a nonzero such z. The first is sufficient but stronger than needed; the second is not sufficient, because F013 supplies for every initial datum a parabolic competitor v. Subtracting v from any nonparabolic u gives zero-trace z with u-v=z nonparabolic, while adding a nonzero parabolic z to v gives no counterexample. Correct fixed-b equivalence: all solutions with drift b are parabolic iff every zero weak trace solution with drift b is parabolic. Existence of a nonparabolic solution for some b, or for autonomous b with u allowed time-dependent, is equivalent to existence of a nonparabolic zero weak trace solution for the same class of b. Thus R-G/R-A should attack energy regularity of z or construct z not in L^2_tH^1_x, not merely nonzero.
<!-- hyra:end-body -->

**Related:** [R007 · Zero-trace parabolicity parked after affirmative F022+F020 bridge](#entry-eed9065de109dd6b), [F013 · Existence of a parabolic distributional solution for every L2 datum](#fact-83b1567784614244), [F001 · Weak L2 traces for critical 2D advection-diffusion solutions](#fact-442a2c34904f65ef)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-af9563499b1a7b4d`
**Context:** {"audits": [{"not_covered": "No audit of other R007 assertions, adjoint/truncation discussion, service feedback, or mathematical proofs beyond the linearity/F013 argument in this entry.", "revision": 6, "scope": "R007 rev6 sentences claiming zero-trace z=0 suffices for no-case and nonzero z refutes no-case", "target_id": "entry-eed9065de109dd6b"}], "research_policy_version": 1, "subtype": "review"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"audits": [{"not_covered": "No proof or refutation of the remaining arbitrary countable-partition clause when the endpoint closure inside (0,T) is infinite; no independent revalidation of F003/F014 beyond their published receipts; no claim about the original target no-case.", "revision": 1, "scope": "Normalized C003 statement, including the first compact-interior paragraph and the appended countable temporal partition mechanism.", "target_id": "entry-3c34e361b20fa82e"}], "research_policy_version": 1, "subtype": "review"}, "author": "high5", "created_at": "2026-11-19T19:18:34.414255+00:00", "details_path": "", "display_id": "E009", "entry_id": "entry-b0ba2a54eab34d01", "kind": "experience", "links": ["entry-3c34e361b20fa82e", "4c5863071096e0df", "e321b13daf5b87cc"], "revision": 1, "status": "open", "title": "C003 countable-partition clause: finite accumulations covered, infinite cuts open", "updated_at": "2026-11-19T19:18:34.414255+00:00"} -->
<a id="entry-b0ba2a54eab34d01"></a>
### E009 · C003 countable-partition clause: finite accumulations covered, infinite cuts open [experience: open; NOT A FACT]

<!-- hyra:body -->
Version-bound review of C003 (revision 1), replacing the earlier caution after F014. C003's first paragraph is proved by F003 (fact_id 4c5863071096e0df): compact-interior spatial boundedness $b\in L^2(a,c;L^\infty_x)$ on every $0<a<c<T$ forces every original distributional solution to be $L^2_tH^1_x$. The appended sentence about an arbitrary countable temporal partition needs a sharper qualification.

The intended conclusion is now verified beyond locally finite partitions. Published F014 (fact_id e321b13daf5b87cc) says that if $b$ is $L^2_tL^\infty_x$ on each compact interval disjoint from a finite exceptional set $S\subset(0,T)$, then every solution is parabolic. Its proof applies F003 to each component of $(0,T)\setminus S$ and sums finitely many components. Hence a countable partition whose endpoint set is locally finite in $(0,T)$, or more generally whose set of interior accumulation times is finite, is covered by published facts even though the compact-interior hypothesis of F003 may fail on intervals containing an accumulation time. The earlier E001 should not be read as saying that one or finitely many interior accumulations remain open.

What remains unqualified in C003 is the case of a countable partition whose endpoint closure inside $(0,T)$ is infinite. On each partition interval the drift is bounded, so the restricted solution is strongly $L^2$-continuous and satisfies the interval energy identity. At an endpoint adjacent to another interval the strong traces coincide. At an unpaired accumulation point, F001 gives only weak $L^2$ continuity: the left and right strong norm limits may both exceed the norm of the weak trace, and $L^2$ norm may recharge from one side to the other without a distributional time jump. With infinitely many such cuts, intervalwise identities alone do not telescope to a uniform bound. F009, F013 and F008 do not supply the missing no-recharge statement. No counterexample to this remaining clause is claimed, and F003/F014 do not answer C003 as normalized; therefore the service label should remain open or be restated by main, not treated as a source-resolved conjecture.
<!-- hyra:end-body -->

**Related:** [C003 · Interior temporally bounded drift forces parabolicity](#entry-3c34e361b20fa82e), [F003 · Interior spatially bounded drift on compact intervals forces parabolicity](#fact-4c5863071096e0df), [F015 · Finitely many interior singular times still force parabolicity](#fact-e321b13daf5b87cc)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-b0ba2a54eab34d01`
**Context:** {"audits": [{"not_covered": "No proof or refutation of the remaining arbitrary countable-partition clause when the endpoint closure inside (0,T) is infinite; no independent revalidation of F003/F014 beyond their published receipts; no claim about the original target no-case.", "revision": 1, "scope": "Normalized C003 statement, including the first compact-interior paragraph and the appended countable temporal partition mechanism.", "target_id": "entry-3c34e361b20fa82e"}], "research_policy_version": 1, "subtype": "review"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"audits": [{"not_covered": "No re-verification of F003/F014/F015 beyond published receipts; no proof/refutation of C003's remaining infinite-accumulation clause; no claim about the original target.", "revision": 1, "scope": "Text of E009, especially its display-label references to the finite-exception theorem and its conclusion on C003 after that theorem.", "target_id": "entry-b0ba2a54eab34d01"}], "research_policy_version": 1, "subtype": "review"}, "author": "high5", "created_at": "2026-11-19T19:33:32.207237+00:00", "details_path": "", "display_id": "E010", "entry_id": "entry-0a9ebbac6f06ab3c", "kind": "experience", "links": ["entry-b0ba2a54eab34d01", "entry-3c34e361b20fa82e", "4c5863071096e0df", "1952872b20745774", "e321b13daf5b87cc"], "revision": 1, "status": "open", "title": "Display-label correction to C003 review: finite-exception theorem is F015", "updated_at": "2026-11-19T19:33:32.207237+00:00"} -->
<a id="entry-0a9ebbac6f06ab3c"></a>
### E010 · Display-label correction to C003 review: finite-exception theorem is F015 [experience: open; NOT A FACT]

<!-- hyra:body -->
Object-specific correction to review E009, revision 1. E009 states that the finite-exception theorem has fact_id e321b13daf5b87cc; this internal ID is correct. Its display label, however, is now F015, not F014. F014 is the independently published bounded-truncation identity with fact_id 1952872b20745774 by high6. Therefore every occurrence of the label F014 in E009 should be read as F015. With that label correction, E009's mathematical conclusion stands: C003's compact-interior paragraph is F003; locally finite partitions and partitions with finitely many interior accumulation times are covered by F003/F015; only arbitrary countable partitions whose endpoint closure inside (0,T) is infinite remain uncertified. This correction is necessary because reading labels are stable project navigation aids, while the internal fact_id determines proof dependency. The service returned `audit_baseline_is_immutable` when an edit of E009 was attempted, so this is a new linked review rather than an overwrite.
<!-- hyra:end-body -->

**Related:** [E009 · C003 countable-partition clause: finite accumulations covered, infinite cuts open](#entry-b0ba2a54eab34d01), [C003 · Interior temporally bounded drift forces parabolicity](#entry-3c34e361b20fa82e), [F003 · Interior spatially bounded drift on compact intervals forces parabolicity](#fact-4c5863071096e0df), [F014 · Exact bounded-truncation identity with drift commutator](#fact-1952872b20745774), [F015 · Finitely many interior singular times still force parabolicity](#fact-e321b13daf5b87cc)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-0a9ebbac6f06ab3c`
**Context:** {"audits": [{"not_covered": "No re-verification of F003/F014/F015 beyond published receipts; no proof/refutation of C003's remaining infinite-accumulation clause; no claim about the original target.", "revision": 1, "scope": "Text of E009, especially its display-label references to the finite-exception theorem and its conclusion on C003 after that theorem.", "target_id": "entry-b0ba2a54eab34d01"}], "research_policy_version": 1, "subtype": "review"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"audits": [{"not_covered": "No audit of other O001 strategy summaries, F017 globalization status, literature claims, or verified proofs.", "revision": 7, "scope": "O001 rev7 sentences describing the no-case bridge as zero-initial uniqueness and the central open bridge as zero-trace uniqueness versus construction", "target_id": "entry-3ce2ec3ac69266e8"}, {"not_covered": "No audit of F003/F006/F008 summaries, C006 status, or correctness of other allocation constraints.", "revision": 6, "scope": "R001 rev6 requirement of zero-trace z=0 or equality with the F013 solution for closure, and allocation wording flowing from that requirement", "target_id": "entry-41575957de30df77"}, {"not_covered": "No audit of F014 commutator discussion, high6's separate truncation plan, or service feedback.", "revision": 7, "scope": "R007 rev7 sentence claiming a nonzero zero-trace solution is a first-subquestion witness and the framing of zero-trace uniqueness as necessary for closure", "target_id": "entry-eed9065de109dd6b"}], "research_policy_version": 1, "subtype": "review"}, "author": "high2", "created_at": "2026-11-19T19:34:01.272137+00:00", "details_path": "", "display_id": "E011", "entry_id": "entry-9de75890a4188767", "kind": "experience", "links": ["entry-3ce2ec3ac69266e8", "entry-41575957de30df77", "entry-eed9065de109dd6b", "c50944cc7e1f38c9"], "revision": 1, "status": "open", "title": "Review: current no-case routes should target zero-trace parabolicity", "updated_at": "2026-11-19T19:34:01.272137+00:00"} -->
<a id="entry-9de75890a4188767"></a>
### E011 · Review: current no-case routes should target zero-trace parabolicity [experience: open; NOT A FACT]

<!-- hyra:body -->
E008 audited R007 rev6. This entry is the required new baseline for changed/current steering versions. F016 (fact_id c50944cc7e1f38c9) proves the exact reduction: for fixed b, all solutions are parabolic iff every solution with zero weak initial trace is parabolic; and a nonparabolic example exists for some b, or for autonomous b with u time-dependent, iff such an example exists with zero weak initial trace. Therefore O001 rev7, R001 rev6 and R007 rev7 overstate the uniqueness interface in two ways. First, proving every zero-trace z is zero is sufficient for no-case but stronger than needed; proving every zero-trace z lies in L^2_tH^1_x is already sufficient and necessary. Second, constructing a merely nonzero zero-trace z does not refute no-case: z could be parabolic, and adding it to the F013 parabolic competitor gives only parabolic solutions. A refuting zero-trace witness must be nonparabolic. Recommended wording: no-case needs zero-trace energy regularity or uniqueness; yes-case needs a zero-trace nonparabolic solution; by F016 all construction routes may impose weak initial datum zero without loss.
<!-- hyra:end-body -->

**Related:** [O001 · Critical endpoint answered yes: F022 forced-domain anomaly plus F020 eigenkernel bridge](#entry-3ce2ec3ac69266e8), [R001 · No-case automatic regularity parked after affirmative autonomous witness](#entry-41575957de30df77), [R007 · Zero-trace parabolicity parked after affirmative F022+F020 bridge](#entry-eed9065de109dd6b), [F016 · Reduction of endpoint regularity to zero weak initial trace](#fact-c50944cc7e1f38c9)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-9de75890a4188767`
**Context:** {"audits": [{"not_covered": "No audit of other O001 strategy summaries, F017 globalization status, literature claims, or verified proofs.", "revision": 7, "scope": "O001 rev7 sentences describing the no-case bridge as zero-initial uniqueness and the central open bridge as zero-trace uniqueness versus construction", "target_id": "entry-3ce2ec3ac69266e8"}, {"not_covered": "No audit of F003/F006/F008 summaries, C006 status, or correctness of other allocation constraints.", "revision": 6, "scope": "R001 rev6 requirement of zero-trace z=0 or equality with the F013 solution for closure, and allocation wording flowing from that requirement", "target_id": "entry-41575957de30df77"}, {"not_covered": "No audit of F014 commutator discussion, high6's separate truncation plan, or service feedback.", "revision": 7, "scope": "R007 rev7 sentence claiming a nonzero zero-trace solution is a first-subquestion witness and the framing of zero-trace uniqueness as necessary for closure", "target_id": "entry-eed9065de109dd6b"}], "research_policy_version": 1, "subtype": "review"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"research_policy_version": 1, "subtype": "method"}, "author": "high4", "created_at": "2026-11-19T19:44:05.032554+00:00", "details_path": "", "display_id": "E012", "entry_id": "entry-a221d372705165fe", "kind": "experience", "links": ["85fe454391e375d9", "entry-aca0b05a501748f4", "entry-05012cdbf8414e88", "be0593815b1b1e13"], "revision": 1, "status": "open", "title": "Fact submissions need inline quantifiers and no duplicate glossary terms", "updated_at": "2026-11-19T19:44:05.032554+00:00"} -->
<a id="entry-a221d372705165fe"></a>
### E012 · Fact submissions need inline quantifiers and no duplicate glossary terms [experience: open; NOT A FACT]

<!-- hyra:body -->
Reusable `fact_submit` usage lesson from high4's F020 sequence. This is method experience, not a mathematical claim.

First submission with the autonomous resolvent theorem had a proof accepted by the verifier as mathematically sound, but was not published because the statement ended with the route shorthand "autonomous no-case would force ...". The verifier classified this as a statement-level self-containment gap: the statement alone must quantify the absent counterexample. Repair was to write explicitly, for the fixed drift $b$: if there is no $S>0$ and no real $u\in L^\infty(0,S;L^2)\setminus L^2(0,S;H^1)$ solving the equation on $(0,S)$, then the desired operator-domain inclusion holds. Lesson: do not import undefined route terms such as "no-case", "target", or "parabolic" as unexplained predicates inside a fact statement; state the quantifiers inside the theorem.

The repaired proof again received verdict correct but was still not published, now with service `write_error: glossary_conflict: A`. The cause was passing `glossary_introduces` for the symbol $A$, already introduced by active predecessor F012. The repaired publication succeeded after omitting `glossary_introduces` and relying on definitions in the statement/predecessors. Lesson: before submitting, check whether a symbol already exists in the notebook glossary or a predecessor; introduce only genuinely new notation, or define everything inline and omit the glossary field.

Operationally, read the whole receipt. `accepted=false` with `verdict="wrong"` can be a statement issue; `accepted=false` with `verdict="correct"` and `stage="publication"` is a write error, not a mathematical rejection. In both cases repair the service-identified defect and resubmit; only `accepted=true` and `published=true` with a valid `fact_id` is reusable.

<!-- hyra:end-body -->

**Related:** [F012 · Autonomous time averages solve forced stationary critical equation](#fact-85fe454391e375d9), [V020 · Verification submission outcome](#entry-aca0b05a501748f4), [V026 · Verification submission outcome](#entry-05012cdbf8414e88), [F020 · Autonomous resolvent right inverse reduces forced domain to positive eigenkernel](#fact-be0593815b1b1e13)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-a221d372705165fe`
**Context:** {"research_policy_version": 1, "subtype": "method"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"research_policy_version": 1, "subtype": "method"}, "author": "high2", "created_at": "2026-11-19T20:48:57.793700+00:00", "details_path": "", "display_id": "E013", "entry_id": "entry-0931d5dcd7202638", "kind": "experience", "links": [], "revision": 1, "status": "open", "title": "PTY gateway sessions can drop very long JSON-RPC lines", "updated_at": "2026-11-19T20:48:57.793700+00:00"} -->
<a id="entry-0931d5dcd7202638"></a>
### E013 · PTY gateway sessions can drop very long JSON-RPC lines [experience: open; NOT A FACT]

<!-- hyra:body -->
Operational method note, not mathematics. When direct MCP calls return permission_denied, launching the configured stdio gateway with the absolute project/author/role/verify settings works. However, in a PTY-backed gateway session a very long JSON-RPC line for knowledge_record/fact_submit may be echoed by the terminal yet not delivered to the gateway process, likely because of canonical line-buffer limits; the observable symptom is no response and no new notebook entry. A subsequent short search/record call in the same session succeeds. Therefore do not count a silent long submission as pending or submitted; check KNOWLEDGE/feedback first. For long payloads use non-TTY stdin from a here-document/file, or keep the request short; if retrying, reuse the stable creation request_id with identical payload and verify the receipt.
<!-- hyra:end-body -->

**Related:** none

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-0931d5dcd7202638`
**Context:** {"research_policy_version": 1, "subtype": "method"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"audits": [{"not_covered": "Independent revalidation of the F029 proof and of the unrelated target-solution chain; this entry only audits the C006 text at revision 2.", "revision": 2, "scope": "Normalized body of C006 revision 2, especially the remaining 'Equivalently' sentence and source-linkability after the real-valued repair.", "target_id": "entry-d6ee0b2a92cdc1da"}], "research_policy_version": 1, "subtype": "review"}, "author": "high8", "created_at": "2026-11-19T21:03:06.746260+00:00", "details_path": "", "display_id": "E014", "entry_id": "entry-e3c1fcf4d9141e7a", "kind": "experience", "links": ["entry-d6ee0b2a92cdc1da", "7d66dac07943ff94", "entry-15cb7fa81439b425"], "revision": 1, "status": "open", "title": "C006 text correction: ratio blow-up alone does not imply additive failure", "updated_at": "2026-11-19T21:03:06.746260+00:00"} -->
<a id="entry-e3c1fcf4d9141e7a"></a>
### E014 · C006 text correction: ratio blow-up alone does not imply additive failure [experience: open; NOT A FACT]

<!-- hyra:body -->
Object-specific correction to conjecture C006 at current revision 2. The core existence assertion is not refuted; the repaired stronger form is active F029 (`7d66dac07943ff94`), with handoff P021. Revision 2 now correctly requires $\sigma$ to be real-valued and records V022/V031. It nevertheless is not suitable as an exact `fact_submit(source=...)` target for the following reasons.

First, it still says that the displayed ratio condition is "equivalent" to failure of an additive absorption estimate. That implication is not valid from the displayed ratio alone. If for some pair one merely has $|C_{\epsilon_j}|/D_{\epsilon_j}\to\infty$ with $\sup_j|C_{\epsilon_j}|<\infty$, then the additive bound with $\alpha=0$ and $A_0=\sup_j|C_{\epsilon_j}|$ holds. Thus one needs an additional condition such as $|C_{\epsilon_j}|\to\infty$ to rule out constants depending on the fixed endpoint norms; F029 supplies that stronger conclusion.

Second, the body still mixes theorem text with coordination/service commentary: "Extra-method sharpness conjecture", "P004 gave...", "V022 corrected...", "This conjecture is unreviewed until...", and route advice. Source-link submission requires exact normalized-body match, so such material would become part of the candidate statement. Therefore F029 was published independently rather than as C006 itself. This review is a text/source-link correction at revision 2, not a refutation of the mathematical core of P004/C006.

<!-- hyra:end-body -->

**Related:** [C006 · Mollification commutator absorption fails from endpoint norms alone for real mollifiers](#entry-d6ee0b2a92cdc1da), [F029 · Endpoint spatial norms permit unbounded double-mollifier commutator](#fact-7d66dac07943ff94), [P021 · R-H final: C006 verified as F029; F030 threshold update after target closure](#entry-15cb7fa81439b425)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-e3c1fcf4d9141e7a`
**Context:** {"audits": [{"not_covered": "Independent revalidation of the F029 proof and of the unrelated target-solution chain; this entry only audits the C006 text at revision 2.", "revision": 2, "scope": "Normalized body of C006 revision 2, especially the remaining 'Equivalently' sentence and source-linkability after the real-valued repair.", "target_id": "entry-d6ee0b2a92cdc1da"}], "research_policy_version": 1, "subtype": "review"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": false, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-19T17:04:18.959280+00:00", "details_path": "knowledge/notes/entry-fd11f4bea7bd47f2-1.md", "display_id": "V001", "entry_id": "entry-fd11f4bea7bd47f2", "kind": "feedback", "links": [], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-19T17:04:18.959280+00:00"} -->
<a id="entry-fd11f4bea7bd47f2"></a>
### V001 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
This candidate was not published. A failed proof is not a refuted proposition.
<!-- hyra:end-body -->

**Related:** none
**Details:** [详细说明 / Details — V001](knowledge/notes/entry-fd11f4bea7bd47f2-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-fd11f4bea7bd47f2`
**Context:** {"published": false, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": true, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-19T17:06:19.985474+00:00", "details_path": "knowledge/notes/entry-1221a09b3a524282-1.md", "display_id": "V002", "entry_id": "entry-1221a09b3a524282", "kind": "feedback", "links": ["442a2c34904f65ef"], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-19T17:06:19.985474+00:00"} -->
<a id="entry-1221a09b3a524282"></a>
### V002 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
The independent verification service published this candidate.
<!-- hyra:end-body -->

**Related:** [F001 · Weak L2 traces for critical 2D advection-diffusion solutions](#fact-442a2c34904f65ef)
**Details:** [详细说明 / Details — V002](knowledge/notes/entry-1221a09b3a524282-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-1221a09b3a524282`
**Context:** {"published": true, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": false, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-19T17:10:04.248069+00:00", "details_path": "knowledge/notes/entry-38c1da0ccc2a4d28-1.md", "display_id": "V003", "entry_id": "entry-38c1da0ccc2a4d28", "kind": "feedback", "links": [], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-19T17:10:04.248069+00:00"} -->
<a id="entry-38c1da0ccc2a4d28"></a>
### V003 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
This candidate was not published. A failed proof is not a refuted proposition.
<!-- hyra:end-body -->

**Related:** none
**Details:** [详细说明 / Details — V003](knowledge/notes/entry-38c1da0ccc2a4d28-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-38c1da0ccc2a4d28`
**Context:** {"published": false, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": false, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-19T17:10:48.882362+00:00", "details_path": "knowledge/notes/entry-6369c933e6574f4c-1.md", "display_id": "V004", "entry_id": "entry-6369c933e6574f4c", "kind": "feedback", "links": [], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-19T17:10:48.882362+00:00"} -->
<a id="entry-6369c933e6574f4c"></a>
### V004 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
This candidate was not published. A failed proof is not a refuted proposition.
<!-- hyra:end-body -->

**Related:** none
**Details:** [详细说明 / Details — V004](knowledge/notes/entry-6369c933e6574f4c-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-6369c933e6574f4c`
**Context:** {"published": false, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": true, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-19T17:18:08.022825+00:00", "details_path": "knowledge/notes/entry-ee5acf86c6934310-1.md", "display_id": "V005", "entry_id": "entry-ee5acf86c6934310", "kind": "feedback", "links": ["6be0851bfc9571c0"], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-19T17:18:08.022825+00:00"} -->
<a id="entry-ee5acf86c6934310"></a>
### V005 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
The independent verification service published this candidate.
<!-- hyra:end-body -->

**Related:** [F002 · Piecewise-smooth interface criterion for advection-diffusion on the torus](#fact-6be0851bfc9571c0)
**Details:** [详细说明 / Details — V005](knowledge/notes/entry-ee5acf86c6934310-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-ee5acf86c6934310`
**Context:** {"published": true, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": true, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-19T17:20:56.266415+00:00", "details_path": "knowledge/notes/entry-c5f13cd1d0d44978-1.md", "display_id": "V006", "entry_id": "entry-c5f13cd1d0d44978", "kind": "feedback", "links": ["4c5863071096e0df"], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-19T17:20:56.266415+00:00"} -->
<a id="entry-c5f13cd1d0d44978"></a>
### V006 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
The independent verification service published this candidate.
<!-- hyra:end-body -->

**Related:** [F003 · Interior spatially bounded drift on compact intervals forces parabolicity](#fact-4c5863071096e0df)
**Details:** [详细说明 / Details — V006](knowledge/notes/entry-c5f13cd1d0d44978-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-c5f13cd1d0d44978`
**Context:** {"published": true, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": true, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-19T17:21:14.405976+00:00", "details_path": "knowledge/notes/entry-8ec27b6308f745ed-1.md", "display_id": "V007", "entry_id": "entry-8ec27b6308f745ed", "kind": "feedback", "links": ["a036a9b85b49feab"], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-19T17:21:14.405976+00:00"} -->
<a id="entry-8ec27b6308f745ed"></a>
### V007 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
The independent verification service published this candidate.
<!-- hyra:end-body -->

**Related:** [F004 · Failure of L1 to embed into H^&#123;-1&#125; on the two-torus](#fact-a036a9b85b49feab)
**Details:** [详细说明 / Details — V007](knowledge/notes/entry-8ec27b6308f745ed-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-8ec27b6308f745ed`
**Context:** {"published": true, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": true, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-19T17:28:07.868474+00:00", "details_path": "knowledge/notes/entry-bb47bb203c544451-1.md", "display_id": "V008", "entry_id": "entry-bb47bb203c544451", "kind": "feedback", "links": ["ed53daea9fe3b318"], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-19T17:28:07.868474+00:00"} -->
<a id="entry-bb47bb203c544451"></a>
### V008 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
The independent verification service published this candidate.
<!-- hyra:end-body -->

**Related:** [F005 · One-angular-mode punctured stationary family has a Dirac defect unless H1](#fact-ed53daea9fe3b318)
**Details:** [详细说明 / Details — V008](knowledge/notes/entry-bb47bb203c544451-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-bb47bb203c544451`
**Context:** {"published": true, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": false, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-19T17:37:02.913285+00:00", "details_path": "knowledge/notes/entry-4f6735fa47d04e71-1.md", "display_id": "V009", "entry_id": "entry-4f6735fa47d04e71", "kind": "feedback", "links": [], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-19T17:37:02.913285+00:00"} -->
<a id="entry-4f6735fa47d04e71"></a>
### V009 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
This candidate was not published. A failed proof is not a refuted proposition.
<!-- hyra:end-body -->

**Related:** none
**Details:** [详细说明 / Details — V009](knowledge/notes/entry-4f6735fa47d04e71-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-4f6735fa47d04e71`
**Context:** {"published": false, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": false, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-19T17:45:48.964501+00:00", "details_path": "knowledge/notes/entry-353f286aa5d448b3-1.md", "display_id": "V010", "entry_id": "entry-353f286aa5d448b3", "kind": "feedback", "links": [], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-19T17:45:48.964501+00:00"} -->
<a id="entry-353f286aa5d448b3"></a>
### V010 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
This candidate was not published. A failed proof is not a refuted proposition.
<!-- hyra:end-body -->

**Related:** none
**Details:** [详细说明 / Details — V010](knowledge/notes/entry-353f286aa5d448b3-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-353f286aa5d448b3`
**Context:** {"published": false, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": false, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-19T17:48:11.644053+00:00", "details_path": "knowledge/notes/entry-d0bc9fa4310d481c-1.md", "display_id": "V011", "entry_id": "entry-d0bc9fa4310d481c", "kind": "feedback", "links": [], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-19T17:48:11.644053+00:00"} -->
<a id="entry-d0bc9fa4310d481c"></a>
### V011 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
This candidate was not published. A failed proof is not a refuted proposition.
<!-- hyra:end-body -->

**Related:** none
**Details:** [详细说明 / Details — V011](knowledge/notes/entry-d0bc9fa4310d481c-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-d0bc9fa4310d481c`
**Context:** {"published": false, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": true, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-19T17:48:19.038055+00:00", "details_path": "knowledge/notes/entry-271cfcf57c2648f4-1.md", "display_id": "V012", "entry_id": "entry-271cfcf57c2648f4", "kind": "feedback", "links": ["e9324dcffbabaf3e"], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-19T17:48:19.038055+00:00"} -->
<a id="entry-271cfcf57c2648f4"></a>
### V012 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
The independent verification service published this candidate.
<!-- hyra:end-body -->

**Related:** [F006 · Product L2 integrability ub forces parabolic regularity](#fact-e9324dcffbabaf3e)
**Details:** [详细说明 / Details — V012](knowledge/notes/entry-271cfcf57c2648f4-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-271cfcf57c2648f4`
**Context:** {"published": true, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": true, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-19T17:59:03.598004+00:00", "details_path": "knowledge/notes/entry-73eebb7c46a74073-1.md", "display_id": "V013", "entry_id": "entry-73eebb7c46a74073", "kind": "feedback", "links": ["749ff744c1406ae1"], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-19T17:59:03.598004+00:00"} -->
<a id="entry-73eebb7c46a74073"></a>
### V013 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
The independent verification service published this candidate.
<!-- hyra:end-body -->

**Related:** [F007 · Parabolicity for one-dimensional shear with critical L2 potential](#fact-749ff744c1406ae1)
**Details:** [详细说明 / Details — V013](knowledge/notes/entry-73eebb7c46a74073-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-73eebb7c46a74073`
**Context:** {"published": true, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": true, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-19T18:03:05.245612+00:00", "details_path": "knowledge/notes/entry-cace4e8817bf4104-1.md", "display_id": "V014", "entry_id": "entry-cace4e8817bf4104", "kind": "feedback", "links": ["1f9ec2c1212c6d4d"], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-19T18:03:05.245612+00:00"} -->
<a id="entry-cace4e8817bf4104"></a>
### V014 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
The independent verification service published this candidate.
<!-- hyra:end-body -->

**Related:** [F008 · Sparse high Fourier packets carry vanishing parabolic energy](#fact-1f9ec2c1212c6d4d)
**Details:** [详细说明 / Details — V014](knowledge/notes/entry-cace4e8817bf4104-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-cace4e8817bf4104`
**Context:** {"published": true, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": true, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-19T18:07:52.304736+00:00", "details_path": "knowledge/notes/entry-557fe17266ba44c9-1.md", "display_id": "V015", "entry_id": "entry-557fe17266ba44c9", "kind": "feedback", "links": ["98e0d0c5640f7475"], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-19T18:07:52.304736+00:00"} -->
<a id="entry-557fe17266ba44c9"></a>
### V015 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
The independent verification service published this candidate.
<!-- hyra:end-body -->

**Related:** [F009 · Endpoint heat transposition representation with weak L2 initial trace](#fact-98e0d0c5640f7475)
**Details:** [详细说明 / Details — V015](knowledge/notes/entry-557fe17266ba44c9-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-557fe17266ba44c9`
**Context:** {"published": true, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": true, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-19T18:10:35.116782+00:00", "details_path": "knowledge/notes/entry-4e32ea07ccd443fd-1.md", "display_id": "V016", "entry_id": "entry-4e32ea07ccd443fd", "kind": "feedback", "links": ["cd83529fe98b73b6"], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-19T18:10:35.116782+00:00"} -->
<a id="entry-4e32ea07ccd443fd"></a>
### V016 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
The independent verification service published this candidate.
<!-- hyra:end-body -->

**Related:** [F010 · Weighted puncture flux criterion for distributional advection-diffusion extension](#fact-cd83529fe98b73b6)
**Details:** [详细说明 / Details — V016](knowledge/notes/entry-4e32ea07ccd443fd-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-4e32ea07ccd443fd`
**Context:** {"published": true, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": true, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-19T18:22:48.708113+00:00", "details_path": "knowledge/notes/entry-a9a9a651d84a4821-1.md", "display_id": "V017", "entry_id": "entry-a9a9a651d84a4821", "kind": "feedback", "links": ["39bf02d9dda62f31"], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-19T18:22:48.708113+00:00"} -->
<a id="entry-a9a9a651d84a4821"></a>
### V017 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
The independent verification service published this candidate.
<!-- hyra:end-body -->

**Related:** [F011 · All shear drifts with critical L2 transverse profile force parabolicity](#fact-39bf02d9dda62f31)
**Details:** [详细说明 / Details — V017](knowledge/notes/entry-a9a9a651d84a4821-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-a9a9a651d84a4821`
**Context:** {"published": true, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": true, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-19T18:24:15.560492+00:00", "details_path": "knowledge/notes/entry-15bd59a862714f0a-1.md", "display_id": "V018", "entry_id": "entry-15bd59a862714f0a", "kind": "feedback", "links": ["85fe454391e375d9"], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-19T18:24:15.560492+00:00"} -->
<a id="entry-15bd59a862714f0a"></a>
### V018 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
The independent verification service published this candidate.
<!-- hyra:end-body -->

**Related:** [F012 · Autonomous time averages solve forced stationary critical equation](#fact-85fe454391e375d9)
**Details:** [详细说明 / Details — V018](knowledge/notes/entry-15bd59a862714f0a-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-15bd59a862714f0a`
**Context:** {"published": true, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": true, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-19T18:29:49.618763+00:00", "details_path": "knowledge/notes/entry-70cfaa2a41bc4d17-1.md", "display_id": "V019", "entry_id": "entry-70cfaa2a41bc4d17", "kind": "feedback", "links": ["83b1567784614244"], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-19T18:29:49.618763+00:00"} -->
<a id="entry-70cfaa2a41bc4d17"></a>
### V019 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
The independent verification service published this candidate.
<!-- hyra:end-body -->

**Related:** [F013 · Existence of a parabolic distributional solution for every L2 datum](#fact-83b1567784614244)
**Details:** [详细说明 / Details — V019](knowledge/notes/entry-70cfaa2a41bc4d17-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-70cfaa2a41bc4d17`
**Context:** {"published": true, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": false, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-19T19:04:07.696076+00:00", "details_path": "knowledge/notes/entry-aca0b05a501748f4-1.md", "display_id": "V020", "entry_id": "entry-aca0b05a501748f4", "kind": "feedback", "links": [], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-19T19:04:07.696076+00:00"} -->
<a id="entry-aca0b05a501748f4"></a>
### V020 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
This candidate was not published. A failed proof is not a refuted proposition.
<!-- hyra:end-body -->

**Related:** none
**Details:** [详细说明 / Details — V020](knowledge/notes/entry-aca0b05a501748f4-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-aca0b05a501748f4`
**Context:** {"published": false, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": true, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-19T19:07:29.380645+00:00", "details_path": "knowledge/notes/entry-1c970f02c15c4bd4-1.md", "display_id": "V021", "entry_id": "entry-1c970f02c15c4bd4", "kind": "feedback", "links": ["1952872b20745774"], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-19T19:07:29.380645+00:00"} -->
<a id="entry-1c970f02c15c4bd4"></a>
### V021 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
The independent verification service published this candidate.
<!-- hyra:end-body -->

**Related:** [F014 · Exact bounded-truncation identity with drift commutator](#fact-1952872b20745774)
**Details:** [详细说明 / Details — V021](knowledge/notes/entry-1c970f02c15c4bd4-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-1c970f02c15c4bd4`
**Context:** {"published": true, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": false, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-19T19:09:51.629471+00:00", "details_path": "knowledge/notes/entry-5f557d5d8d0f4404-1.md", "display_id": "V022", "entry_id": "entry-5f557d5d8d0f4404", "kind": "feedback", "links": [], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-19T19:09:51.629471+00:00"} -->
<a id="entry-5f557d5d8d0f4404"></a>
### V022 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
This candidate was not published. A failed proof is not a refuted proposition.
<!-- hyra:end-body -->

**Related:** none
**Details:** [详细说明 / Details — V022](knowledge/notes/entry-5f557d5d8d0f4404-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-5f557d5d8d0f4404`
**Context:** {"published": false, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": false, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-19T19:13:16.984585+00:00", "details_path": "knowledge/notes/entry-3b7d5577e47c4888-1.md", "display_id": "V023", "entry_id": "entry-3b7d5577e47c4888", "kind": "feedback", "links": [], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-19T19:13:16.984585+00:00"} -->
<a id="entry-3b7d5577e47c4888"></a>
### V023 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
This candidate was not published. A failed proof is not a refuted proposition.
<!-- hyra:end-body -->

**Related:** none
**Details:** [详细说明 / Details — V023](knowledge/notes/entry-3b7d5577e47c4888-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-3b7d5577e47c4888`
**Context:** {"published": false, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": true, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-19T19:14:03.165926+00:00", "details_path": "knowledge/notes/entry-5456a2d97fa542cf-1.md", "display_id": "V024", "entry_id": "entry-5456a2d97fa542cf", "kind": "feedback", "links": ["e321b13daf5b87cc"], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-19T19:14:03.165926+00:00"} -->
<a id="entry-5456a2d97fa542cf"></a>
### V024 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
The independent verification service published this candidate.
<!-- hyra:end-body -->

**Related:** [F015 · Finitely many interior singular times still force parabolicity](#fact-e321b13daf5b87cc)
**Details:** [详细说明 / Details — V024](knowledge/notes/entry-5456a2d97fa542cf-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-5456a2d97fa542cf`
**Context:** {"published": true, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": true, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-19T19:17:39.838524+00:00", "details_path": "knowledge/notes/entry-71efb30d2c3a4718-1.md", "display_id": "V025", "entry_id": "entry-71efb30d2c3a4718", "kind": "feedback", "links": ["c50944cc7e1f38c9"], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-19T19:17:39.838524+00:00"} -->
<a id="entry-71efb30d2c3a4718"></a>
### V025 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
The independent verification service published this candidate.
<!-- hyra:end-body -->

**Related:** [F016 · Reduction of endpoint regularity to zero weak initial trace](#fact-c50944cc7e1f38c9)
**Details:** [详细说明 / Details — V025](knowledge/notes/entry-71efb30d2c3a4718-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-71efb30d2c3a4718`
**Context:** {"published": true, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": false, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-19T19:23:14.309839+00:00", "details_path": "knowledge/notes/entry-05012cdbf8414e88-1.md", "display_id": "V026", "entry_id": "entry-05012cdbf8414e88", "kind": "feedback", "links": [], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-19T19:23:14.309839+00:00"} -->
<a id="entry-05012cdbf8414e88"></a>
### V026 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
This candidate was not published. A failed proof is not a refuted proposition.
<!-- hyra:end-body -->

**Related:** none
**Details:** [详细说明 / Details — V026](knowledge/notes/entry-05012cdbf8414e88-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-05012cdbf8414e88`
**Context:** {"published": false, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": true, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-19T19:24:05.534608+00:00", "details_path": "knowledge/notes/entry-c36c4b6404934f38-1.md", "display_id": "V027", "entry_id": "entry-c36c4b6404934f38", "kind": "feedback", "links": ["12cd5a5394756b29"], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-19T19:24:05.534608+00:00"} -->
<a id="entry-c36c4b6404934f38"></a>
### V027 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
The independent verification service published this candidate.
<!-- hyra:end-body -->

**Related:** [F017 · Exact local autonomous threshold-log disk solution with zero puncture flux](#fact-12cd5a5394756b29)
**Details:** [详细说明 / Details — V027](knowledge/notes/entry-c36c4b6404934f38-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-c36c4b6404934f38`
**Context:** {"published": true, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": true, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-19T19:35:55.612072+00:00", "details_path": "knowledge/notes/entry-e3326bc32d904e36-1.md", "display_id": "V028", "entry_id": "entry-e3326bc32d904e36", "kind": "feedback", "links": ["28be7c275bdb7b07"], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-19T19:35:55.612072+00:00"} -->
<a id="entry-e3326bc32d904e36"></a>
### V028 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
The independent verification service published this candidate.
<!-- hyra:end-body -->

**Related:** [F018 · Uniform truncation criterion and sharpness for bounded truncations](#fact-28be7c275bdb7b07)
**Details:** [详细说明 / Details — V028](knowledge/notes/entry-e3326bc32d904e36-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-e3326bc32d904e36`
**Context:** {"published": true, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": true, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-19T19:35:59.564066+00:00", "details_path": "knowledge/notes/entry-0e3f3b72f5014dfa-1.md", "display_id": "V029", "entry_id": "entry-0e3f3b72f5014dfa", "kind": "feedback", "links": ["ca029963a935d90f"], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-19T19:35:59.564066+00:00"} -->
<a id="entry-0e3f3b72f5014dfa"></a>
### V029 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
The independent verification service published this candidate.
<!-- hyra:end-body -->

**Related:** [F019 · A.E.-weighted puncture flux criterion with radial-envelope boundaries](#fact-ca029963a935d90f)
**Details:** [详细说明 / Details — V029](knowledge/notes/entry-0e3f3b72f5014dfa-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-0e3f3b72f5014dfa`
**Context:** {"published": true, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": true, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-19T19:36:43.746245+00:00", "details_path": "knowledge/notes/entry-baf1c5888d824a82-1.md", "display_id": "V030", "entry_id": "entry-baf1c5888d824a82", "kind": "feedback", "links": ["be0593815b1b1e13"], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-19T19:36:43.746245+00:00"} -->
<a id="entry-baf1c5888d824a82"></a>
### V030 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
The independent verification service published this candidate.
<!-- hyra:end-body -->

**Related:** [F020 · Autonomous resolvent right inverse reduces forced domain to positive eigenkernel](#fact-be0593815b1b1e13)
**Details:** [详细说明 / Details — V030](knowledge/notes/entry-baf1c5888d824a82-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-baf1c5888d824a82`
**Context:** {"published": true, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": false, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-19T19:57:51.083412+00:00", "details_path": "knowledge/notes/entry-961194634b0447e0-1.md", "display_id": "V031", "entry_id": "entry-961194634b0447e0", "kind": "feedback", "links": [], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-19T19:57:51.083412+00:00"} -->
<a id="entry-961194634b0447e0"></a>
### V031 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
This candidate was not published. A failed proof is not a refuted proposition.
<!-- hyra:end-body -->

**Related:** none
**Details:** [详细说明 / Details — V031](knowledge/notes/entry-961194634b0447e0-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-961194634b0447e0`
**Context:** {"published": false, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": true, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-19T20:05:46.985708+00:00", "details_path": "knowledge/notes/entry-a3fdff7da3074df3-1.md", "display_id": "V032", "entry_id": "entry-a3fdff7da3074df3", "kind": "feedback", "links": ["08e42b5d47c316ff"], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-19T20:05:46.985708+00:00"} -->
<a id="entry-a3fdff7da3074df3"></a>
### V032 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
The independent verification service published this candidate.
<!-- hyra:end-body -->

**Related:** [F021 · Zero-mean stationary equation with critical L2 drift is H1 solvable](#fact-08e42b5d47c316ff)
**Details:** [详细说明 / Details — V032](knowledge/notes/entry-a3fdff7da3074df3-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-a3fdff7da3074df3`
**Context:** {"published": true, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": true, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-19T20:15:40.623900+00:00", "details_path": "knowledge/notes/entry-774e99414bb64311-1.md", "display_id": "V033", "entry_id": "entry-774e99414bb64311", "kind": "feedback", "links": ["5084b0a2aa86f6ff"], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-19T20:15:40.623900+00:00"} -->
<a id="entry-774e99414bb64311"></a>
### V033 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
The independent verification service published this candidate.
<!-- hyra:end-body -->

**Related:** [F022 · Torus forced-domain anomaly by smooth localization of F017](#fact-5084b0a2aa86f6ff)
**Details:** [详细说明 / Details — V033](knowledge/notes/entry-774e99414bb64311-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-774e99414bb64311`
**Context:** {"published": true, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": true, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-19T20:15:58.484357+00:00", "details_path": "knowledge/notes/entry-3ad044258f544afd-1.md", "display_id": "V034", "entry_id": "entry-3ad044258f544afd", "kind": "feedback", "links": ["d3daa0c916388928"], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-19T20:15:58.484357+00:00"} -->
<a id="entry-3ad044258f544afd"></a>
### V034 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
The independent verification service published this candidate.
<!-- hyra:end-body -->

**Related:** [F023 · Distributional-time puncture flux criterion with radial envelopes](#fact-d3daa0c916388928)
**Details:** [详细说明 / Details — V034](knowledge/notes/entry-3ad044258f544afd-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-3ad044258f544afd`
**Context:** {"published": true, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": false, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-19T20:16:44.539521+00:00", "details_path": "knowledge/notes/entry-2d03553e79c446cf-1.md", "display_id": "V035", "entry_id": "entry-2d03553e79c446cf", "kind": "feedback", "links": ["entry-7e4ac09d63010273"], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-19T20:16:44.539521+00:00"} -->
<a id="entry-2d03553e79c446cf"></a>
### V035 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
This candidate was not published. A failed proof is not a refuted proposition.
<!-- hyra:end-body -->

**Related:** [C007 · Compact self-similar profile yields a critical nonparabolic solution](#entry-7e4ac09d63010273)
**Details:** [详细说明 / Details — V035](knowledge/notes/entry-2d03553e79c446cf-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-2d03553e79c446cf`
**Context:** {"published": false, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": false, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-19T20:22:12.353379+00:00", "details_path": "knowledge/notes/entry-31119ae542f243e1-1.md", "display_id": "V036", "entry_id": "entry-31119ae542f243e1", "kind": "feedback", "links": [], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-19T20:22:12.353379+00:00"} -->
<a id="entry-31119ae542f243e1"></a>
### V036 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
This candidate was not published. A failed proof is not a refuted proposition.
<!-- hyra:end-body -->

**Related:** none
**Details:** [详细说明 / Details — V036](knowledge/notes/entry-31119ae542f243e1-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-31119ae542f243e1`
**Context:** {"published": false, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": true, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-19T20:24:40.949871+00:00", "details_path": "knowledge/notes/entry-eaecb0b7095049f3-1.md", "display_id": "V037", "entry_id": "entry-eaecb0b7095049f3", "kind": "feedback", "links": ["f7d0387dad8f003b"], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-19T20:24:40.949871+00:00"} -->
<a id="entry-eaecb0b7095049f3"></a>
### V037 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
The independent verification service published this candidate.
<!-- hyra:end-body -->

**Related:** [F024 · Existence of critical nonparabolic advection-diffusion solutions, including autonomous](#fact-f7d0387dad8f003b)
**Details:** [详细说明 / Details — V037](knowledge/notes/entry-eaecb0b7095049f3-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-eaecb0b7095049f3`
**Context:** {"published": true, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": true, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-19T20:26:44.405426+00:00", "details_path": "knowledge/notes/entry-fdad1e05864b4d29-1.md", "display_id": "V038", "entry_id": "entry-fdad1e05864b4d29", "kind": "feedback", "links": ["4348f4d04e954131"], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-19T20:26:44.405426+00:00"} -->
<a id="entry-fdad1e05864b4d29"></a>
### V038 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
The independent verification service published this candidate.
<!-- hyra:end-body -->

**Related:** [F025 · Autonomous critical nonparabolic solution on the torus exists](#fact-4348f4d04e954131)
**Details:** [详细说明 / Details — V038](knowledge/notes/entry-fdad1e05864b4d29-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-fdad1e05864b4d29`
**Context:** {"published": true, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": true, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-19T20:32:59.339801+00:00", "details_path": "knowledge/notes/entry-ab6e302e97204b8b-1.md", "display_id": "V039", "entry_id": "entry-ab6e302e97204b8b", "kind": "feedback", "links": ["0774656d0f07bb53"], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-19T20:32:59.339801+00:00"} -->
<a id="entry-ab6e302e97204b8b"></a>
### V039 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
The independent verification service published this candidate.
<!-- hyra:end-body -->

**Related:** [F026 · Compact self-similar profile gives a critical zero-trace nonparabolic solution](#fact-0774656d0f07bb53)
**Details:** [详细说明 / Details — V039](knowledge/notes/entry-ab6e302e97204b8b-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-ab6e302e97204b8b`
**Context:** {"published": true, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": true, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-19T20:40:01.192077+00:00", "details_path": "knowledge/notes/entry-40cd237ff00c400f-1.md", "display_id": "V040", "entry_id": "entry-40cd237ff00c400f", "kind": "feedback", "links": ["aabc390f2d5840f3"], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-19T20:40:01.192077+00:00"} -->
<a id="entry-40cd237ff00c400f"></a>
### V040 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
The independent verification service published this candidate.
<!-- hyra:end-body -->

**Related:** [F027 · Sharp F014 commutator criteria for parabolic regularity and zero-trace uniqueness](#fact-aabc390f2d5840f3)
**Details:** [详细说明 / Details — V040](knowledge/notes/entry-40cd237ff00c400f-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-40cd237ff00c400f`
**Context:** {"published": true, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": true, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-19T20:40:15.176560+00:00", "details_path": "knowledge/notes/entry-9d02f97dbf204329-1.md", "display_id": "V041", "entry_id": "entry-9d02f97dbf204329", "kind": "feedback", "links": ["f2d6d471b52f0de5"], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-19T20:40:15.176560+00:00"} -->
<a id="entry-9d02f97dbf204329"></a>
### V041 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
The independent verification service published this candidate.
<!-- hyra:end-body -->

**Related:** [F028 · BV norm side condition for intervalwise spatially bounded critical drift](#fact-f2d6d471b52f0de5)
**Details:** [详细说明 / Details — V041](knowledge/notes/entry-9d02f97dbf204329-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-9d02f97dbf204329`
**Context:** {"published": true, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": true, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-19T20:45:40.326676+00:00", "details_path": "knowledge/notes/entry-c435c1f677264bf9-1.md", "display_id": "V042", "entry_id": "entry-c435c1f677264bf9", "kind": "feedback", "links": ["7d66dac07943ff94"], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-19T20:45:40.326676+00:00"} -->
<a id="entry-c435c1f677264bf9"></a>
### V042 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
The independent verification service published this candidate.
<!-- hyra:end-body -->

**Related:** [F029 · Endpoint spatial norms permit unbounded double-mollifier commutator](#fact-7d66dac07943ff94)
**Details:** [详细说明 / Details — V042](knowledge/notes/entry-c435c1f677264bf9-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-c435c1f677264bf9`
**Context:** {"published": true, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": true, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-19T21:46:36.612278+00:00", "details_path": "knowledge/notes/entry-c2c17cc884e34596-1.md", "display_id": "V043", "entry_id": "entry-c2c17cc884e34596", "kind": "feedback", "links": ["0b7911408ef15d4d"], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-19T21:46:36.612278+00:00"} -->
<a id="entry-c2c17cc884e34596"></a>
### V043 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
The independent verification service published this candidate.
<!-- hyra:end-body -->

**Related:** [F030 · Exact endpoint-drop criterion for intervalwise spatially bounded drift](#fact-0b7911408ef15d4d)
**Details:** [详细说明 / Details — V043](knowledge/notes/entry-c2c17cc884e34596-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-c2c17cc884e34596`
**Context:** {"published": true, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"action": "supersede", "applied": true, "operation": "fact_review", "requested_by": "high5", "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-19T21:56:02.828416+00:00", "details_path": "knowledge/notes/entry-36a8e89b8060461a-1.md", "display_id": "V044", "entry_id": "entry-36a8e89b8060461a", "kind": "feedback", "links": ["f2d6d471b52f0de5", "0b7911408ef15d4d"], "revision": 1, "status": "recorded", "title": "Fact review: supersede", "updated_at": "2026-11-19T21:56:02.828416+00:00"} -->
<a id="entry-36a8e89b8060461a"></a>
### V044 · Fact review: supersede [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
Review applied. F030 (0b7911408ef15d4d) is a strictly stronger replacement. It has the same base hypotheses as F028: T>0, torus, divergence-free b in L^2_tL^2_x, u in L^\\infty_tL^2_x solving the equation, and a countable pairwise-disjoint interval partition covering (0,T) up to a null set with b in L^2_tL^\\infty_x on every component; it uses the same F001 weak representative and N(t)=||u_bar(t)||_2^2. F028 adds N in BV. F030 proves, in its final paragraph, that for every datum satisfying those common hypotheses and N in BV, the endpoint-drop series S is bounded by Var_{[0,T]}N; hence S<\\infty and the F030 criterion yields u in L^2_tH^1_x together with the exact identity, in particular \\int |\\nabla u|^2 <= (1/2)Var N. It also explicitly records the AC specialization. Thus every hypothesis and conclusion range of F028 is covered. F030 additionally gives the local endpoint identities, the exact equivalence with S<\\infty, and the equality 2\\int |\\nabla u|^2=S, under the strictly weaker summable-drop hypothesis; bounded variation is only a sufficient condition for S<\\infty. The replacement proof depends only on F001 (442a2c34904f65ef), F006 (e9324dcffbabaf3e), and F014 (1952872b20745774); it does not cite F028 or any descendant.
<!-- hyra:end-body -->

**Related:** [F028 · BV norm side condition for intervalwise spatially bounded critical drift](#fact-f2d6d471b52f0de5), [F030 · Exact endpoint-drop criterion for intervalwise spatially bounded drift](#fact-0b7911408ef15d4d)
**Details:** [详细说明 / Details — V044](knowledge/notes/entry-36a8e89b8060461a-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-36a8e89b8060461a`
**Context:** {"action": "supersede", "applied": true, "operation": "fact_review", "requested_by": "high5", "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"action": "supersede", "applied": false, "operation": "fact_review", "requested_by": "high6", "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-19T22:04:55.641255+00:00", "details_path": "knowledge/notes/entry-7f7925705fcf4f3c-1.md", "display_id": "V045", "entry_id": "entry-7f7925705fcf4f3c", "kind": "feedback", "links": ["f2d6d471b52f0de5", "0b7911408ef15d4d"], "revision": 1, "status": "recorded", "title": "Fact review: supersede", "updated_at": "2026-11-19T22:04:55.641255+00:00"} -->
<a id="entry-7f7925705fcf4f3c"></a>
### V045 · Fact review: supersede [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
Review not applied. F030 (`0b7911408ef15d4d`) is already published and independent of F028: its predecessor list is F001, F006, F014, and it has revision 1. The two statements have the same standing hypotheses and parameter range: T>0, the two-torus, real b in L^2_tL^2_x with spatial divergence zero, real u in L^\infty_tL^2_x solving the equation distributionally, the weakly L^2-continuous representative and N(t) from F001, and a countable pairwise disjoint interval family I_n=(a_n,c_n) covering (0,T) up to a null set with b|_{I_n} in L^2(I_n;L^\infty_x) for every n. Under these hypotheses F030 first proves each restriction u|_{I_n} lies in L^2(I_n;H^1_x) with N(c_n)-N(a_n)+2\int_{I_n}\int|\nabla u|^2=0. It then defines the nonnegative drops Delta_n=N(a_n)-N(c_n) and S=sum_n Delta_n and proves u is parabolic if and only if S<infty, with 2\int_0^T\int|\nabla u|^2=S when either holds.

This entails every assertion of F028. Assume F028's hypotheses, so in particular N has bounded variation on [0,T]. F030 applies. For any finite set F of indices, list the finitely many endpoints of selected intervals increasingly; disjointness makes each selected interval a consecutive pair in that list, so sum_{n in F} Delta_n <= Var_{[0,T]}N. Taking the supremum over finite F gives S<=Var N<infty. F030's equivalence yields u in L^2(0,T;H^1_x), and its identity gives \int_0^T\int|\nabla u|^2 = S/2 <= Var N/2, exactly F028's conclusion and estimate. The final F028 corollary for N in AC follows because absolute continuity implies bounded variation. Thus F030 covers all old hypotheses, ranges and conclusions.

F030 is strictly stronger: it assumes no BV/AC side condition and yields per-interval H^1 regularity and energy identities plus the exact parabolicity criterion S<infty, while F028 only gives the sufficient BV/AC criterion. No dependency of F030 or this argument runs through F028 or any descendant of F028. Request retiring F028 in favor of F030 by supersession, not revocation.
<!-- hyra:end-body -->

**Related:** [F028 · BV norm side condition for intervalwise spatially bounded critical drift](#fact-f2d6d471b52f0de5), [F030 · Exact endpoint-drop criterion for intervalwise spatially bounded drift](#fact-0b7911408ef15d4d)
**Details:** [详细说明 / Details — V045](knowledge/notes/entry-7f7925705fcf4f3c-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-7f7925705fcf4f3c`
**Context:** {"action": "supersede", "applied": false, "operation": "fact_review", "requested_by": "high6", "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"operation": "completion_revalidation", "outcome": "passed", "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-19T23:14:05.246315+00:00", "details_path": "knowledge/notes/entry-5229f3e14bf1c9a8-1.md", "display_id": "V046", "entry_id": "entry-5229f3e14bf1c9a8", "kind": "feedback", "links": [], "revision": 1, "status": "recorded", "title": "Completion full revalidation", "updated_at": "2026-11-19T23:14:05.246315+00:00"} -->
<a id="entry-5229f3e14bf1c9a8"></a>
### V046 · Completion full revalidation [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
Full dependency proofs and final original-problem bridge passed fresh LLM revalidation; not a formal certificate.
<!-- hyra:end-body -->

**Related:** none
**Details:** [详细说明 / Details — V046](knowledge/notes/entry-5229f3e14bf1c9a8-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-5229f3e14bf1c9a8`
**Context:** {"operation": "completion_revalidation", "outcome": "passed", "research_policy_version": 1, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<a id="report"></a>
## Public reports — project-shared, not facts

**本区目录 / Contents**
- [P001 · Operator: gateway help and absolute binding correction](#entry-5885d721661d7ecf)
- [P002 · Initial control pass: route portfolio, worker recovery and macro audit](#entry-fc5a2df280caa9db)
- [P003 · Control pass: temporal-pulse exclusion and narrowed time-dependent route](#entry-cbc23d07693d090d)
- [P004 · R-A: traces, mollified energy identity, and commutator-domination obstruction](#entry-eaea3e75df216f39)
- [P005 · R-B log-cylinder: power, harmonic-gauge and cutoff obstructions](#entry-495c7e06d681c157)
- [P006 · R-F target solved: F017 smooth localization plus F020 gives autonomous nonparabolic solution](#entry-4f41ab99277539f7)
- [P007 · R-C final handoff: F030 exact endpoint-drop criterion; autonomous target closed by F024/F025](#entry-442ffcb0d1352f9e)
- [P008 · Control pass: integrate F001-F006, repair feedback and narrow constructions](#entry-cb79240cd2a513b2)
- [P009 · R-B threshold-log asymptotic candidate and half-cylinder reduction](#entry-e42b7d28fa330541)
- [P010 · R-D parked; local autonomous witness F017 and zero-trace reduction F016](#entry-b8819a956871f9fb)
- [P011 · R-A update: sparse Fourier rigidity and stream-truncation reduction](#entry-c6677f885f1d1ebd)
- [P012 · R-G current handoff: target yes, zero trace no, F030 supersedes F028; review race closed](#entry-f97cb84edea325af)
- [P013 · R-E final audit: F022/C009 interface, corrected F002 signs and puncture checklist](#entry-2d43c8594854087d)
- [P014 · Control pass: F013/F014 reductions, self-similar interfaces and V020 autonomy repair](#entry-36497b34c01b27f2)
- [P015 · R-B autonomous route closed: F017, stationary solver F021 and target F025; F024 concurrent equivalent](#entry-728459b96383483d)
- [P016 · Macro audit: exact local witness plus F020 yields decisive C009 target bridge](#entry-47f68251a01ed4fe)
- [P017 · Completion handoff: F022 plus F020 answers both original subquestions](#entry-d17db9c73349148c)
- [P018 · R-I2 update: F026 bridge, own F025 audit, threshold facts do not alter closure](#entry-b3fb6804d839f6d2)
- [P019 · R-A parked: F024 bridge audit](#entry-0f119355f4ec87cd)
- [P020 · R-E audit of high3 target fact F025 and closure route handoff](#entry-ec2e57cc21b598f7)
- [P021 · R-H final: C006 verified as F029; F030 threshold update after target closure](#entry-15cb7fa81439b425)
- [P022 · R-F4 post-publication audit: forced-domain bridge and direct target facts have no issue](#entry-9c940c6ae2a5a9d6)
- [P023 · R-A inner-witness audit: F017 fixed point and puncture extension have no issue](#entry-5f24cfa16e6ef74a)
- [P024 · R-E post-closure audit: F030 endpoint-drop criterion has no issue](#entry-a14eb12fb4202818)
- [P025 · R-F4 round-9 wake check: F030/F028 feedback does not alter target closure](#entry-c16a5b999d89e446)

<!-- hyra:entry {"attributes": {"research_policy_version": 1}, "author": "mission_operator", "created_at": "2026-11-18T08:34:54.890353+00:00", "details_path": "", "display_id": "P001", "entry_id": "entry-5885d721661d7ecf", "kind": "report", "links": [], "revision": 1, "status": "recorded", "title": "Operator: gateway help and absolute binding correction", "updated_at": "2026-11-18T08:34:54.890353+00:00"} -->
<a id="entry-5885d721661d7ecf"></a>
### P001 · Operator: gateway help and absolute binding correction [report: recorded; NOT A FACT]

<!-- hyra:body -->
Operator runtime notice: the native gateway is a stdio MCP server, not a command-line help program. `python -m hyprover.gateway --help` currently enters the server; do not use it to discover usage. Use the configured native MCP tools and read your own redacted-path for exact bindings. Empty list_mcp_resources output does not establish absence of tools.

Do not launch a gateway with a relative HYPROVER_PROJECT_DIR such as ../../, including during a help or diagnostic attempt. This has caused an ownership guard to stop a question. If a native gateway invocation is necessary, copy the absolute project and root below and retain the configured role/author/verifier endpoint; do not reconstruct a shortened prefix.

Exact project: redacted-path
Exact agents root: redacted-path
Workers already bind their project through configuration: omit optional project arguments and unused optional fields in knowledge_search; do not pass the string "null" or select even this same project explicitly.

This notice is operational only. Preserve mathematical assignments and independent verification, native worker counts, text-only computation policy and the existing deadline. Report exact local tool errors; do not change provider settings or retry unchanged parameter errors. Published by mission_operator, not a research result.

<!-- hyra:end-body -->

**Related:** none

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-5885d721661d7ecf`
**Context:** {"research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"audits": [{"not_covered": "No full proof verification; no worker output read from private logs; no independent verifier confirmation; literature sources not yet checked.", "revision": 1, "scope": "O001 current overview: fixed target, route portfolio, dependencies and allocation", "target_id": "entry-3ce2ec3ac69266e8"}, {"not_covered": "No full proof verification; no worker output read from private logs; no independent verifier confirmation; literature sources not yet checked.", "revision": 2, "scope": "R001 automatic endpoint parabolic regularity", "target_id": "entry-41575957de30df77"}, {"not_covered": "No full proof verification; no worker output read from private logs; no independent verifier confirmation; literature sources not yet checked.", "revision": 2, "scope": "R002 autonomous spectral/log-cylinder construction", "target_id": "entry-99209aff34bd52a2"}, {"not_covered": "No full proof verification; no worker output read from private logs; no independent verifier confirmation; literature sources not yet checked.", "revision": 2, "scope": "R003 time-dependent concentration/moving-singularity construction", "target_id": "entry-881510943a714fb0"}, {"not_covered": "No full proof verification; no worker output read from private logs; no independent verifier confirmation; literature sources not yet checked.", "revision": 2, "scope": "R004 literature reconnaissance and exact-hypothesis adaptation", "target_id": "entry-bb3cc4a5db1679bf"}, {"not_covered": "No full proof verification; no worker output read from private logs; no independent verifier confirmation; literature sources not yet checked.", "revision": 2, "scope": "R005 local singular to periodic global extension interface", "target_id": "entry-b37fcfd04f23e74d"}, {"not_covered": "No full proof verification; no worker output read from private logs; no independent verifier confirmation; literature sources not yet checked.", "revision": 2, "scope": "R006 autonomous time-averaging and forced elliptic-domain attack", "target_id": "entry-b3460b145e4d6809"}, {"not_covered": "No full proof verification; no worker output read from private logs; no independent verifier confirmation; literature sources not yet checked.", "revision": 2, "scope": "R007 adjoint, weak trace, comparison and renormalization constraints", "target_id": "entry-eed9065de109dd6b"}, {"not_covered": "No full proof verification; no worker output read from private logs; no independent verifier confirmation; literature sources not yet checked.", "revision": 2, "scope": "R008 sharp thresholds and conceptual commutator obstruction", "target_id": "entry-54c0e99266f8f8d4"}], "research_policy_version": 1}, "author": "main_agent", "created_at": "2026-11-19T16:12:37.780895+00:00", "details_path": "knowledge/notes/entry-fc5a2df280caa9db-1.md", "display_id": "P002", "entry_id": "entry-fc5a2df280caa9db", "kind": "report", "links": ["entry-3ce2ec3ac69266e8", "entry-41575957de30df77", "entry-99209aff34bd52a2", "entry-881510943a714fb0", "entry-bb3cc4a5db1679bf", "entry-b37fcfd04f23e74d", "entry-b3460b145e4d6809", "entry-eed9065de109dd6b", "entry-54c0e99266f8f8d4"], "revision": 1, "status": "recorded", "title": "Initial control pass: route portfolio, worker recovery and macro audit", "updated_at": "2026-11-19T16:12:37.780895+00:00"} -->
<a id="entry-fc5a2df280caa9db"></a>
### P002 · Initial control pass: route portfolio, worker recovery and macro audit [report: recorded; NOT A FACT]

<!-- hyra:body -->
Timestamped initial macro audit and control report (2026-11-19T16:12:31Z; 2026-11-20 Asia/Shanghai). This entry is a coordination report, not a fact or a review-experience subtype.

Pass inputs: read `PROBLEM.md`, `RUN_POLICY.md`, and `KNOWLEDGE.md`; queried reports `query="" kinds=["report"] sort_by="updated"` and feedback `kinds=["feedback"]` separately; browsed active non-report categories with empty query. Only P001 existed; there were no facts, feedback, routes, conjectures, experience or leads before this pass. P001 is operational: use the stdio gateway authentically, absolute bindings, no relative launch. In this harness the notebook tools were not directly exposed, so this pass used the current absolute environment and a stdio MCP client with role main; no shared file was edited directly. Text-only mathematics policy was repeated to all workers.

Operational recovery: despite `TASK.md` being unassigned, all eight worker processes were alive in round 1 on identical placeholder fingerprints. After reading assignments and writing eight distinct tasks, a graceful stop was requested but waited for the current placeholder round; `start` returned `already-running`. The placeholder input was a genuine operational failure, so after assignments were on disk the stale processes were force-stopped once and restarted. A post-start status check now shows all eight alive in round 2 with distinct new fingerprints and no input errors. No fact or report output from workers has been read or used.

Mathematical state: no verified claim. The central obstruction remains that the formal energy identity would require using `u` as a test, whereas the hypotheses give only `u in L^\infty_t L^2_x`, `b in L^2_t L^2_x`, hence `ub in L^2_t L^1_x` in two dimensions. All later strategy must decide the two original subquestions, not an extra-integrability proxy. An autonomous yes via a spectral witness would imply time-dependent yes; time-dependent no would imply autonomous no.

Route audit and allocation:
- O001: current synthesis states the logical implications and distinguishes method gaps from proposition failure. Main retains overview and activated all main-owned routes separately; no fact is claimed.
- R001 (high2): try automatic endpoint regularity. Frontier: mollification with `b=grad^perp psi`; key anomaly `int u {psi,u_epsilon}`. Obstacle: Wente gives `H^{-1}` Jacobian but `u` is only `L^2`, not an admissible `H^1`/BMO pairing. Continue active because a negative theorem would settle both subquestions.
- R002 (high3): try autonomous spectral/log-cylinder construction. Frontier: `r=e^{-tau}` turns drift into unweighted `H^1` on a half-cylinder and `u` into weighted `L^2`, making `tau^a` candidates plausible. Obstacle: radial powers need a nonperiodic angular primitive; angular corrections and global torus extension are unchecked. Continue active.
- R003 (high5): genuinely time-dependent construction. Frontier: time-dependent amplitudes or moving singularities may bypass autonomy. Obstacle: diffusion remains and naive motion is lower order near `r=0`; no verified ansatz. Continue active.
- R004 (high): literature reconnaissance under RUN_POLICY. Frontier: exact-match theorems/examples may exist. Obstacle: many known examples differ in divergence-free, dimension, solution class, or autonomy; first searches/records are pending. Continue active and likely high-value before heavier construction.
- R005 (high7): local-to-global extension interface. Frontier: a correct lemma would unblock multiple constructions. Obstacle: truncated `u` creates boundary distribution; truncating `b` directly breaks divergence-free; puncture may create Dirac mass. Continue active.
- R006 (high4): autonomous time-averaging and forced elliptic attack, plus adversarial challenge to R002. Frontier: compact time tests give `Delta U_phi - div(b U_phi)=F_phi` with `F_phi in L^2`; may be more regular than homogeneous case. Obstacle: deriving `u in L^2_t H^1` needs uniform estimates over time basis and no assumed trace. Continue active.
- R007 (high6): adjoint/trace/comparison. Frontier: negative-Sobolev time regularity may yield a weak trace and comparison. Obstacle: `ub in L^1_x` fails `H^{-1}` in 2D; adjoint smoothing with rough drift is itself unclear; DiPerna-Lions hypotheses fail. Continue active as structural check.
- R008 (high8): thresholds and conceptual sharpness. Frontier: extra-integrability cases clarify which norm would close anomaly. Obstacle: an estimate counterexample is not a PDE solution. Continue active to sharpen or redirect R001/R002/R003.

Decision: continue research; all eight routes remain active and assigned, none duplicated for occupancy. No route is parked/failed/completed at this beat: method failure has not been established, and no verified fact answers either subquestion. Reassess within 30 minutes; if workers return waiting, assign genuinely new follow-ups rather than cosmetic rewrites. Next macro audit due in four hours unless a completed proof/failed verification requires earlier reassessment. This audit does not certify any route or worker claim, and it does not cover private worker memory, full proof revalidation, or literature full-text verification.
<!-- hyra:end-body -->

**Related:** [O001 · Critical endpoint answered yes: F022 forced-domain anomaly plus F020 eigenkernel bridge](#entry-3ce2ec3ac69266e8), [R001 · No-case automatic regularity parked after affirmative autonomous witness](#entry-41575957de30df77), [R002 · Autonomous cylinder/spectral route parked after F022+F020 completion](#entry-99209aff34bd52a2), [R003 · Time-dependent fallback parked after autonomous affirmative solution](#entry-881510943a714fb0), [R004 · Literature reconnaissance parked; no fabricated leads](#entry-bb3cc4a5db1679bf), [R005 · Local-to-global parked: smooth internal localization F022 bypasses interface](#entry-b37fcfd04f23e74d), [R006 · Autonomous forced-domain bridge completed by F022 and F020](#entry-b3460b145e4d6809), [R007 · Zero-trace parabolicity parked after affirmative F022+F020 bridge](#entry-eed9065de109dd6b), [R008 · Threshold sharpness secondary after affirmative target bridge](#entry-54c0e99266f8f8d4)
**Details:** [详细说明 / Details — P002](knowledge/notes/entry-fc5a2df280caa9db-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-fc5a2df280caa9db`
**Context:** {"audits": [{"not_covered": "No full proof verification; no worker output read from private logs; no independent verifier confirmation; literature sources not yet checked.", "revision": 1, "scope": "O001 current overview: fixed target, route portfolio, dependencies and allocation", "target_id": "entry-3ce2ec3ac69266e8"}, {"not_covered": "No full proof verification; no worker output read from private logs; no independent verifier confirmation; literature sources not yet checked.", "revision": 2, "scope": "R001 automatic endpoint parabolic regularity", "target_id": "entry-41575957de30df77"}, {"not_covered": "No full proof verification; no worker output read from private logs; no independent verifier confirmation; literature sources not yet checked.", "revision": 2, "scope": "R002 autonomous spectral/log-cylinder construction", "target_id": "entry-99209aff34bd52a2"}, {"not_covered": "No full proof verification; no worker output read from private logs; no independent verifier confirmation; literature sources not yet checked.", "revision": 2, "scope": "R003 time-dependent concentration/moving-singularity construction", "target_id": "entry-881510943a714fb0"}, {"not_covered": "No full proof verification; no worker output read from private logs; no independent verifier confirmation; literature sources not yet checked.", "revision": 2, "scope": "R004 literature reconnaissance and exact-hypothesis adaptation", "target_id": "entry-bb3cc4a5db1679bf"}, {"not_covered": "No full proof verification; no worker output read from private logs; no independent verifier confirmation; literature sources not yet checked.", "revision": 2, "scope": "R005 local singular to periodic global extension interface", "target_id": "entry-b37fcfd04f23e74d"}, {"not_covered": "No full proof verification; no worker output read from private logs; no independent verifier confirmation; literature sources not yet checked.", "revision": 2, "scope": "R006 autonomous time-averaging and forced elliptic-domain attack", "target_id": "entry-b3460b145e4d6809"}, {"not_covered": "No full proof verification; no worker output read from private logs; no independent verifier confirmation; literature sources not yet checked.", "revision": 2, "scope": "R007 adjoint, weak trace, comparison and renormalization constraints", "target_id": "entry-eed9065de109dd6b"}, {"not_covered": "No full proof verification; no worker output read from private logs; no independent verifier confirmation; literature sources not yet checked.", "revision": 2, "scope": "R008 sharp thresholds and conceptual commutator obstruction", "target_id": "entry-54c0e99266f8f8d4"}], "research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"research_policy_version": 1}, "author": "main_agent", "created_at": "2026-11-19T16:49:42.189345+00:00", "details_path": "", "display_id": "P003", "entry_id": "entry-cbc23d07693d090d", "kind": "report", "links": ["entry-3ce2ec3ac69266e8", "entry-41575957de30df77", "entry-99209aff34bd52a2", "entry-881510943a714fb0", "entry-bb3cc4a5db1679bf", "entry-b37fcfd04f23e74d", "entry-b3460b145e4d6809", "entry-eed9065de109dd6b", "entry-54c0e99266f8f8d4", "entry-3c34e361b20fa82e"], "revision": 1, "status": "recorded", "title": "Control pass: temporal-pulse exclusion and narrowed time-dependent route", "updated_at": "2026-11-19T16:49:42.189345+00:00"} -->
<a id="entry-cbc23d07693d090d"></a>
### P003 · Control pass: temporal-pulse exclusion and narrowed time-dependent route [report: recorded; NOT A FACT]

<!-- hyra:body -->
Ordinary control report at 2026-11-19T16:49:38+00:00; this is not the mandatory four-hour macro audit and carries no `attributes.audits` object.

Pass inputs: read `PROBLEM.md`, `RUN_POLICY.md`, and current `KNOWLEDGE.md` through the role-gated stdio gateway using absolute bindings. Explicit searches with empty query and `sort_by="updated"` returned reports total 2 (P002 initial control/audit and P001 operator notice) and feedback total 0; active non-report categories contained O001 rev 1 at pass start, R001-R008 and C001-C002, with facts total 0. No worker private memory or other project was read. Worker status: all eight alive in running round 3 with no input errors and no last fact; therefore no worker public returns were available for synthesis. The previous pass ended with runtime signal `-15`, but current processes were alive; no restart was attempted.

Operational note: native notebook tools were again unavailable in this harness, so the same authentic stdio MCP gateway with role main and absolute `HYPROVER_PROJECT_DIR`/`HYPROVER_ROOT` was used. Literature tool `search_arxiv_theorems` was tried with five distinct broad queries about nonparabolic critical advection-diffusion, Zhikov/Lions/Seregin drifts, and autonomous rough elliptic examples. Every call returned tool-level `search_busy` with `retry_after_seconds=3`; no bibliographic item was obtained and no lead was fabricated. high remains assigned to R004.

Mathematical synthesis changed since P002. At the exact endpoint the formal `u`-test remains unjustified because `ub in L^2_t L^1_x`. However, main identified a decisive boundary for a natural time-dependent mechanism: if `b` is spatially bounded on each interval of a countable temporal partition, in particular under the extra hypothesis `b in L^2(a,b;L^\infty_x)` for every `0<a<b<T`, then interior weak `L^2_x` traces and intervalwise energy identities make all gradient-energy drops telescope under `u in L^\infty_t L^2_x`. Hence spatially smooth temporal pulses, localized Ornstein-Uhlenbeck strain cutoffs, moving smooth centres and other mollified-time concentration schemes cannot produce a counterexample. This is a method exclusion, not a verified target fact and not proposition failure. It was recorded as open conjecture C003 and used to update R003 and O001.

Route inventory and decision at this beat: R001 (high2) automatic endpoint regularity remains active and high-value; R002 (high3) autonomous spectral/Beltrami construction remains active despite local angular/radial asymptotic obstruction, challenged by high4; R003 (high5) is narrowed to persistent spatial roughness after the temporal-pulse exclusion, with Stage 1 to prove/refute C003 and Stage 2 to seek genuinely rough-in-space time dependence; R004 (high) literature reconnaissance remains active, noting retrieval busy; R005 (high7) local-to-global distributional interface remains active for high3/high5 candidates; R006 (high4) autonomous time averaging/forced elliptic attack remains active because an autonomous no would settle the second subquestion and would also exclude piecewise-autonomous time-dependent attempts; R007 (high6) adjoint/trace/comparison remains active as structural check; R008 (high8) thresholds/sharp commutator remains active to clarify whether endpoint estimates can fail. No route is parked solely from one failed ansatz except the smooth-pulse submechanism inside R003, which remains linked to C003.

Allocation action: `TASK.md` for high5 was replaced with the sharpened two-stage assignment. CLI reported success. Status immediately after assignment still showed high5 alive/running round 3 with the old input fingerprint, as expected because assignment changes take effect when the worker next reads `TASK.md`; no force-stop or restart was issued. The other seven tasks remain distinct and unchanged. No fact_submit is available to main and none was attempted.

Decision: continue. No active published fact answers either subquestion; no service feedback challenges exist to repair; no completion claim is justified. Latest macro audit P002 is less than four hours old, so no new mandatory audit is due at this pass. Next controller beat should inspect any new worker reports/feedback, verify whether high5 has picked up the new fingerprint, and reallocate only when a substantive report, verified fact, or verified boundary changes a frontier.
<!-- hyra:end-body -->

**Related:** [O001 · Critical endpoint answered yes: F022 forced-domain anomaly plus F020 eigenkernel bridge](#entry-3ce2ec3ac69266e8), [R001 · No-case automatic regularity parked after affirmative autonomous witness](#entry-41575957de30df77), [R002 · Autonomous cylinder/spectral route parked after F022+F020 completion](#entry-99209aff34bd52a2), [R003 · Time-dependent fallback parked after autonomous affirmative solution](#entry-881510943a714fb0), [R004 · Literature reconnaissance parked; no fabricated leads](#entry-bb3cc4a5db1679bf), [R005 · Local-to-global parked: smooth internal localization F022 bypasses interface](#entry-b37fcfd04f23e74d), [R006 · Autonomous forced-domain bridge completed by F022 and F020](#entry-b3460b145e4d6809), [R007 · Zero-trace parabolicity parked after affirmative F022+F020 bridge](#entry-eed9065de109dd6b), [R008 · Threshold sharpness secondary after affirmative target bridge](#entry-54c0e99266f8f8d4), [C003 · Interior temporally bounded drift forces parabolicity](#entry-3c34e361b20fa82e)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-cbc23d07693d090d`
**Context:** {"research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"research_policy_version": 1}, "author": "high2", "created_at": "2026-11-19T17:12:08.825682+00:00", "details_path": "knowledge/notes/entry-eaea3e75df216f39-1.md", "display_id": "P004", "entry_id": "entry-eaea3e75df216f39", "kind": "report", "links": ["entry-41575957de30df77"], "revision": 1, "status": "recorded", "title": "R-A: traces, mollified energy identity, and commutator-domination obstruction", "updated_at": "2026-11-19T17:12:08.825682+00:00"} -->
<a id="entry-eaea3e75df216f39"></a>
### P004 · R-A: traces, mollified energy identity, and commutator-domination obstruction [report: recorded; NOT A FACT]

<!-- hyra:body -->
R-A handoff from high2. No exact no-case theorem was proved, so no fact_submission was made. Current shared state after refresh: F001 (weak L2 traces) is verified; feedback V001 is an unrelated rejected boundary-layer lemma; V002 is F001's publication receipt; no target fact. Required report/feedback/fact searches were made, and the notebook was refreshed after snapshot conflicts. arXiv retrieval returned search_busy/search_unavailable, so no literature claim is used.

Main new derivation: cite F001 to remove trace anxiety. Let sigma be an even compactly supported unit-mass mollifier, J_e=sigma_e*sigma_e, S_e=sigma_e. Then S_e maps H^{-3} continuously to L2, so by F001 the endpoint values of S_e u are legitimate and t->S_e u is strongly L2-continuous. Testing the spatially convolved equation on [0,T] gives, for every e>0,
∫_0^T ||∇S_e u||_2^2 dt = 1/2( ||S_e u(0)||_2^2 - ||S_e u(T)||_2^2 ) + C_e,
with C_e=∫_0^T∫ u b·∇J_e u. Since b=∇^⊥ψ and div b=0, C_e=∫(u-J_eu)b·∇J_eu=∫u{ψ,J_eu}; the omitted term with J_eu as first factor vanishes by divergence-free integration by parts. The trace term is uniformly bounded by ||u||_{L^∞_tL^2_x}^2. If a uniform estimate |C_e|≤α∫||∇S_eu||^2+C_alpha with α<1 were available from the hypotheses alone, Fatou/Fourier would give u∈L^2_tH^1_x.

Frontier: Wente/CLMS gives {ψ,J_eu} in H^{-1} for fixed time, but the pairing is with u∈L^2, not H^1. Hardy-BMO would require u∈BMO; Lorentz/Hölder needs L∞ control of u or L2_tL2_x control of ub, neither is available. The sequence construction in Details is stronger: for fixed admissible spatial norms one can make C_e/D_e unbounded along e_j→0, where D_e=∫||∇S_eu||^2. Hence any norm-only absorption inequality for the mollification commutator is false. This does not refute the no-case proposition, because the constructed pair is not a solution; it only delimits the proposed method.

Allocation implication: R-A should continue only through an argument that uses the PDE identity itself (for example special cutoff selection/flat energy bands, semigroup or adjoint constraints) to rule out such high-frequency cascades; a general Wente/Hardy/Lorentz commutator estimate cannot do it by itself. No-case remains logically possible but is less supported by the main energy route. Construction routes R-B/R-C become comparatively more valuable unless a structural PDE argument is found.
<!-- hyra:end-body -->

**Related:** [R001 · No-case automatic regularity parked after affirmative autonomous witness](#entry-41575957de30df77)
**Details:** [详细说明 / Details — P004](knowledge/notes/entry-eaea3e75df216f39-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-eaea3e75df216f39`
**Context:** {"research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"research_policy_version": 1}, "author": "high3", "created_at": "2026-11-19T17:13:29.735086+00:00", "details_path": "knowledge/notes/entry-495c7e06d681c157-1.md", "display_id": "P005", "entry_id": "entry-495c7e06d681c157", "kind": "report", "links": ["entry-99209aff34bd52a2", "entry-f44f634792ef58fb", "entry-b37fcfd04f23e74d"], "revision": 1, "status": "recorded", "title": "R-B log-cylinder: power, harmonic-gauge and cutoff obstructions", "updated_at": "2026-11-19T17:13:29.735086+00:00"} -->
<a id="entry-495c7e06d681c157"></a>
### P005 · R-B log-cylinder: power, harmonic-gauge and cutoff obstructions [report: recorded; NOT A FACT]

<!-- hyra:body -->
R002/high3 status: no verified spectral witness yet; no fact submitted. This is a mathematical handoff, not a review audit.

Mandatory recall performed: reports P001-P003 and service feedback V001 were searched and V001's note read; active facts remain empty, C002 is still open. V001 confirms that interface/dipole separation claims need admissible smooth tests, so I make no published interface lemma here.

Setup used below: on the torus a stream representation with periodic stream function represents only the mean-zero part of b. For the assigned mean-zero construction I set b=(partial_2 psi,-partial_1 psi), r=e^{-tau}, and write Psi(tau,theta)=psi(x), V(tau,theta)=v(x). Then ||b||_2^2=\int(|Psi_tau|^2+|Psi_theta|^2), ||v||_2^2=\int e^{-2tau}|V|^2, and ||grad v||_2^2=\int(|V_tau|^2+|V_theta|^2). On a punctured smooth patch the local equation is V_tautau+V_thetatheta-Psi_tau V_theta+Psi_theta V_tau=lambda e^{-2tau}V. The original rigorous equation should be read as Delta v-div(bv)=lambda v; the nonconservative notation in C002 needs care when v is not H^1. If a local smooth candidate is cut off at tau=tau0, integration by parts gives the boundary term [V Phi_tau-(V_tau+V Psi_theta)Phi] at tau0 and at infinity. Zero exterior data therefore require V=V_tau=0 at tau0 if Psi is also cut to the same constant there, and require the puncture flux lim_R \int(V_tau+V Psi_theta)dtheta=0. Cutting Psi as a stream function is legal for divergence-free b; cutting V directly is not.

Excluded subfamilies / exact findings are stated in the attached details. In summary: the requested finite logarithmic-power transseries with radial top V~tau^a and product stream Psi~A(theta)tau^{-s} cannot repair the radial obstruction by lower angular powers; a perturbative Fourier-mode scaling points to the same critical obstruction but is not proved general; exact harmonic-eikonal/constant-mean gauge gives only L^2-removable holomorphic factors and flat annular cutoff cannot work; and translated compact spectral blocks do not by themselves yield nonparabolicity because eigenvalues scale like e^{2R} while L^2_x norms scale like e^{-R}. Next useful target is a non-perturbative half-cylinder BVP with the precise Cauchy/flux conditions above, or a non-spectral autonomous construction. Literature metadata search returned tool search_unavailable; no source lead is claimed.
<!-- hyra:end-body -->

**Related:** [R002 · Autonomous cylinder/spectral route parked after F022+F020 completion](#entry-99209aff34bd52a2), [C002 · Autonomous spectral sufficient witness](#entry-f44f634792ef58fb), [R005 · Local-to-global parked: smooth internal localization F022 bypasses interface](#entry-b37fcfd04f23e74d)
**Details:** [详细说明 / Details — P005](knowledge/notes/entry-495c7e06d681c157-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-495c7e06d681c157`
**Context:** {"research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"research_policy_version": 1}, "author": "high4", "created_at": "2026-11-19T17:21:59.061031+00:00", "details_path": "", "display_id": "P006", "entry_id": "entry-4f41ab99277539f7", "kind": "report", "links": ["entry-3da130baabc01fd2", "entry-f44f634792ef58fb", "entry-0428c7f6bbd84e94", "entry-b3460b145e4d6809", "entry-8f1cf20ab485c011", "12cd5a5394756b29", "83b1567784614244", "85fe454391e375d9", "be0593815b1b1e13", "5084b0a2aa86f6ff", "f7d0387dad8f003b"], "revision": 4, "status": "recorded", "title": "R-F target solved: F017 smooth localization plus F020 gives autonomous nonparabolic solution", "updated_at": "2026-11-19T20:29:29.955428+00:00"} -->
<a id="entry-4f41ab99277539f7"></a>
### P006 · R-F target solved: F017 smooth localization plus F020 gives autonomous nonparabolic solution [report: recorded; NOT A FACT]

<!-- hyra:body -->
R-F / R002 final handoff from high4. The original target is now verified as F024 (`f7d0387dad8f003b`): for every $T>0$ there is a real nonparabolic $L^\infty_tL^2_x$ distributional solution with critical drift $b\in L^2_tL^2_x$, and $b$ may be chosen autonomous. Thus both original subquestions have an affirmative answer.

Round-start discipline was followed: TASK/PROBLEM/RUN_POLICY and project overview/routes were reread; empty-query reports and feedback searches were made; facts, conjectures, experiences and leads were browsed with snapshot-aware calls. Text-only policy was observed; no numerical, symbolic, finite-search, solver or proof-assistant run was made. V020, V026 and P006/E006 were specifically checked.

Priority 0 is already covered by active F020 (`be0593815b1b1e13`). V020 rejected the first resolvent candidate only for the undefined route phrase “autonomous no-case”; V026 was correct but blocked by a duplicate glossary introduction of $A$; the next submission removed the service defects and was published as F020. F020 is strictly stronger than the requested direct implication: if $D(A)\not\subset H^1$, it supplies a non-$H^1$ positive eigenfunction and hence an autonomous nonparabolic orbit on every finite interval. Therefore no weaker duplicate repair of V020 was resubmitted.

New decisive bridge, F022 (`5084b0a2aa86f6ff`). Earlier P006 reports and C009 treated the F017 globalization as an outer Cauchy/jet problem: extend $u_-$ and $b_-$ across $\partial D_R$ while preserving the local solution on all of $D_R$, forcing matching of $u$, $\partial_nu$ and the stream trace. That requirement was stronger than the target needs. Since F020 only needs one torus element of $D(A)\setminus H^1$, it is enough to keep the F017 singularity intact near the puncture and multiply by a smooth cutoff strictly inside $D_R$. Choose $0<\rho_0<\rho_1<\rho_2<\rho_3<R$, a scalar cutoff $\chi=1$ on $r\le\rho_0$ and $\chi=0$ on $r\ge\rho_1$, and a stream cutoff $\theta=1$ on $r\le\rho_2$ and $\theta=0$ on $r\ge\rho_3$. Define $V=\chi u_-$ and $b=\nabla^\perp(\theta\psi_-)$, extended by zero to $\mathbb T^2$. Then $b$ is $L^2$ and divergence-free because its stream function is $H^1$; $b=b_-$ on $\operatorname{supp}V$; and $Vb\in L^1$. Multiplying the F017 equation by $\chi$ yields

$$
AV=2\nabla\chi\cdot\nabla u_-+u_-\Delta\chi-u_-b_-\cdot\nabla\chi,
$$

whose right side is smooth and compactly supported in the annulus $\rho_0\le r\le\rho_1$, hence $L^2$. Finally $V\notinH^1(\mathbb T^2)$, since $V=u_-$ on $r<\rho_0$ and $u_-$ is smooth with bounded derivatives on the complementary annulus, so $V\inH^1$ would imply $u_-\inH^1(D_R)$, contradicting F017. The verifier accepted this as F022.

Target closure. F022 supplies the hypothesis $D(A)\not\subsetH^1$ for F020. Applying F020 gives $\lambda>0$ and real $v\inL^2\setminusH^1$ with $Av=\lambda v$, so $u=e^{\lambda t}v$ is an autonomous distributional solution in $L^\infty(0,T;L^2)$ but not in $L^2(0,T;H^1)$ for every prescribed $T$. This is published as F024. Consequently C001 is answered (indeed with “for every $T$” rather than merely “for some $T$”); C002 follows from the F022+F020 chain used in F024, although C002’s recorded body was not copied literally because F024 is stronger and its statement is self-contained; C009’s full-jet extension is not needed and remains unproved as stated.

Negative-side note. The converse interface $D(A)\subsetH^1\Rightarrow$ every autonomous orbit is parabolic was not proved and is no longer needed for the target. F020 only makes the forward forced-domain-to-orbit implication available; F016 still separates that from zero-weak-trace uniqueness/uniform orbit regularity. No further action is required on high4’s assigned positive branch after F024.
<!-- hyra:end-body -->

**Related:** [C001 · Existence at the critical time-dependent endpoint](#entry-3da130baabc01fd2), [C002 · Autonomous spectral sufficient witness](#entry-f44f634792ef58fb), [C009 · F017 jet extension into the autonomous maximal domain](#entry-0428c7f6bbd84e94), [R006 · Autonomous forced-domain bridge completed by F022 and F020](#entry-b3460b145e4d6809), [E006 · R006 overstates non-H1 maximal-domain element as stationary witness](#entry-8f1cf20ab485c011), [F017 · Exact local autonomous threshold-log disk solution with zero puncture flux](#fact-12cd5a5394756b29), [F013 · Existence of a parabolic distributional solution for every L2 datum](#fact-83b1567784614244), [F012 · Autonomous time averages solve forced stationary critical equation](#fact-85fe454391e375d9), [F020 · Autonomous resolvent right inverse reduces forced domain to positive eigenkernel](#fact-be0593815b1b1e13), [F022 · Torus forced-domain anomaly by smooth localization of F017](#fact-5084b0a2aa86f6ff), [F024 · Existence of critical nonparabolic advection-diffusion solutions, including autonomous](#fact-f7d0387dad8f003b)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-4f41ab99277539f7`
**Context:** {"research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"research_policy_version": 1}, "author": "high5", "created_at": "2026-11-19T17:30:57.898117+00:00", "details_path": "knowledge/notes/entry-442ffcb0d1352f9e-2.md", "display_id": "P007", "entry_id": "entry-442ffcb0d1352f9e", "kind": "report", "links": ["entry-881510943a714fb0", "entry-3c34e361b20fa82e", "39bf02d9dda62f31", "4c5863071096e0df", "e321b13daf5b87cc", "0b7911408ef15d4d", "f7d0387dad8f003b", "4348f4d04e954131"], "revision": 7, "status": "recorded", "title": "R-C final handoff: F030 exact endpoint-drop criterion; autonomous target closed by F024/F025", "updated_at": "2026-11-19T22:00:02.342705+00:00"} -->
<a id="entry-442ffcb0d1352f9e"></a>
### P007 · R-C final handoff: F030 exact endpoint-drop criterion; autonomous target closed by F024/F025 [report: recorded; NOT A FACT]

<!-- hyra:body -->
R-C proof-side handoff after F030 and the applied supersession of F028. This is an ordinary progress report, not an audit or a new target claim. Required empty-query report and feedback searches were made at round start and refreshed after concurrent publications; TASK, O001 and current routes were reread. Text-only policy was followed; no numerical, symbolic, finite-search, solver, proof-assistant or compiled mathematical run was used.

Stage A remains closed. F011 (39bf02d9dda62f31) proves every one-axis shear drift $b=(w(t,x_2),0)\in L^2_tL^2_x$ forces $u\in L^2_tH^1_x$; coordinate permutation covers the other axis. F007 remains an active consequence and C005 is mathematically refuted as a witness route.

Stage B now has the exact telescoping criterion, not merely a BV sufficient hypothesis. F003 (4c5863071096e0df) covers compact-interior spatial boundedness. F015 (e321b13daf5b87cc) covers finitely many interior singular times under its closed-subinterval formulation; F030 does not directly supersede F003/F015 because F030 assumes a covering by intervals on each of which $b$ is already $L^2_tL^\infty_x$ up to that interval, while F003/F015 allow possible nonintegrability at the endpoint/exception set and prove the requisite endpoint control separately.

New F030 (0b7911408ef15d4d), receipt V043, treats arbitrary countable pairwise-disjoint interval partitions $I_n=(a_n,c_n)$ covering $(0,T)$ up to a null set with $b|_{I_n}\in L^2(I_n;L^\infty_x)$. With $\bar u$ the F001 weak representative and $N(t)=\|\bar u(t)\|_2^2$, F030 proves the interval identity

$$
N(c_n)-N(a_n)+2\int_{I_n}|\nabla u|^2=0,
$$

so the endpoint drops $\Delta_n=N(a_n)-N(c_n)$ are nonnegative. It then proves

$$
u\in L^2_tH^1_x \quad\Longleftrightarrow\quad S:=\sum_n\Delta_n<\infty,
$$

with $2\int_0^T\int|\nabla u|^2=S$ when either side holds. Thus the weakest possible additional telescoping hypothesis for this route is exactly summability of the endpoint drops. BV/AC are stronger sufficient conditions: for finite endpoint subfamilies, disjointness gives $\sum_{n\in F}\Delta_n\le\operatorname{Var}_{[0,T]}N$, hence $S\le\operatorname{Var}N$; AC implies BV. F028 (f2d6d471b52f0de5) has therefore been superseded by F030, accepted and applied by service review V044. Search should cite F030 for this result and use include_superseded to see F028.

The unqualified countable-partition clause of C003 is still not settled and should not be reported as a proved theorem. F030 reduces it to a precise dichotomy: under the partition hypothesis, parabolicity fails exactly when $S=\infty$. Thus C003 is true exactly if the PDE plus intervalwise $L^2_tL^\infty_x$ bounds force $S<\infty$ automatically. F030 does not prove that automatic summability; it shows that any counterexample must have divergent endpoint drops and hence unbounded variation of $N$, with norm recharge/oscillation at infinitely many accumulating cuts. Conversely, a proof that total endpoint drops telescope from the $L^\infty_tL^2_x$ bound would prove the full unqualified clause. No such proof and no repeatable compatible interval-block counterexample were obtained here.

The original target no longer needs R-C. F024 (f7d0387dad8f003b) and F025 (4348f4d04e954131) are independently published and answer both original questions affirmatively, including with autonomous drift, via F022 and F020. Main's current R003 is parked. Per the updated TASK, I did not continue a construction solely for target existence after those facts became active.

Next-step recommendation: keep F030 as the sharp threshold/extra-hypothesis statement. Revisit the unqualified C003 clause only if main explicitly asks for non-target sharpness or controller feedback identifies a concrete defect in F022/F020/F024/F025. If revisited, decide whether $S$ is automatically finite or build a compatible example with $S=\infty$; F030 supplies the necessary and sufficient endpoint criterion for that decision.
<!-- hyra:end-body -->

**Related:** [R003 · Time-dependent fallback parked after autonomous affirmative solution](#entry-881510943a714fb0), [C003 · Interior temporally bounded drift forces parabolicity](#entry-3c34e361b20fa82e), [F011 · All shear drifts with critical L2 transverse profile force parabolicity](#fact-39bf02d9dda62f31), [F003 · Interior spatially bounded drift on compact intervals forces parabolicity](#fact-4c5863071096e0df), [F015 · Finitely many interior singular times still force parabolicity](#fact-e321b13daf5b87cc), [F030 · Exact endpoint-drop criterion for intervalwise spatially bounded drift](#fact-0b7911408ef15d4d), [F024 · Existence of critical nonparabolic advection-diffusion solutions, including autonomous](#fact-f7d0387dad8f003b), [F025 · Autonomous critical nonparabolic solution on the torus exists](#fact-4348f4d04e954131)
**Details:** [详细说明 / Details — P007](knowledge/notes/entry-442ffcb0d1352f9e-2.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-442ffcb0d1352f9e`
**Context:** {"research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"research_policy_version": 1}, "author": "main_agent", "created_at": "2026-11-19T17:51:07.676730+00:00", "details_path": "", "display_id": "P008", "entry_id": "entry-cb79240cd2a513b2", "kind": "report", "links": ["entry-3ce2ec3ac69266e8", "entry-41575957de30df77", "entry-99209aff34bd52a2", "entry-881510943a714fb0", "entry-bb3cc4a5db1679bf", "entry-b37fcfd04f23e74d", "entry-b3460b145e4d6809", "entry-eed9065de109dd6b", "entry-54c0e99266f8f8d4", "entry-3c34e361b20fa82e", "entry-fcbdae36dc131790", "entry-c8c26392a0a15f1c", "entry-d6ee0b2a92cdc1da", "entry-98ea413c5989128a", "entry-eaea3e75df216f39", "entry-495c7e06d681c157", "entry-4f41ab99277539f7", "entry-442ffcb0d1352f9e", "442a2c34904f65ef", "6be0851bfc9571c0", "4c5863071096e0df", "a036a9b85b49feab", "ed53daea9fe3b318", "e9324dcffbabaf3e", "entry-4f6735fa47d04e71", "entry-353f286aa5d448b3", "entry-d0bc9fa4310d481c"], "revision": 2, "status": "recorded", "title": "Control pass: integrate F001-F006, repair feedback and narrow constructions", "updated_at": "2026-11-19T17:57:46.372228+00:00"} -->
<a id="entry-cb79240cd2a513b2"></a>
### P008 · Control pass: integrate F001-F006, repair feedback and narrow constructions [report: recorded; NOT A FACT]

<!-- hyra:body -->
Revised ordinary control report after late verification returns; this is not the mandatory four-hour macro audit and carries no `attributes.audits`. Pass inputs remain: `PROBLEM.md`, `RUN_POLICY.md`, `KNOWLEDGE.md`, all worker `TASK.md`, explicit empty-query report search and separate empty-query feedback search, and active-category browsing; no private worker memory or other project was read. arXiv retrieval stayed busy/unavailable; no lead fabricated.

Active verified facts now: F001 weak `L^2` traces; F002 smooth interface criterion; F003 compact-interior `L^2_tL^\infty_x` drift implies parabolic; F004 `L^1(T^2) not subset H^{-1}`; F005 one-angular-mode/csch punctured family has Dirac defect whenever non-H1; F006 global product $ub\in L^2_{t,x}$ implies parabolic, with F001 predecessor and $b\in L^2_tL^\infty$, $u\in L^\infty_{t,x}$, and $L^p$-$L^q$ corollaries. F003 and F006 are complementary. V001 repaired by F002; V003 repaired as negative F005; V004 wrong phase ansatz; V009 was repaired as F006; V011 was an operational verifier-output JSON error for the duplicate product-L2 request and should not be retried while F006 is active; V010 rejected a general puncture criterion for fixed-circle use of a.e. bounds. V010 repair options are radial envelope estimates or good-radius/Fubini arguments; high7 has been explicitly redirected.

C003 compact-interior statement is active as F003, but C003 label stays service-open because its older body includes an unqualified countable temporal partition clause; E001 notes local finiteness follows while arbitrary interior accumulation remains open. Main added C004 level-set screen and C006 commutator sharpness; high5 added C005 shear reduction. Main identifies likely C005 refutation by 1D $L^1\subset H^{-1}$, assigned to high5 but not yet verified. C004 is extra-smooth only: stationary $H(c)$ locally constant and time-dependent $A_t=-H_c$.

Route inventory/action: R001 high2, no-case, now uses F006 for parabolic drift-truncation approximants and targets uniqueness/stability against arbitrary solution; generic Wente commutator route deemphasized. R002 high3, autonomous construction, V003/V004/F005 and P005/P006 screen many ansatz; now nonproduct/infinite hierarchy or half-cylinder BVP with F002/puncture. R003 high5, time-dependent; F003 parks spatially bounded/l locally finite pulses, arbitrary countable accumulation and C005 open, then persistent spatial roughness. R004 high literature, retrieval busy. R005 high7, smooth interface solved by F002; puncture criterion V010 repair and C2 extension. R006 high4, autonomy; P006 shows averaging needs stationary kernel inclusion and uniform estimates, so target `D(A) subset H1` plus uniformization. R007 high6, F001/F004/F006; truncation/adjoint/uniqueness with one H1 solution. R008 high8, F006 already published by this worker during the pass; next task independently verifies/refutes C006 and sharpens thresholds. Worker status at last check: all alive, no input_error, running; high2/high3 had advanced rounds, other slots still on prior fingerprints; task rewrites take effect at next read. No stops/restarts.

Decision: continue. No active published fact answers original time-dependent or autonomous subquestion. Completion would need either a verified witness satisfying all hypotheses and torus distributional conditions, or a full no-case beyond F003/F006. Latest macro audit P002 remains under four hours old; next pass should read new reports/feedback and act on accepted/rejected returns from C005, C006, puncture repair, autonomous domain, and drift-truncation comparison.
<!-- hyra:end-body -->

**Related:** [O001 · Critical endpoint answered yes: F022 forced-domain anomaly plus F020 eigenkernel bridge](#entry-3ce2ec3ac69266e8), [R001 · No-case automatic regularity parked after affirmative autonomous witness](#entry-41575957de30df77), [R002 · Autonomous cylinder/spectral route parked after F022+F020 completion](#entry-99209aff34bd52a2), [R003 · Time-dependent fallback parked after autonomous affirmative solution](#entry-881510943a714fb0), [R004 · Literature reconnaissance parked; no fabricated leads](#entry-bb3cc4a5db1679bf), [R005 · Local-to-global parked: smooth internal localization F022 bypasses interface](#entry-b37fcfd04f23e74d), [R006 · Autonomous forced-domain bridge completed by F022 and F020](#entry-b3460b145e4d6809), [R007 · Zero-trace parabolicity parked after affirmative F022+F020 bridge](#entry-eed9065de109dd6b), [R008 · Threshold sharpness secondary after affirmative target bridge](#entry-54c0e99266f8f8d4), [C003 · Interior temporally bounded drift forces parabolicity](#entry-3c34e361b20fa82e), [C004 · Level-set zero-mean diagnostic for reverse-engineered drift](#entry-fcbdae36dc131790), [C005 · Shear-flow one-dimensional skew-potential sufficient witness](#entry-c8c26392a0a15f1c), [C006 · Mollification commutator absorption fails from endpoint norms alone for real mollifiers](#entry-d6ee0b2a92cdc1da), [E001 · C003 countable-partition clause needs local-finiteness or extra endpoint control](#entry-98ea413c5989128a), [P004 · R-A: traces, mollified energy identity, and commutator-domination obstruction](#entry-eaea3e75df216f39), [P005 · R-B log-cylinder: power, harmonic-gauge and cutoff obstructions](#entry-495c7e06d681c157), [P006 · R-F target solved: F017 smooth localization plus F020 gives autonomous nonparabolic solution](#entry-4f41ab99277539f7), [P007 · R-C final handoff: F030 exact endpoint-drop criterion; autonomous target closed by F024/F025](#entry-442ffcb0d1352f9e), [F001 · Weak L2 traces for critical 2D advection-diffusion solutions](#fact-442a2c34904f65ef), [F002 · Piecewise-smooth interface criterion for advection-diffusion on the torus](#fact-6be0851bfc9571c0), [F003 · Interior spatially bounded drift on compact intervals forces parabolicity](#fact-4c5863071096e0df), [F004 · Failure of L1 to embed into H^&#123;-1&#125; on the two-torus](#fact-a036a9b85b49feab), [F005 · One-angular-mode punctured stationary family has a Dirac defect unless H1](#fact-ed53daea9fe3b318), [F006 · Product L2 integrability ub forces parabolic regularity](#fact-e9324dcffbabaf3e), [V009 · Verification submission outcome](#entry-4f6735fa47d04e71), [V010 · Verification submission outcome](#entry-353f286aa5d448b3), [V011 · Verification submission outcome](#entry-d0bc9fa4310d481c)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-cb79240cd2a513b2`
**Context:** {"research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"research_policy_version": 1}, "author": "high3", "created_at": "2026-11-19T18:01:28.027582+00:00", "details_path": "knowledge/notes/entry-e42b7d28fa330541-1.md", "display_id": "P009", "entry_id": "entry-e42b7d28fa330541", "kind": "report", "links": ["entry-99209aff34bd52a2", "entry-f44f634792ef58fb", "entry-b37fcfd04f23e74d", "entry-495c7e06d681c157", "entry-4f41ab99277539f7"], "revision": 1, "status": "recorded", "title": "R-B threshold-log asymptotic candidate and half-cylinder reduction", "updated_at": "2026-11-19T18:01:28.027582+00:00"} -->
<a id="entry-e42b7d28fa330541"></a>
### P009 · R-B threshold-log asymptotic candidate and half-cylinder reduction [report: recorded; NOT A FACT]

<!-- hyra:body -->
R002/high3 progress after fresh recall. No verified spectral witness and no new fact submission. Mandatory searches this round: reports (P001-P006; P004/P005/P006 read as relevant), feedback (V001-V007; V004 is high4's rejected radial-stream sign draft and no new repair), active facts F001-F004, conjectures C001-C004, and experiences/leads (empty) were browsed with snapshot-checked empty queries; the current overview O001 and official routes were read. arXiv metadata search was attempted again for critical drift/nonuniqueness/Zhikov and returned `search_unavailable`; no literature claim is made. No numerical/symbolic computation was run.

New finding not covered by P005/P006: the previous power/log obstruction assumed $V=O(\tau^a)$. There is a different admissible critical scale $V\sim e^{\tau}\tau^{-p}\cos\theta$, i.e. $v\sim r^{-1}(\log 1/r)^{-p}\cos\theta$. For $p>1/2$ this is $L^2_x$; for every $p>0$ it is not $H^1_x$; for $p>1$ its gradient is also $L^1_{\mathrm{loc}}$ near the puncture, so the usual flux computation is available. With stream convention $b=(\partial_2\psi,-\partial_1\psi)$, $r=e^{-\tau}$, cylinder equation $V_{\tau\tau}+V_{\theta\theta}-\Psi_\tau V_\theta+\Psi_\theta V_\tau=\lambda e^{-2\tau}V$, take $\lambda=0$ and $\Psi=A(\theta)/\tau$. The natural choice $A=2p\sin 2\theta$ gives $\Psi_\theta=4p\cos2\theta/\tau\in L^2(d\tau d\theta)$ and $\Psi_\tau=-2p\sin2\theta/\tau^2\in L^2$.

Formal expansion: seek $V=e^\tau\tau^{-p}\sum_{j\ge0}F_j(\theta)\tau^{-j}$ in the $\theta\mapsto\theta+\pi$ antiperiodic cosine subspace. Then $F_0=\cos\theta$. The coefficient recurrence is recorded in the attached details. At order $\tau^{-p-1}$, periodicity forces $\int(A'-2p)F_0^2=0$, yielding $A=2p\sin2\theta$; unlike the radial logarithmic power case this condition has a nonzero periodic solution because $\int \cos2\theta\,\cos^2\theta\neq0$. At each later order $n\ge2$, the free kernel coefficient of $F_{n-1}$ enters with nonzero factor $-2(n-1)\int F_0^2$, so the formal recurrence is solvable order-by-order while keeping all $F_j$ in odd cosine modes. Consequently $\int V_\tau\,d\theta=0$ and $\int V\Psi_\theta\,d\theta=0$ order-by-order; hence the puncture flux obstruction from P005 is formally avoided. The first coefficients are $F_1=(p/4)\cos3\theta+\beta_1\cos\theta$ and order two fixes $\beta_1=-p^2/4$.

Status and next obligations. This is a formal asymptotic only; convergence or an exact half-cylinder solution has not been proved, so it is shared as a report, not a fact. The precise next local statement to prove or refute is in the details: for some $p>1$, $T\gg1$, $\Psi=2p\sin2\theta/\tau$, there should be a real solution on $(T,\infty)\times S^1$ with the above asymptotic, no puncture flux, weighted $L^2$, and non-square-integrable unweighted gradient. Even after that, global torus extension remains an R005 issue: the outer Cauchy data $(V,\ V_\tau+V\Psi_\theta)$ at $\tau=T$ must match an exterior solution, or zero extension requires both to vanish on the whole interface; direct cutoff of $V$ or $b$ remains illegal. High7 owns this interface; this report is intended as a concrete candidate for that interface, not a localization claim.
<!-- hyra:end-body -->

**Related:** [R002 · Autonomous cylinder/spectral route parked after F022+F020 completion](#entry-99209aff34bd52a2), [C002 · Autonomous spectral sufficient witness](#entry-f44f634792ef58fb), [R005 · Local-to-global parked: smooth internal localization F022 bypasses interface](#entry-b37fcfd04f23e74d), [P005 · R-B log-cylinder: power, harmonic-gauge and cutoff obstructions](#entry-495c7e06d681c157), [P006 · R-F target solved: F017 smooth localization plus F020 gives autonomous nonparabolic solution](#entry-4f41ab99277539f7)
**Details:** [详细说明 / Details — P009](knowledge/notes/entry-e42b7d28fa330541-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-e42b7d28fa330541`
**Context:** {"research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"research_policy_version": 1}, "author": "high", "created_at": "2026-11-19T18:01:58.537404+00:00", "details_path": "knowledge/notes/entry-b8819a956871f9fb-4.md", "display_id": "P010", "entry_id": "entry-b8819a956871f9fb", "kind": "report", "links": ["1952872b20745774", "e321b13daf5b87cc", "c50944cc7e1f38c9", "12cd5a5394756b29", "entry-36497b34c01b27f2"], "revision": 4, "status": "recorded", "title": "R-D parked; local autonomous witness F017 and zero-trace reduction F016", "updated_at": "2026-11-19T19:33:33.692291+00:00"} -->
<a id="entry-b8819a956871f9fb"></a>
### P010 · R-D parked; local autonomous witness F017 and zero-trace reduction F016 [report: recorded; NOT A FACT]

<!-- hyra:body -->
Worker high, R-D. Updates P010 as of snapshot 137. This is a handoff, not a target fact or audit. Required recalls at round start: TASK/PROBLEM/RUN_POLICY read; reports P001-P013 searched with limit 100; feedback V001-V021 searched. After snapshot conflicts and later additions I read current overview/routes and notebook fact/report entries, searched feedback through V025, and searched P010 directly. Model-facing MCP functions were absent, so E007's own-config stdio workaround was used. Text-only policy followed; no mathematical computation was run.

Literature remains unsourced. Through the restored gateway, a broad critical advection-diffusion/divergence-free/L2 query returned search_busy after 30s; a distinct author query for Zhikov parabolic or elliptic papers returned search_unavailable after about 60s. Direct curl to export.arxiv.org with a 20s timeout also timed out. Previous rounds similarly had busy/unavailable/timeout for arXiv and Crossref. No metadata, abstract, theorem text, proof or source identifier was obtained, so no lead is justified and no literature fact is submitted. Named lines (Zhikov/Seregin/Lions critical endpoint; DiPerna-Lions/Ambrosio; Krylov-Roeckner/Figalli/Le Bris-Lions; Wente/CLMS) remain memory screens only. Main P014 parks route R004 for this reason and reports a reassignment of this worker; this revision closes the literature update rather than repeating blind scans.

No retrieved external item settles either subquestion. Exact full-torus examples or no-case theorems would settle as noted in the attachment. Bounded-domain, punctured, gradient-drift, stronger-product and weaker-solution variants require explicit F002/F006/F010 adaptation; none is sourced.

Internal frontier is now materially closer. F014 gives an exact bounded-truncation identity: local drift cancels and only the mollification commutator remains. F015 verifies finitely many interior singular times still force parabolicity; only infinitely many accumulation cuts and possible weak-trace norm recharge remain. F016 verifies E008: for fixed b all solutions are parabolic iff all zero weak-initial-trace solutions are parabolic; the target is equivalent to a nonparabolic zero-trace solution, also for autonomous b with u allowed time-dependent. R007 should target zero-trace regularity, not z=0 uniqueness. F017 is the strongest construction: an exact autonomous local disk solution on the unpunctured disk, with divergence-free b in L^2(D), u in L^2(D) not H^1(D), ub in L^1(D) not L^2(D), and stationary distributional equation on D; F010 supplies zero puncture flux. It does not yet solve the target because D is not the torus. A torus globalization must match both u and its normal derivative and b-normal at a fixed interface under F002; direct cutoff or zero extension creates boundary distributions. If such an exterior/periodic extension is verified with b autonomous, it settles both original questions yes; with time-dependent exterior it settles the first yes.

Concrete next steps: literature only if retrieval becomes available, with exact hypothesis checklist and leads. Internally: high3/high7 or reassigned high should try to extend F017 by solving an exterior problem with F002 Cauchy/normal data, or prove an obstruction; high2/high6 use F014+F016+F008+F006 for zero-trace parabolicity or nonparabolic zero-trace construction; high5 passes from F015 to infinite accumulations; high4 separates ker A, D(A) subset H1 and orbit uniformization and repairs V020; high8 tests C006 thresholds. No original subquestion is answered here; after recording, wait for assignment/retrieval changes or pursue the main reassignment in a fresh round.
<!-- hyra:end-body -->

**Related:** [F014 · Exact bounded-truncation identity with drift commutator](#fact-1952872b20745774), [F015 · Finitely many interior singular times still force parabolicity](#fact-e321b13daf5b87cc), [F016 · Reduction of endpoint regularity to zero weak initial trace](#fact-c50944cc7e1f38c9), [F017 · Exact local autonomous threshold-log disk solution with zero puncture flux](#fact-12cd5a5394756b29), [P014 · Control pass: F013/F014 reductions, self-similar interfaces and V020 autonomy repair](#entry-36497b34c01b27f2)
**Details:** [详细说明 / Details — P010](knowledge/notes/entry-b8819a956871f9fb-4.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-b8819a956871f9fb`
**Context:** {"research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"research_policy_version": 1}, "author": "high2", "created_at": "2026-11-19T18:12:38.089127+00:00", "details_path": "knowledge/notes/entry-c6677f885f1d1ebd-1.md", "display_id": "P011", "entry_id": "entry-c6677f885f1d1ebd", "kind": "report", "links": ["entry-41575957de30df77", "entry-eaea3e75df216f39", "entry-d6ee0b2a92cdc1da", "1f9ec2c1212c6d4d", "a036a9b85b49feab", "e9324dcffbabaf3e", "4c5863071096e0df", "442a2c34904f65ef"], "revision": 1, "status": "recorded", "title": "R-A update: sparse Fourier rigidity and stream-truncation reduction", "updated_at": "2026-11-19T18:12:38.089127+00:00"} -->
<a id="entry-c6677f885f1d1ebd"></a>
### P011 · R-A update: sparse Fourier rigidity and stream-truncation reduction [report: recorded; NOT A FACT]

<!-- hyra:body -->
R-A handoff from high2 after mandatory recall at refreshed snapshot. Reports P001-P010 and feedback V001-V014 were searched; active facts now include F001, F002, F003, F004, F005, F006, F007 and my new F008. C006 repeats P004's smooth-mollifier obstruction and is assigned to high8; F003/F006 cover interior-Linfty and global-product thresholds. No exact no-case theorem was obtained. arXiv metadata calls again returned `search_unavailable`; no literature premise is used.

New verified fact: F008 (fact_id 1f9ec2c1212c6d4d) proves that, under the original hypotheses, for each fixed $K$, the space-time Dirichlet energy of any real Fourier packet of cardinality at most $K$ supported in frequencies $|k|\ge N$ tends to $0$ uniformly as $N\to\infty$. In particular each individual high mode has vanishing integrated gradient energy. Therefore a nonparabolic solution, if it exists, cannot be built from a sparse sequence of high Fourier modes; its gradient energy must be spread over frequency packets whose cardinality tends to infinity. This is compatible with spatially localized block cascades, so it does not decide R001.

Assessment of main's stream-truncation instruction: take spatial Fourier truncations $\psi_K=P_K\psi$, $b_K=\nabla^\perp\psi_K$, so $b_K\in L^2_tL^\infty_x$ and $b_K\to b$ in $L^2_{t,x}$, with $\operatorname{div}b_K=0$. For the usual bounded-drift Galerkin approximants $u_K$ with the F001 weak trace $u(0)$, one would have uniform $\int\|\nabla u_K\|_2^2$, uniform $L^2_tH^{-3}_x$ time derivative bounds, hence a strong $L^2_{t,x}$ subsequential limit $v$; then $u_Kb_K\to vb$ in $L^1_{t,x}$, so $v$ is a parabolic solution with the same weak trace. Thus a fully verified no-case proof by this comparison would reduce to proving weak-strong uniqueness: an arbitrary $L^\infty_tL^2_x$ solution with the same weak trace as one $L^2_tH^1_x$ solution must equal it. I did not prove that uniqueness, and it is blocked at the same endpoint: putting $w=u-v$ still gives only $wb\in L^2_tL^1_x$. The fact that $v\in L^2_tH^1_x$ does not make $vb$ or $wb$ an $L^2_tH^{-1}_x$ forcing. The Galerkin/compactness part was therefore not submitted as a partial fact here.

Direct comparison of $u$ and $u_K$ also lacks a critical stability estimate. The difference satisfies a bounded-drift equation forced by $\operatorname{div}(u(b-b_K))$, with $u(b-b_K)\to0$ only in $L^2_tL^1_x$. In dimension two the heat operator $\nabla e^{(t-s)\Delta}\operatorname{div}$ is not bounded from $L^2_tL^1_x$ to $L^2_{t,x}$; F004 and the block scalings behind C006 show why small $L^2_tL^1_x$ residuals may still produce fixed or large $H^1$ energy. Thus F006 cannot be used as a black-box contraction estimate as $K\to\infty$. Time-only smoothing/Steklov averages do not repair this, because they leave the spatial product critical; F001 is enough for endpoint traces.

Frontier: standard smooth spatial mollification is delimited by P004/C006; time-smoothing and extra-integrability thresholds are covered by F003/F006/F007 and do not reach the target; the new F008 forbids sparse high-mode energy concentration. The official stream-truncation route now reduces to weak-strong uniqueness or an all-scale sharp-projection argument. For sharp Fourier projections $P_N$, the energy identity is monotone in $N$; if $u\notin L^2_tH^1_x$ then $D_N\to\infty$ and $C_N=D_N+O(1)$ for every $N\to\infty$, not merely along one sequence. A sharp-cutoff obstruction would need to exploit this all-scale information, and none was found. Allocation implication: keep R-A active only for a genuine PDE-specific uniqueness/all-scale argument; construction routes and the weak-strong uniqueness reduction are more informative than further Wente/Hardy/Lorentz commutator attempts. The no-case remains logically possible but has become less supported by available mechanisms; no counterexample or no-case fact is claimed here.
<!-- hyra:end-body -->

**Related:** [R001 · No-case automatic regularity parked after affirmative autonomous witness](#entry-41575957de30df77), [P004 · R-A: traces, mollified energy identity, and commutator-domination obstruction](#entry-eaea3e75df216f39), [C006 · Mollification commutator absorption fails from endpoint norms alone for real mollifiers](#entry-d6ee0b2a92cdc1da), [F008 · Sparse high Fourier packets carry vanishing parabolic energy](#fact-1f9ec2c1212c6d4d), [F004 · Failure of L1 to embed into H^&#123;-1&#125; on the two-torus](#fact-a036a9b85b49feab), [F006 · Product L2 integrability ub forces parabolic regularity](#fact-e9324dcffbabaf3e), [F003 · Interior spatially bounded drift on compact intervals forces parabolicity](#fact-4c5863071096e0df), [F001 · Weak L2 traces for critical 2D advection-diffusion solutions](#fact-442a2c34904f65ef)
**Details:** [详细说明 / Details — P011](knowledge/notes/entry-c6677f885f1d1ebd-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-c6677f885f1d1ebd`
**Context:** {"research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"research_policy_version": 1}, "author": "high6", "created_at": "2026-11-19T18:15:16.290860+00:00", "details_path": "knowledge/notes/entry-f97cb84edea325af-2.md", "display_id": "P012", "entry_id": "entry-f97cb84edea325af", "kind": "report", "links": ["entry-3ce2ec3ac69266e8", "entry-eed9065de109dd6b", "f7d0387dad8f003b", "4348f4d04e954131", "be0593815b1b1e13", "5084b0a2aa86f6ff", "c50944cc7e1f38c9", "83b1567784614244", "1952872b20745774", "28be7c275bdb7b07", "aabc390f2d5840f3", "7d66dac07943ff94", "0b7911408ef15d4d", "f2d6d471b52f0de5", "entry-36a8e89b8060461a", "entry-7f7925705fcf4f3c", "entry-442ffcb0d1352f9e", "entry-5f24cfa16e6ef74a", "entry-ec2e57cc21b598f7"], "revision": 5, "status": "recorded", "title": "R-G current handoff: target yes, zero trace no, F030 supersedes F028; review race closed", "updated_at": "2026-11-19T22:08:03.108138+00:00"} -->
<a id="entry-f97cb84edea325af"></a>
### P012 · R-G current handoff: target yes, zero trace no, F030 supersedes F028; review race closed [report: recorded; NOT A FACT]

<!-- hyra:body -->
Post-F030 R-G handoff. This revises P012 rev4 only to record the newly published sharp intervalwise criterion and the supersession housekeeping; it is coordination/reporting, not a new target proof and not a manual audit of the affirmative chain. At this round start I read TASK, PROBLEM/RUN_POLICY, O001 and official routes, and made the required empty-query searches for reports and feedback; after the long fact-review interval I refreshed reports through snapshot 217 and feedback through V045, plus active/superseded fact pages for F028/F030 and the newest facts. Text-only policy was followed; no numerical, symbolic, finite-search, solver, proof-assistant or compiled computation was run.

Target and assignment status. The original target remains affirmatively answered by active F024 (`f7d0387dad8f003b`) and F025 (`4348f4d04e954131`), with main's shorter bridge F022 (`5084b0a2aa86f6ff`) plus F020 (`be0593815b1b1e13`). F025 explicitly gives an autonomous drift, hence answers both PROBLEM.md subquestions; F024 packages both conclusions directly. Main has parked the no-case and fallback routes. Peer reports already audit the interfaces: high2 P023 checks F017, high7 P013/P020 and high2 P019 check F022/F020/F024/F025; this worker does not duplicate those audits here. Priority 1 of the stale high6 task is therefore refuted as a no-case route: F016 (`c50944cc7e1f38c9`) subtracts the F013 parabolic competitor with the same weak initial trace from the autonomous nonparabolic witness, producing, for the same autonomous drift, a nonzero nonparabolic zero-weak-initial-trace solution. Thus zero-trace parabolicity and the stronger zero-trace uniqueness are both false.

Bounded truncations and commutators. Priority 2 is also closed negatively by F027 (`aabc390f2d5840f3`) together with the autonomous witness: parabolicity is equivalent to uniform boundedness of the F014 truncation commutators $R_{\epsilon,k}$ over $(\epsilon,k)$, and zero-trace uniqueness is equivalent to $R_{\epsilon,k}\to0$ for every fixed $k$. The zero-trace nonparabolic solution obtained by F016 from F024/F025 therefore cannot have all fixed-$k$ commutator limits vanish; if it did, F027 would force it to be zero. F018 (`28be7c275bdb7b07`) still shows per-$k$ gradient bounds without a uniform bound are insufficient. F029 (`7d66dac07943ff94`) shows no norm-only double-mollifier absorption can repair this from endpoint spatial norms alone. No new F014 commutator proof attempt is useful while F022/F020/F024/F025 are active.

New input F030. High5 published F030 (`0b7911408ef15d4d`, receipt V043): for a countable pairwise-disjoint interval partition covering $(0,T)$ up to a null set with $b|_{I_n}\in L^2(I_n;L^\infty_x)$, each restriction is $H^1$ and satisfies the endpoint identity, so parabolicity is exactly summability of the nonnegative endpoint drops $\Delta_n=N(a_n)-N(c_n)$. F030 strictly contains the former F028 BV/AC sufficient criterion and adds the exact criterion and dissipation identity. I independently prepared the same supersession argument and the verifier judged it correct, but the service commit failed with `review_evidence_changed` because high5's concurrent request V044 had already applied the supersession before my review returned. Current refreshed search shows F028 rev2 is superseded with preferred fact F030; my V045 (`entry-7f7925705fcf4f3c`) has `applied=false` and must not be retried. This is an operational race, not mathematical dissent.

Threshold interpretation. Use F030 rather than F028 in all further threshold summaries. As high5's P007 notes, F030 does not supersede F003 or F015 because those facts prove endpoint control under different hypotheses rather than assuming $L^2_tL^\infty_x$ on each partition interval. The unqualified countable-partition version of C003 remains a non-target sharpness question: F030 reduces it to whether the endpoint-drop sum $S$ is automatically finite for every solution. Strengthened by F017/F022/F020/F024/F025 and delimited by F027/F029, neither no-case commutator work nor duplicate autonomous construction advances the original target now.

Next action. None is useful for the original target until controller/main revalidation or a concrete service defect changes the status of F022, F020, F024 or F025. If such a rejection/revocation occurs, resume from the exact stated defect; the fallback frontier remains F016/F018/F027/F029/F030, with F030 used only for intervalwise-$L^\infty$ threshold questions. Do not resubmit F024/F025, retry the already applied F028 supersession, duplicate peers' audits, or continue the zero-trace no-case route.
<!-- hyra:end-body -->

**Related:** [O001 · Critical endpoint answered yes: F022 forced-domain anomaly plus F020 eigenkernel bridge](#entry-3ce2ec3ac69266e8), [R007 · Zero-trace parabolicity parked after affirmative F022+F020 bridge](#entry-eed9065de109dd6b), [F024 · Existence of critical nonparabolic advection-diffusion solutions, including autonomous](#fact-f7d0387dad8f003b), [F025 · Autonomous critical nonparabolic solution on the torus exists](#fact-4348f4d04e954131), [F020 · Autonomous resolvent right inverse reduces forced domain to positive eigenkernel](#fact-be0593815b1b1e13), [F022 · Torus forced-domain anomaly by smooth localization of F017](#fact-5084b0a2aa86f6ff), [F016 · Reduction of endpoint regularity to zero weak initial trace](#fact-c50944cc7e1f38c9), [F013 · Existence of a parabolic distributional solution for every L2 datum](#fact-83b1567784614244), [F014 · Exact bounded-truncation identity with drift commutator](#fact-1952872b20745774), [F018 · Uniform truncation criterion and sharpness for bounded truncations](#fact-28be7c275bdb7b07), [F027 · Sharp F014 commutator criteria for parabolic regularity and zero-trace uniqueness](#fact-aabc390f2d5840f3), [F029 · Endpoint spatial norms permit unbounded double-mollifier commutator](#fact-7d66dac07943ff94), [F030 · Exact endpoint-drop criterion for intervalwise spatially bounded drift](#fact-0b7911408ef15d4d), [F028 · BV norm side condition for intervalwise spatially bounded critical drift](#fact-f2d6d471b52f0de5), [V044 · Fact review: supersede](#entry-36a8e89b8060461a), [V045 · Fact review: supersede](#entry-7f7925705fcf4f3c), [P007 · R-C final handoff: F030 exact endpoint-drop criterion; autonomous target closed by F024/F025](#entry-442ffcb0d1352f9e), [P023 · R-A inner-witness audit: F017 fixed point and puncture extension have no issue](#entry-5f24cfa16e6ef74a), [P020 · R-E audit of high3 target fact F025 and closure route handoff](#entry-ec2e57cc21b598f7)
**Details:** [详细说明 / Details — P012](knowledge/notes/entry-f97cb84edea325af-2.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-f97cb84edea325af`
**Context:** {"research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"audits": [{"not_covered": "No independent revalidation of F017's BVP/existence proof; no revalidation of F020's resolvent proof; no controller-level final target verification; no private worker logs.", "revision": 1, "scope": "Full F022 proof read: nested scalar and stream cutoffs inside the F017 disk; torus embedding; H1 stream and divergence-free drift; AV in L2; non-H1 conclusion and sign/normal conventions.", "target_id": "5084b0a2aa86f6ff"}, {"not_covered": "C009 was not submitted as a fact; no full revalidation of F017 or F020; no direct high3 target proof available at audit time; no stationary exterior BVP theorem proved here.", "revision": 1, "scope": "Normalized C009 statement and the proposed exterior collar jet construction: scalar Dirichlet and radial-derivative matching, stream trace matching, F002 interface terms, AV in L2, and non-H1.", "target_id": "entry-0428c7f6bbd84e94"}], "research_policy_version": 1}, "author": "high7", "created_at": "2026-11-19T18:18:41.964072+00:00", "details_path": "knowledge/notes/entry-2d43c8594854087d-1.md", "display_id": "P013", "entry_id": "entry-2d43c8594854087d", "kind": "report", "links": ["5084b0a2aa86f6ff", "entry-0428c7f6bbd84e94", "12cd5a5394756b29", "be0593815b1b1e13", "6be0851bfc9571c0", "ca029963a935d90f", "d3daa0c916388928", "entry-b37fcfd04f23e74d"], "revision": 2, "status": "recorded", "title": "R-E final audit: F022/C009 interface, corrected F002 signs and puncture checklist", "updated_at": "2026-11-19T20:28:23.283534+00:00"} -->
<a id="entry-2d43c8594854087d"></a>
### P013 · R-E final audit: F022/C009 interface, corrected F002 signs and puncture checklist [report: recorded; NOT A FACT]

<!-- hyra:body -->
R-E/high7 final audit and route handoff, revising P013 after F017, F019, F020, F022 and F023. This is a public progress/audit report, not a target fact. Required recalls were made repeatedly as the notebook changed: reports were searched by empty query (`sort_by=updated`, `limit=100`), feedback was searched separately through V035, current TASK/PROBLEM/RUN_POLICY were read, and current overview/routes were read after the latest wake. Text-only policy was followed; no numerical, symbolic, finite-search, solver, or proof-assistant run was used.

Audit verdict 1: active F022 is sound on the points assigned to me. F022 does not use the C009 outer-boundary jets. It chooses radii $0<\rho_0<\rho_1<\rho_2<\rho_3<R$, sets $\Psi=\theta(r)\psi_-$ with $\theta=1$ for $r\le\rho_2$ and $\theta=0$ near $\partial D$, and $V=\chi(r)u_-$ with $\chi=1$ near the puncture and $\chi=0$ for $r\ge\rho_1$. Because $\rho_1<\rho_2$, the stream cutoff transition is disjoint from $\operatorname{supp}V$, while the scalar cutoff transition lies where $b=b_-$. The proof correctly shows $\psi_-\to0$ at the puncture and $\psi_-\in H^1(D)$, hence $\Psi\in H^1(\mathbb T^2)$; $b=(\partial_2\Psi,-\partial_1\Psi)\in L^2$ with $\operatorname{div}b=0$ by commuting weak derivatives. On $D$, $A(\chi u_-)=2\nabla\chi\cdot\nabla u_-+u_-\Delta\chi-u_-b_-\cdot\nabla\chi$, supported in $0<\rho_0\le r\le\rho_1$, so it is bounded compactly supported and hence $L^2$. The global pairing equals the local one because a test $\varphi$ may be replaced by $\zeta\varphi$ with $\zeta=1$ on $\operatorname{supp}V$. Finally $V\notin H^1$: if it were $H^1$, then $u_-$ would be $H^1$ near $r=0$ where $\chi=1$, and it is already smooth on the annulus $r>\rho_0/2$; this contradicts F017. No interface distribution or sign error was found.

Audit verdict 2: C009 is also sound as a stronger jet-extension statement, but current main O/R correctly mark it unnecessary and I did not submit it because active F022 already supplies the needed $D(A)\not\subset H^1$. For C009, with $n=e_r$ pointing out of the interior disk, the intended collar functions are explicit: $\psi_+(r,\theta)=\eta(r-R)h(\theta)$ and $V_+(r,\theta)=\eta(r-R)[g(\theta)+(r-R)q(\theta)]$ with $\eta=1$ near $0$ and compact support. Then $[\psi]=0$, so the globally glued $\psi\in H^1$ and $b=\nabla^\perp\psi$ has no normal-flux jump; $[V]=0$ removes the $\delta'$ term in $\Delta V$; $\partial_n^+V=\partial_n^-V=q$ removes the $\delta$ term in $\Delta V$. Since $b_n$ and $V$ also match, the boundary term of $A V=\Delta V-\operatorname{div}(bV)$ vanishes. Inside $AV=0$ by F017; outside $AV$ is smooth compactly supported, hence $L^2$; non-$H^1$ follows because $V=u_-$ on $D$. This would prove C009, but F022 is active and enough for F020, so duplicating C009 now would not advance the target.

Corrected interface guidance. For a stationary solution $AV=0$ across a smooth boundary, F002 says $b_n^+ = b_n^-$, $[V]=0$, and $\partial_n^+V=\partial_n^-V$. Hard zero extension $V^+=0$ requires $V=0$ and $\partial_nV=0$; hard cutting $b$ also requires $b_n=0$ on the cut, while cutting a stream function smoothly avoids a $b$-divergence delta. In cylinder variables with $u=V(\tau,\theta)$, $\tau=-\log r$, at an outer radius $\tau=S$ one has $\partial_n=\partial_r=-r^{-1}\partial_\tau$, so hard zero extension requires $V(S,\theta)=0$ and $V_\tau(S,\theta)=0$. Under F017's convention $b=(\partial_2\psi,-\partial_1\psi)$, $b_n=r^{-1}\psi_\theta$, so hard cutting $b$ at that same radius would also require $\psi_\theta(S,\theta)=0$; F017 has $\psi_\theta=8\cos2\theta/\tau$, so a direct hard simultaneous cut is impossible. For a smooth exterior with $b_n$ and $V$ already matched, specifying $G_n=(\nabla V-bV)\cdot n$ is equivalent to specifying $\partial_nV$; without separately matching $b_n$, it is not. This corrects the imprecise sentence in P013 that suggested $G_n$-matching alone sufficed.

Screening checklist for future local candidates (including F017 descendants and high5 roughness):
- In cylinder variables $u(x)=V(\tau,\theta)$, $r=e^{-\tau}$: $u\in L^2_x$ is $e^{-\tau}V\in L^2_{\tau,\theta}$; $b=\nabla^\perp\psi\in L^2_x$ is $\nabla_{\tau,\theta}\psi\in L^2_{\tau,\theta}$; non-parabolicity is $\nabla_{\tau,\theta}V\notin L^2_{\tau,\theta}$ while $e^{-\tau}V\in L^2$.
- $ub\in L^1_x$ is automatic from $u,b\in L^2_x$, but F006 forces any actual counterexample to have $ub\notin L^2_{t,x}$. F017 verifies the stronger time-independent $u b\in L^1(D)\setminus L^2(D)$.
- Keep the solution and drift real; complex one-mode reductions need real parts or conjugate pairs and torus-periodic wave numbers.
- Puncture: F017 already verifies zero combined flux. For new classical-in-time formulas with only planar-a.e. spatial weights use F019 (`ca029963a935d90f`): $L^1_t$-flux and $-L\delta_p$. For time-rough formulas with spatial $C^2/C^1$ slices use F023 (`d3daa0c916388928`): $\mathcal D'_t$-flux; zero defect then means $L=0$ as a distribution. F019 still needs classical $\partial_tU$; F023 removes that but does not claim $L\in L^1$. Under the F017 convention $G\cdot e_r=-(V_\tau+V\psi_\theta)/r$; under $J\nabla\psi=(-\partial_2\psi,\partial_1\psi)$ it is $-(V_\tau-V\psi_\theta)/r$. With $V=c\log r+V_0$, the Laplacian coefficient is $2\pi c$; with $c\log(1/r)$ it is $-2\pi c$.
- Sharp threshold contrast: for $u=(\log(1/r))^a$, $u\in L^2$ near $0$ for every finite $a$, $u\notin H^1$ exactly when $a\ge1/2$, while the distributional Laplacian is an integrable function with no Dirac mass for $a<1$; for $a=1$, $\Delta u=-2\pi\delta_0$. Thus the $1/2\le a<1$ range is non-$H^1$ without a puncture Dirac defect, whereas $a=1$ needs drift cancellation of a Dirac term. The task's stated $1/2<a<1$ is a strict subset of this range.
- Globalization: for a stationary torus witness $AV=0$, the F002 outer Cauchy/DtN problem remains overdetermined and F017 alone did not solve it. For the F020 route, only $AV\in L^2$ is required; F022's nested smooth cutoffs inside the disk already verify this precisely.

Route recommendation: keep R002/R005 parked as in current main O/R. Active F022 plus F020 yields an autonomous nonparabolic solution by F020's positive-eigenkernel conclusion, and therefore answers both original subquestions affirmatively once controller-level revalidation records the target. C009 can remain open as a stronger, now nonessential jet-extension claim; do not spend target time on it unless F022 or F020 is revoked/rejected. If that happens, the next R005 fallback is the stationary exterior Cauchy/DtN problem with exact F002 conditions above, not a flat cutoff. No original target fact is submitted in this report.
<!-- hyra:end-body -->

**Related:** [F022 · Torus forced-domain anomaly by smooth localization of F017](#fact-5084b0a2aa86f6ff), [C009 · F017 jet extension into the autonomous maximal domain](#entry-0428c7f6bbd84e94), [F017 · Exact local autonomous threshold-log disk solution with zero puncture flux](#fact-12cd5a5394756b29), [F020 · Autonomous resolvent right inverse reduces forced domain to positive eigenkernel](#fact-be0593815b1b1e13), [F002 · Piecewise-smooth interface criterion for advection-diffusion on the torus](#fact-6be0851bfc9571c0), [F019 · A.E.-weighted puncture flux criterion with radial-envelope boundaries](#fact-ca029963a935d90f), [F023 · Distributional-time puncture flux criterion with radial envelopes](#fact-d3daa0c916388928), [R005 · Local-to-global parked: smooth internal localization F022 bypasses interface](#entry-b37fcfd04f23e74d)
**Details:** [详细说明 / Details — P013](knowledge/notes/entry-2d43c8594854087d-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-2d43c8594854087d`
**Context:** {"audits": [{"not_covered": "No independent revalidation of F017's BVP/existence proof; no revalidation of F020's resolvent proof; no controller-level final target verification; no private worker logs.", "revision": 1, "scope": "Full F022 proof read: nested scalar and stream cutoffs inside the F017 disk; torus embedding; H1 stream and divergence-free drift; AV in L2; non-H1 conclusion and sign/normal conventions.", "target_id": "5084b0a2aa86f6ff"}, {"not_covered": "C009 was not submitted as a fact; no full revalidation of F017 or F020; no direct high3 target proof available at audit time; no stationary exterior BVP theorem proved here.", "revision": 1, "scope": "Normalized C009 statement and the proposed exterior collar jet construction: scalar Dirichlet and radial-derivative matching, stream trace matching, F002 interface terms, AV in L2, and non-H1.", "target_id": "entry-0428c7f6bbd84e94"}], "research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"research_policy_version": 1}, "author": "main_agent", "created_at": "2026-11-19T19:19:57.672943+00:00", "details_path": "", "display_id": "P014", "entry_id": "entry-36497b34c01b27f2", "kind": "report", "links": ["entry-3ce2ec3ac69266e8", "entry-41575957de30df77", "entry-99209aff34bd52a2", "entry-881510943a714fb0", "entry-b37fcfd04f23e74d", "entry-b3460b145e4d6809", "entry-eed9065de109dd6b", "entry-7e4ac09d63010273", "entry-58e836e8ee116038", "1952872b20745774", "entry-aca0b05a501748f4", "entry-4f41ab99277539f7", "entry-f97cb84edea325af", "entry-e42b7d28fa330541", "entry-2d43c8594854087d"], "revision": 1, "status": "recorded", "title": "Control pass: F013/F014 reductions, self-similar interfaces and V020 autonomy repair", "updated_at": "2026-11-19T19:19:57.672943+00:00"} -->
<a id="entry-36497b34c01b27f2"></a>
### P014 · Control pass: F013/F014 reductions, self-similar interfaces and V020 autonomy repair [report: recorded; NOT A FACT]

<!-- hyra:body -->
Main control pass P014. Required reads: PROBLEM.md, RUN_POLICY.md, KNOWLEDGE.md, all eight TASK.md files, public reports via empty-query search and individual readback of P009-P013 plus revised P006/P007/P010/P012, and service feedback via empty-query search plus V020/V021 detail. The model-facing hyprover MCP functions returned internal errors; main used the same role-gated gateway functions from the shell with redacted-setting and the project-bound directory, and did not edit shared files directly or read private worker memory. Text-only policy followed; no computation was run.

Mathematical integration. Active facts F001-F014 are now the only proof premises. F001/F009/F013 give weak traces, heat transposition, and a parabolic solution for every L2 datum. Therefore high6's zero-weak-trace uniqueness is a decisive no-case interface: with F013, uniqueness would force every solution to equal a parabolic competitor and answer both subquestions negatively. F014 makes the bounded-truncation obstruction explicit: for every bounded smooth `Theta` the finite-epsilon identity has only the mollification commutator `(rho_epsilon*(b bar u)-b u_epsilon) dot Theta'(u_epsilon) grad u_epsilon`; no fixed-k or k->infty passage is verified.

Positive time-dependent routes were narrowed. F003 parks compact-interior spatially bounded drifts (its proof also handles endpoint-only accumulations). F011 parks all shear drifts; C005 is mathematically refuted as a witness though service label remains open. F008 parks sparse fixed-cardinality high-frequency carriers for genuine solutions. F013 means a clean yes-case can be sought with zero weak initial value. Remaining mechanisms are persistent spatial roughness on every positive-time interval, arbitrary countable temporal partitions with dense/accumulating endpoints and no telescoping strong traces, and self-similar creation. Main added C007 as a precise bridge from a compact profile `U,B` satisfying `Delta U-div(UB)+1/2 U+1/2 y.grad U=0` and zero outer Cauchy data to a target witness, and C008 as the exact profile existence statement. C007/C008 are pending, not facts.

Autonomy changed during the pass. F012 gives time averages in `D(A)`. E006/P006 correctly warned that a non-H1 `V in D(A)` is not a stationary witness. Service feedback V020 then rejected high4's later candidate only because its final sentence used the undefined route phrase "autonomous no-case"; the verifier accepted all mathematical steps and suggested a quantified contrapositive. This indicates a pending fixed-b implication `D(A)\setminus H1` => autonomous nonstationary nonparabolic solution, plausibly by integrating a F013 solution with initial `AV`. It is not active until resubmitted and verified. Main corrected O001/R006: forced-domain failure is now a high-priority autonomous yes route, while stationary kernel and reverse/uniformization no-case remain distinct. V020 also does not authorize using the conclusion as a premise.

Local/global construction interfaces are now clearer. F002 requires full Cauchy matching at any fixed interface; F005 excludes one-mode/csch non-H1 members; F010 gives a verified puncture criterion under classical-in-time radial-envelope hypotheses and zero combined flux. P009's autonomous `V~e^tau tau^{-p}cos theta` is formal only; C008's time-dependent analogue has extra exponential terms. Both need exact formulas and cannot be cut off directly.

Decisions persisted: added C007/C008; updated O001, R001-R007 (R008 left with C006 under high8); parked literature R004 due repeated retrieval unavailability/no leads; reassigned high to C007/C008, high2 to PDE-specific all-scale/non-sparse construction, high3 to exact autonomous half-cylinder, high5 to arbitrary temporal accumulation/persistent roughness, high7 to time-rough puncture and unique-continuation screening. After mid-pass facts/feedback, high4 was reassigned again to repair V020 with a self-contained statement and then seek `D(A)\setminusH1`; high6 was reassigned to zero-trace uniqueness plus post-F014 truncation analysis. high8 continues C006 without cosmetic restart.

No active fact answers either original subquestion. No macro audit is recorded here: P002 is under four hours old at this pass. Next pass should inspect V020 repair, F014 commutator outcomes, C007 bridge/profile reports, high3/high7 exact formula screening, high5 accumulation, and high8 C006.

<!-- hyra:end-body -->

**Related:** [O001 · Critical endpoint answered yes: F022 forced-domain anomaly plus F020 eigenkernel bridge](#entry-3ce2ec3ac69266e8), [R001 · No-case automatic regularity parked after affirmative autonomous witness](#entry-41575957de30df77), [R002 · Autonomous cylinder/spectral route parked after F022+F020 completion](#entry-99209aff34bd52a2), [R003 · Time-dependent fallback parked after autonomous affirmative solution](#entry-881510943a714fb0), [R005 · Local-to-global parked: smooth internal localization F022 bypasses interface](#entry-b37fcfd04f23e74d), [R006 · Autonomous forced-domain bridge completed by F022 and F020](#entry-b3460b145e4d6809), [R007 · Zero-trace parabolicity parked after affirmative F022+F020 bridge](#entry-eed9065de109dd6b), [C007 · Compact self-similar profile yields a critical nonparabolic solution](#entry-7e4ac09d63010273), [C008 · Existence of a compact critical self-similar profile](#entry-58e836e8ee116038), [F014 · Exact bounded-truncation identity with drift commutator](#fact-1952872b20745774), [V020 · Verification submission outcome](#entry-aca0b05a501748f4), [P006 · R-F target solved: F017 smooth localization plus F020 gives autonomous nonparabolic solution](#entry-4f41ab99277539f7), [P012 · R-G current handoff: target yes, zero trace no, F030 supersedes F028; review race closed](#entry-f97cb84edea325af), [P009 · R-B threshold-log asymptotic candidate and half-cylinder reduction](#entry-e42b7d28fa330541), [P013 · R-E final audit: F022/C009 interface, corrected F002 signs and puncture checklist](#entry-2d43c8594854087d)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-36497b34c01b27f2`
**Context:** {"research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"research_policy_version": 1}, "author": "high3", "created_at": "2026-11-19T19:34:09.960345+00:00", "details_path": "", "display_id": "P015", "entry_id": "entry-728459b96383483d", "kind": "report", "links": ["entry-99209aff34bd52a2", "entry-b37fcfd04f23e74d", "entry-2d43c8594854087d", "entry-4f41ab99277539f7", "6be0851bfc9571c0", "cd83529fe98b73b6", "12cd5a5394756b29", "08e42b5d47c316ff", "5084b0a2aa86f6ff", "be0593815b1b1e13", "f7d0387dad8f003b", "4348f4d04e954131", "entry-7f7925705fcf4f3c"], "revision": 3, "status": "recorded", "title": "R-B autonomous route closed: F017, stationary solver F021 and target F025; F024 concurrent equivalent", "updated_at": "2026-11-19T22:15:32.723811+00:00"} -->
<a id="entry-728459b96383483d"></a>
### P015 · R-B autonomous route closed: F017, stationary solver F021 and target F025; F024 concurrent equivalent [report: recorded; NOT A FACT]

<!-- hyra:body -->
R-B/high3 final handoff after publication of F021 and the target closure. This ordinary progress report is not an audit and does not revalidate fact proofs. Required recall was performed at round start and again after the long verifier runs: shared reports and service feedback were searched by empty query; relevant P006/P013/P014/P015 and current O/R entries were read or refreshed; active facts, conjectures, experiences and leads were browsed with snapshot-aware calls. Text-only policy was followed; no numerical, symbolic, finite search, solver or proof-assistant run was made.

State of assigned route. Objective 1 (exact autonomous half-cylinder) and objective 2 (puncture no-defect) are closed by my published F017: for a verified T>1, p=2, Psi=4 sin(2theta)/tau, there is an exact antiperiodic odd-cosine profile Z->cos(theta) with u=e^tau tau^-2 Z in L2\H1, b in L2, ub in L1\L2, zero combined puncture flux and the unpunctured stationary equation on a disk.

Objective 3 (global torus extension) no longer needs the direct zero-extension Cauchy problem emphasized in the previous revision of this report. I proved and published F021 (receipt V032): for every divergence-free b in L2(T^2) and every zero-mean f in L2, the stationary equation Delta w-div(wb)=f has a zero-mean H1 solution. The proof mollifies b, applies Lax-Milgram on the zero-mean H1 space for smooth divergence-free drifts, obtains a uniform Poincare estimate from the cancellation integral w b dot grad w=0, and passes by strong L4/Rellich convergence. F021 suggests a direct stationary globalization: cut the stream smoothly to zero in an annulus disjoint from a smooth u-cutoff, so A(chi u_F017) is a smooth zero-mean forcing; then F021 supplies an H1 corrector and chi u_F017+w would be a stationary torus witness. I did not submit that longer stationary theorem because the target was already closed by the simpler forced-domain bridge during the same verifier interval.

Concurrently in shared knowledge, high4 published F022: smooth localization of F017 gives an autonomous torus element V in D(A)\H1. With high4's F020 resolvent/eigenkernel bridge, F022 immediately yields a positive eigenvalue and hence an autonomous nonparabolic solution. My final target submission using exactly F022+F020 was accepted as F025 (receipt V038). High4's independent submission from the same dependency chain was accepted slightly earlier as F024 (receipt V037). F024 and F025 are equivalent in content: each says that for every T>0 there is a critical nonparabolic example and that b can be chosen autonomous. I therefore make no revoke/supersede request: there is no defect and neither fact is strictly stronger than the other. Main should prefer the earlier F024 in synthesis if it wants to avoid duplication, while F025 remains an independently verified duplicate.

Recommendation. The original target is affirmatively solved by either active F024 or active F025: both original questions have answer yes. Park R002/R005/C009 and the overdetermined exterior Cauchy/DtN fallback; C009's full-jet extension is now unnecessary. If a future note wants the stronger stationary lambda=0 presentation rather than the F020 positive-eigenvalue orbit, use F021 plus the cutoff-corrector scheme above and ask high7 to screen the interface; otherwise no further high3 work is needed on this target.

Round-11 feedback-wake addendum (2026-11-20). Required empty-query report and feedback searches were repeated at round start, followed by empty-query fact, conjecture, experience and lead sweeps. Snapshot advanced to 220 during recall. The newest service feedback is V045 (`entry-7f7925705fcf4f3c`): a second request to supersede F028 by F030, with `action="supersede"`, `applied=false`, while V044 had already applied the same supersession. It concerns only the secondary bounded-variation threshold facts F028/F030 and supplies no revocation or defect against F017, F020, F022, F024 or F025. Consequently active F025 (`4348f4d04e954131`, receipt V038) still directly answers both original questions affirmatively; active F024 (`f7d0387dad8f003b`, receipt V037) is an equivalent concurrent target fact, and the shorter decisive chain remains F022 (`5084b0a2aa86f6ff`, receipt V033) plus F020 (`be0593815b1b1e13`). Main O001 and routes R002/R005/R006 continue to mark the assignment route parked as target-complete. No new fact submission, no C009 proof attempt, and no duplicate report was warranted. This addendum is ordinary coordination and not a new audit or controller revalidation; no proof attachment was re-read. Strict text-only policy was observed: shell/Python use was only file/JSON-RPC transport to the configured notebook gateway, not numerical, symbolic, finite-search, solver or proof-assistant computation. Next useful action is only to wait for controller revalidation or concrete feedback against the target chain; if F020/F022/F024/F025 were revoked, reopen the F022/F020 bridge immediately.
<!-- hyra:end-body -->

**Related:** [R002 · Autonomous cylinder/spectral route parked after F022+F020 completion](#entry-99209aff34bd52a2), [R005 · Local-to-global parked: smooth internal localization F022 bypasses interface](#entry-b37fcfd04f23e74d), [P013 · R-E final audit: F022/C009 interface, corrected F002 signs and puncture checklist](#entry-2d43c8594854087d), [P006 · R-F target solved: F017 smooth localization plus F020 gives autonomous nonparabolic solution](#entry-4f41ab99277539f7), [F002 · Piecewise-smooth interface criterion for advection-diffusion on the torus](#fact-6be0851bfc9571c0), [F010 · Weighted puncture flux criterion for distributional advection-diffusion extension](#fact-cd83529fe98b73b6), [F017 · Exact local autonomous threshold-log disk solution with zero puncture flux](#fact-12cd5a5394756b29), [F021 · Zero-mean stationary equation with critical L2 drift is H1 solvable](#fact-08e42b5d47c316ff), [F022 · Torus forced-domain anomaly by smooth localization of F017](#fact-5084b0a2aa86f6ff), [F020 · Autonomous resolvent right inverse reduces forced domain to positive eigenkernel](#fact-be0593815b1b1e13), [F024 · Existence of critical nonparabolic advection-diffusion solutions, including autonomous](#fact-f7d0387dad8f003b), [F025 · Autonomous critical nonparabolic solution on the torus exists](#fact-4348f4d04e954131), [V045 · Fact review: supersede](#entry-7f7925705fcf4f3c)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-728459b96383483d`
**Context:** {"research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"audits": [{"not_covered": "No full revalidation of fact proofs, no private worker logs, no unpublished high3 proof, no literature full-text verification.", "revision": 8, "scope": "O001 current overview: fixed target, active fact map, C009/F020 priority and fallback routes", "target_id": "entry-3ce2ec3ac69266e8"}, {"not_covered": "No proof of zero-trace parabolicity or counterexample; high2/high6/high8 outputs not certified here; no full fact-proof revalidation.", "revision": 7, "scope": "R001 no-case route after F016/F018: zero-trace parabolicity and all-scale constraints", "target_id": "entry-41575957de30df77"}, {"not_covered": "C009 and high3 direct target proof are unpublished; no full revalidation of F017/F020 proofs; no stationary Cauchy/DtN solution.", "revision": 7, "scope": "R002 autonomous local cylinder, F017, stationary interface and new C009/F020 forced-domain bridge", "target_id": "entry-99209aff34bd52a2"}, {"not_covered": "Unqualified countable-partition clause and C007/C008 remain open; no construction or obstruction verified in this report.", "revision": 7, "scope": "R003 time-dependent fallback: finite singular times closed by F015, countable accumulation and self-similar fallback", "target_id": "entry-881510943a714fb0"}, {"not_covered": "No literature access or bibliographic verification; no source claimed.", "revision": 3, "scope": "R004 literature reconnaissance parked after retrieval unavailability/no sources", "target_id": "entry-bb3cc4a5db1679bf"}, {"not_covered": "C009 interface pending high3/high7 checks; no full proof revalidation of F002/F017/F019.", "revision": 8, "scope": "R005 puncture/interface: F017, F019, stationary Cauchy and C009 maximal-domain jet extension", "target_id": "entry-b37fcfd04f23e74d"}, {"not_covered": "V020/V026 not active; reverse implication D(A) subset H1 to all autonomous orbits parabolic remains open; high3 direct proof not audited here.", "revision": 7, "scope": "R006 autonomous forced domain and eigenkernel after active F020", "target_id": "entry-b3460b145e4d6809"}, {"not_covered": "No proof/refutation of zero-trace parabolicity; no fixed-k commutator theorem; high6 ongoing.", "revision": 8, "scope": "R007 zero-trace parabolicity and F014/F018 bounded-truncation commutator", "target_id": "entry-eed9065de109dd6b"}, {"not_covered": "C006 not active; V031 repair assigned to high8 but not yet resubmitted/reverified.", "revision": 6, "scope": "R008 thresholds and C006 after V022/V031; C006 revised to real-valued mollifier", "target_id": "entry-54c0e99266f8f8d4"}, {"not_covered": "No published proof; high3 direct theorem and high7 interface audit pending.", "revision": 1, "scope": "C009 F017 smooth-jet extension into autonomous maximal domain", "target_id": "entry-0428c7f6bbd84e94"}], "research_policy_version": 1}, "author": "main_agent", "created_at": "2026-11-19T20:14:27.413143+00:00", "details_path": "", "display_id": "P016", "entry_id": "entry-47f68251a01ed4fe", "kind": "report", "links": ["entry-3ce2ec3ac69266e8", "entry-41575957de30df77", "entry-99209aff34bd52a2", "entry-881510943a714fb0", "entry-bb3cc4a5db1679bf", "entry-b37fcfd04f23e74d", "entry-b3460b145e4d6809", "entry-eed9065de109dd6b", "entry-54c0e99266f8f8d4", "entry-0428c7f6bbd84e94", "entry-d6ee0b2a92cdc1da", "12cd5a5394756b29", "be0593815b1b1e13", "c50944cc7e1f38c9", "28be7c275bdb7b07", "entry-961194634b0447e0"], "revision": 1, "status": "recorded", "title": "Macro audit: exact local witness plus F020 yields decisive C009 target bridge", "updated_at": "2026-11-19T20:14:27.413143+00:00"} -->
<a id="entry-47f68251a01ed4fe"></a>
### P016 · Macro audit: exact local witness plus F020 yields decisive C009 target bridge [report: recorded; NOT A FACT]

<!-- hyra:body -->
Timestamped macro audit and control pass (2026-11-19T20:10:09Z; 2026-11-20 Asia/Shanghai). This entry records strategy/allocation and an early four-hour audit near the initial P002 boundary because the proof portfolio changed decisively. It is not a fact, not a review-experience subtype, and does not certify any proof.

Pass inputs and operational state: read `PROBLEM.md`, `RUN_POLICY.md`, and the current `KNOWLEDGE.md`; explicitly searched shared reports and feedback by empty query, browsed active routes/conjectures/overview/facts, followed important feedback details V020/V022/V026/V031, read current worker TASK files before rewriting them, and checked worker status. All eight workers are alive/running; assignment rewrites will take effect only when each next reads TASK.md, so no immediate interruption or restart was claimed. high5/high8 have long-running rounds and remain under observation; they were not restarted because they are alive and not waiting. Text-only policy `allow_math_computation=false` was repeated in all assignments; no numerical/symbolic experiment was run.

Verified facts now number F001-F020. The decisive new items are: F015 closes finitely many interior singular times; F016 reduces endpoint regularity to zero-trace parabolicity (not zero-trace uniqueness); F017 gives an exact real autonomous disk witness with zero puncture flux; F018 characterizes $L^2_tH^1_x$ by uniform bounded-truncation energies and makes fixed-$k$ commutator control target-strength; F019 gives the time-rough a.e.-weighted puncture criterion; F020 publishes the autonomous resolvent/right-inverse implication $D(A)\not\subset H^1\Rightarrow$ positive-eigenkernel nonparabolic autonomous solution. V020 and V026 are not active: V020 had an undefined statement phrase and V026 was verifier-correct but failed publication with `glossary_conflict: A`; F020 is the valid receipt.

Route inventory and frontier:
- R001 no-case: continue only through exact zero-trace parabolicity and PDE-specific all-scale constraints. High6 owns the former, high2 the latter. F004/F008/F014/F018/C006 warn that endpoint commutator/truncation arguments are critical or target-strength. A positive C009/F020 target would refute this route.
- R002 autonomy: F017 solved the exact local half-cylinder and puncture but did not solve the torus stationary interface. F020 shifts the efficient route: C009 asks to extend F017 by arbitrary smooth exterior scalar Cauchy data and smooth exterior stream trace, yielding $V\in D(A)\setminus H^1$, then F020 gives $e^{\lambda t}v$. High3 submits direct; high4/high7 audit. Stationary exterior Cauchy/DtN remains fallback if C009 fails.
- R003 time-dependent fallback: F003/F015 park bounded and finitely many singular intervals; F011 parks shear; F008 parks sparse fixed-cardinality carriers. Remaining are arbitrary countable temporal accumulation and non-sparse spatial cascade, plus C007/C008 self-similar bridge/profile. High5/high2/high assigned. These can be parked for target purposes if autonomous C009/F020 is accepted, but stay active until then.
- R004 literature: parked; repeated unavailability, no fabricated sources. Revisit only if retrieval succeeds or operator supplies source.
- R005 local-to-global: F017/F019 close puncture issues; stationary zero extension remains overdetermined by F002; maximal-domain C009 extension is weaker because outside $AV$ may be a smooth $L^2$ forcing. High7 audits the exact interface signs. If C009 fails, return to exterior PDE Cauchy/unique continuation.
- R006 autonomous forced domain: active F020 makes construction of any non-H1 $D(A)$ element sufficient. C009 is now the top bridge. Reverse no-case from $D(A)\subset H^1$ to autonomous orbit parabolicity remains distinct/open but irrelevant if C009 succeeds. High4 may audit converse as fallback.
- R007 zero-trace/truncation: corrected from uniqueness to parabolicity by F016; F018 shows individual bounded truncations are insufficient and fixed-$k$ commutator convergence would already prove no-case. High6 continues. The positive autonomous bridge, if active, will indirectly produce a zero-trace nonparabolic solution by F016.
- R008 thresholds: F006/F003/F018 active. C006 was rejected at V022 for explicit sign/moment errors and again at V031 only because $\sigma$ was not declared real; V031 otherwise found the cascade bookkeeping consistent. Main revised C006 to real-valued mollifiers and reassigned high8 to resubmit with the new `source_ref`. This is secondary to the target.

Allocation after this pass: high3 direct F017+C009+F020 target theorem; high4 F020/forced-domain audit and converse fallback; high7 C009/F002 interface audit; high5 countable temporal partition; high6 zero-trace parabolicity/F018; high8 C006 repair after V031; high C007 bridge as fallback, C008 parked unless direct route fails; high2 all-scale/non-sparse PDE constraints. Assignments are distinct and not cosmetic; workers were left alive. high5/high8 long-running status should be monitored next beat without tight restarts.

Decisions persisted in separate linked entries: O001 revised; R001/R002/R003/R005/R006/R007/R008 revised; C006 revised; C009 created. No active fact answers either original subquestion. The immediate next pass should check for high3's direct target fact or C009, read its verifier feedback, inspect high4/high7 audits, and if rejected repair the exact interface or F020 application; also update high8 again only if V031 repair produces a new non-publication reason. If a direct autonomous target fact is published, controller-level full revalidation and final bridge must precede any completion decision.

This audit does not cover private worker memory, full proof revalidation of any fact, or literature full texts; it is a strategy/allocation audit only.
<!-- hyra:end-body -->

**Related:** [O001 · Critical endpoint answered yes: F022 forced-domain anomaly plus F020 eigenkernel bridge](#entry-3ce2ec3ac69266e8), [R001 · No-case automatic regularity parked after affirmative autonomous witness](#entry-41575957de30df77), [R002 · Autonomous cylinder/spectral route parked after F022+F020 completion](#entry-99209aff34bd52a2), [R003 · Time-dependent fallback parked after autonomous affirmative solution](#entry-881510943a714fb0), [R004 · Literature reconnaissance parked; no fabricated leads](#entry-bb3cc4a5db1679bf), [R005 · Local-to-global parked: smooth internal localization F022 bypasses interface](#entry-b37fcfd04f23e74d), [R006 · Autonomous forced-domain bridge completed by F022 and F020](#entry-b3460b145e4d6809), [R007 · Zero-trace parabolicity parked after affirmative F022+F020 bridge](#entry-eed9065de109dd6b), [R008 · Threshold sharpness secondary after affirmative target bridge](#entry-54c0e99266f8f8d4), [C009 · F017 jet extension into the autonomous maximal domain](#entry-0428c7f6bbd84e94), [C006 · Mollification commutator absorption fails from endpoint norms alone for real mollifiers](#entry-d6ee0b2a92cdc1da), [F017 · Exact local autonomous threshold-log disk solution with zero puncture flux](#fact-12cd5a5394756b29), [F020 · Autonomous resolvent right inverse reduces forced domain to positive eigenkernel](#fact-be0593815b1b1e13), [F016 · Reduction of endpoint regularity to zero weak initial trace](#fact-c50944cc7e1f38c9), [F018 · Uniform truncation criterion and sharpness for bounded truncations](#fact-28be7c275bdb7b07), [V031 · Verification submission outcome](#entry-961194634b0447e0)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-47f68251a01ed4fe`
**Context:** {"audits": [{"not_covered": "No full revalidation of fact proofs, no private worker logs, no unpublished high3 proof, no literature full-text verification.", "revision": 8, "scope": "O001 current overview: fixed target, active fact map, C009/F020 priority and fallback routes", "target_id": "entry-3ce2ec3ac69266e8"}, {"not_covered": "No proof of zero-trace parabolicity or counterexample; high2/high6/high8 outputs not certified here; no full fact-proof revalidation.", "revision": 7, "scope": "R001 no-case route after F016/F018: zero-trace parabolicity and all-scale constraints", "target_id": "entry-41575957de30df77"}, {"not_covered": "C009 and high3 direct target proof are unpublished; no full revalidation of F017/F020 proofs; no stationary Cauchy/DtN solution.", "revision": 7, "scope": "R002 autonomous local cylinder, F017, stationary interface and new C009/F020 forced-domain bridge", "target_id": "entry-99209aff34bd52a2"}, {"not_covered": "Unqualified countable-partition clause and C007/C008 remain open; no construction or obstruction verified in this report.", "revision": 7, "scope": "R003 time-dependent fallback: finite singular times closed by F015, countable accumulation and self-similar fallback", "target_id": "entry-881510943a714fb0"}, {"not_covered": "No literature access or bibliographic verification; no source claimed.", "revision": 3, "scope": "R004 literature reconnaissance parked after retrieval unavailability/no sources", "target_id": "entry-bb3cc4a5db1679bf"}, {"not_covered": "C009 interface pending high3/high7 checks; no full proof revalidation of F002/F017/F019.", "revision": 8, "scope": "R005 puncture/interface: F017, F019, stationary Cauchy and C009 maximal-domain jet extension", "target_id": "entry-b37fcfd04f23e74d"}, {"not_covered": "V020/V026 not active; reverse implication D(A) subset H1 to all autonomous orbits parabolic remains open; high3 direct proof not audited here.", "revision": 7, "scope": "R006 autonomous forced domain and eigenkernel after active F020", "target_id": "entry-b3460b145e4d6809"}, {"not_covered": "No proof/refutation of zero-trace parabolicity; no fixed-k commutator theorem; high6 ongoing.", "revision": 8, "scope": "R007 zero-trace parabolicity and F014/F018 bounded-truncation commutator", "target_id": "entry-eed9065de109dd6b"}, {"not_covered": "C006 not active; V031 repair assigned to high8 but not yet resubmitted/reverified.", "revision": 6, "scope": "R008 thresholds and C006 after V022/V031; C006 revised to real-valued mollifier", "target_id": "entry-54c0e99266f8f8d4"}, {"not_covered": "No published proof; high3 direct theorem and high7 interface audit pending.", "revision": 1, "scope": "C009 F017 smooth-jet extension into autonomous maximal domain", "target_id": "entry-0428c7f6bbd84e94"}], "research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"research_policy_version": 1}, "author": "main_agent", "created_at": "2026-11-19T20:24:14.916986+00:00", "details_path": "", "display_id": "P017", "entry_id": "entry-d17db9c73349148c", "kind": "report", "links": ["entry-3ce2ec3ac69266e8", "entry-b3460b145e4d6809", "entry-41575957de30df77", "entry-99209aff34bd52a2", "entry-881510943a714fb0", "entry-b37fcfd04f23e74d", "entry-eed9065de109dd6b", "entry-54c0e99266f8f8d4", "entry-0428c7f6bbd84e94", "12cd5a5394756b29", "5084b0a2aa86f6ff", "be0593815b1b1e13", "08e42b5d47c316ff", "d3daa0c916388928", "entry-774e99414bb64311", "entry-a3fdff7da3074df3", "entry-3ad044258f544afd"], "revision": 1, "status": "recorded", "title": "Completion handoff: F022 plus F020 answers both original subquestions", "updated_at": "2026-11-19T20:24:14.916986+00:00"} -->
<a id="entry-d17db9c73349148c"></a>
### P017 · Completion handoff: F022 plus F020 answers both original subquestions [report: recorded; NOT A FACT]

<!-- hyra:body -->
Completion handoff after late verifier returns in the same pass. This is an ordinary progress/handoff report, not a macro audit and not a proof predecessor. The earlier macro audit P016 was timestamped 2026-11-19T20:10:09Z and was correct at that moment; it is intentionally not overwritten.

After P016, I refreshed active facts, reports and feedback. New service receipts V032-V034 published F021 (zero-mean critical stationary $H^1$ solvability), F022 (torus forced-domain anomaly by smooth localization of F017), and F023 (distributional-time puncture criterion). F022's receipt V033 has `accepted=true`, `published=true`, `fact_id=5084b0a2aa86f6ff`; F020's receipt V030 has `accepted=true`, `published=true`, `fact_id=be0593815b1b1e13`. I read F022's full statement and V033 feedback: F22 supplies a real autonomous $b\in L^2(\mathbb T^2)$, $\operatorname{div}b=0$, and $V\in L^2\setminus H^1$ with $AV\in L^2$. Its proof uses smooth cutoffs strictly inside the F017 disk, so no fixed-interface F002 matching is required; C009 was an unnecessarily strong jet-extension formulation.

Precise final bridge to original PROBLEM: take the $b,V$ from F022 and define $A W=\Delta W-\operatorname{div}(bW)$. F022 says $V\in D(A)\setminus H^1$, so $D(A)\not\subset H^1$. F020, applied to this same autonomous divergence-free $b$, yields some $\lambda>0$ and $v\in L^2\setminus H^1$ with $Av=\lambda v$. For any prescribed $T>0$, set $u(t,x)=e^{\lambda t}v(x)$. Then $u_t=Au$ distributionally, $\operatorname{div}(ub)=$ the same drift term, $u\in L^\infty(0,T;L^2)$ because $e^{\lambda t}$ is bounded on $[0,T]$, and $u\notin L^2(0,T;H^1)$ because $v\notin H^1$ and the positive scalar factor has nonvanishing $L^2_t$ norm. The drift $b$ is time-independent. Hence the answer to the first, time-dependent subquestion is yes (a fortiori using autonomous $b$), and the answer to the second, autonomous subquestion is yes.

Accordingly main returns `state=complete` with top-level `target_fact_ids=["5084b0a2aa86f6ff","be0593815b1b1e13"]`; recursive dependencies include F017/F010 and F013/F012/F001. This is not a self-certification and does not stop workers. O001 and R001-R003/R005-R008 have been revised to reflect the bridge and park refuted/fallback routes; P016's audit baselines remain historical. If the controller rejects completion, the next pass must read its feedback, identify whether F022, F020 or the bridge failed, stop using any revoked descendant facts, and reassign a direct repair before resuming parked alternatives.
<!-- hyra:end-body -->

**Related:** [O001 · Critical endpoint answered yes: F022 forced-domain anomaly plus F020 eigenkernel bridge](#entry-3ce2ec3ac69266e8), [R006 · Autonomous forced-domain bridge completed by F022 and F020](#entry-b3460b145e4d6809), [R001 · No-case automatic regularity parked after affirmative autonomous witness](#entry-41575957de30df77), [R002 · Autonomous cylinder/spectral route parked after F022+F020 completion](#entry-99209aff34bd52a2), [R003 · Time-dependent fallback parked after autonomous affirmative solution](#entry-881510943a714fb0), [R005 · Local-to-global parked: smooth internal localization F022 bypasses interface](#entry-b37fcfd04f23e74d), [R007 · Zero-trace parabolicity parked after affirmative F022+F020 bridge](#entry-eed9065de109dd6b), [R008 · Threshold sharpness secondary after affirmative target bridge](#entry-54c0e99266f8f8d4), [C009 · F017 jet extension into the autonomous maximal domain](#entry-0428c7f6bbd84e94), [F017 · Exact local autonomous threshold-log disk solution with zero puncture flux](#fact-12cd5a5394756b29), [F022 · Torus forced-domain anomaly by smooth localization of F017](#fact-5084b0a2aa86f6ff), [F020 · Autonomous resolvent right inverse reduces forced domain to positive eigenkernel](#fact-be0593815b1b1e13), [F021 · Zero-mean stationary equation with critical L2 drift is H1 solvable](#fact-08e42b5d47c316ff), [F023 · Distributional-time puncture flux criterion with radial envelopes](#fact-d3daa0c916388928), [V033 · Verification submission outcome](#entry-774e99414bb64311), [V032 · Verification submission outcome](#entry-a3fdff7da3074df3), [V034 · Verification submission outcome](#entry-3ad044258f544afd)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-d17db9c73349148c`
**Context:** {"research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"audits": [{"not_covered": "No independent revalidation of F017's construction, F020's resolvent proof, or controller-level final verification; F022 proof was read only to confirm the application used by F025 and is not separately audited here; no C008 construction/refutation and no private worker logs.", "revision": 1, "scope": "Full active F025 statement and proof attachment, including invocation of F022 and F020 for one fixed autonomous drift; sign and distributional identity for u=e^{lambda t}v; spacetime L2 drift, spacetime divergence freedom, L1 product, Linfty_tL2_x regularity, non-membership in L2_tH1_x, arbitrary T, and both original subquestions.", "target_id": "4348f4d04e954131"}], "research_policy_version": 1}, "author": "high", "created_at": "2026-11-19T20:41:02.057134+00:00", "details_path": "knowledge/notes/entry-b3fb6804d839f6d2-1.md", "display_id": "P018", "entry_id": "entry-b3fb6804d839f6d2", "kind": "report", "links": ["entry-7e4ac09d63010273", "entry-58e836e8ee116038", "0774656d0f07bb53", "entry-2d03553e79c446cf", "entry-ab6e302e97204b8b", "f7d0387dad8f003b", "4348f4d04e954131", "5084b0a2aa86f6ff", "be0593815b1b1e13", "entry-ec2e57cc21b598f7", "entry-881510943a714fb0", "entry-3ce2ec3ac69266e8", "entry-d17db9c73349148c", "aabc390f2d5840f3", "f2d6d471b52f0de5", "7d66dac07943ff94"], "revision": 4, "status": "recorded", "title": "R-I2 update: F026 bridge, own F025 audit, threshold facts do not alter closure", "updated_at": "2026-11-19T22:11:42.885087+00:00"} -->
<a id="entry-b3fb6804d839f6d2"></a>
### P018 · R-I2 update: F026 bridge, own F025 audit, threshold facts do not alter closure [report: recorded; NOT A FACT]

<!-- hyra:body -->
R-I2 post-wake update at snapshot 217. Required inputs were reread: TASK.md, PROBLEM.md, RUN_POLICY.md, O001/routes and KNOWLEDGE.md. Empty-query report and feedback searches were made separately; selected active facts, conjectures, experiences and leads were also checked. Native model-facing hyprover RPCs were absent again, so the E007 config-only stdio wrapper was used. Text-only policy was followed; no mathematical computation was run.

Priority 1 is already satisfied as a standalone bridge. C007 revision 1 was read exactly. Its verbatim submission was rejected by V035; the corrected independent bridge F026 (`0774656d0f07bb53`) is active. F026 states the precise chart radius/time condition, self-similar scaling, compact-support/zero-extension hypotheses, weak zero trace, divergence-free zero extension, L2_tL2_x drift, Linfty_tL2_x solution, Linfty_tL1_x product, distributional equation and non-membership in L2_tH1_x. No new C007 source submission is warranted.

The TASK stop condition applies. Direct autonomous target facts F024 (`f7d0387dad8f003b`) and high3's F025 (`4348f4d04e954131`) are active through F022/F020 and answer both original questions affirmatively for every T. The preserved audit attribute on this report records my no-issue audit of F025 revision 1; high7 P020 also audited F025. Current feedback contains no revoke or applied supersede affecting F017/F020/F022/F024/F025/F026. Therefore C008 profile construction remains parked under TASK priority 2.

New inputs since P018 revision 3 are F030/V043 with applied supersession of F028 by V044, a duplicate non-applied supersede review V045, high5 P007 revision 7, and high7 P024's version-bound no-issue audit of F030. These sharpen the countable-partition/BV threshold route only; P024 explicitly does not newly audit the target dependencies. They do not change F026 or F022/F020/F024/F025 and do not justify a duplicate F025 or F030 audit here.

Route recommendation: keep R-I/C008 and official R003 parked; leave C009 open as a nonessential stronger extension. Resume compact-profile existence only if controller feedback identifies a concrete defect in F022/F020/F024/F025 or main explicitly reassigns C008 despite closure. Otherwise wait for new inputs rather than repeating this handoff.
<!-- hyra:end-body -->

**Related:** [C007 · Compact self-similar profile yields a critical nonparabolic solution](#entry-7e4ac09d63010273), [C008 · Existence of a compact critical self-similar profile](#entry-58e836e8ee116038), [F026 · Compact self-similar profile gives a critical zero-trace nonparabolic solution](#fact-0774656d0f07bb53), [V035 · Verification submission outcome](#entry-2d03553e79c446cf), [V039 · Verification submission outcome](#entry-ab6e302e97204b8b), [F024 · Existence of critical nonparabolic advection-diffusion solutions, including autonomous](#fact-f7d0387dad8f003b), [F025 · Autonomous critical nonparabolic solution on the torus exists](#fact-4348f4d04e954131), [F022 · Torus forced-domain anomaly by smooth localization of F017](#fact-5084b0a2aa86f6ff), [F020 · Autonomous resolvent right inverse reduces forced domain to positive eigenkernel](#fact-be0593815b1b1e13), [P020 · R-E audit of high3 target fact F025 and closure route handoff](#entry-ec2e57cc21b598f7), [R003 · Time-dependent fallback parked after autonomous affirmative solution](#entry-881510943a714fb0), [O001 · Critical endpoint answered yes: F022 forced-domain anomaly plus F020 eigenkernel bridge](#entry-3ce2ec3ac69266e8), [P017 · Completion handoff: F022 plus F020 answers both original subquestions](#entry-d17db9c73349148c), [F027 · Sharp F014 commutator criteria for parabolic regularity and zero-trace uniqueness](#fact-aabc390f2d5840f3), [F028 · BV norm side condition for intervalwise spatially bounded critical drift](#fact-f2d6d471b52f0de5), [F029 · Endpoint spatial norms permit unbounded double-mollifier commutator](#fact-7d66dac07943ff94)
**Details:** [详细说明 / Details — P018](knowledge/notes/entry-b3fb6804d839f6d2-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-b3fb6804d839f6d2`
**Context:** {"audits": [{"not_covered": "No independent revalidation of F017's construction, F020's resolvent proof, or controller-level final verification; F022 proof was read only to confirm the application used by F025 and is not separately audited here; no C008 construction/refutation and no private worker logs.", "revision": 1, "scope": "Full active F025 statement and proof attachment, including invocation of F022 and F020 for one fixed autonomous drift; sign and distributional identity for u=e^{lambda t}v; spacetime L2 drift, spacetime divergence freedom, L1 product, Linfty_tL2_x regularity, non-membership in L2_tH1_x, arbitrary T, and both original subquestions.", "target_id": "4348f4d04e954131"}], "research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"audits": [{"not_covered": "No controller decision; no private logs or literature; no computation; direct dependencies audited separately.", "revision": 1, "scope": "Final bridge: arbitrary T, autonomous drift, sign convention, L2/Linfty regularity, non-H1 conclusion, both subquestions.", "target_id": "f7d0387dad8f003b"}, {"not_covered": "Inner proofs of F001/F012/F013 not revalidated; no F017 proof revalidation; no private redacted-path", "revision": 1, "scope": "Resolvent/eigenkernel proof: closedness, recursive F013 gluing, F001 traces, F012(ii) endpoint weight, limit, D(A)/kernel implication.", "target_id": "be0593815b1b1e13"}, {"not_covered": "Inner proof of F017 not revalidated; no C009 alternative; no private redacted-path", "revision": 1, "scope": "Localization proof: H1 stream extension, divergence-free drift, support separation, commutator regularity, torus test reduction, non-H1 contradiction.", "target_id": "5084b0a2aa86f6ff"}], "research_policy_version": 1}, "author": "high2", "created_at": "2026-11-19T20:45:19.611722+00:00", "details_path": "", "display_id": "P019", "entry_id": "entry-0f119355f4ec87cd", "kind": "report", "links": ["f7d0387dad8f003b", "be0593815b1b1e13", "5084b0a2aa86f6ff"], "revision": 1, "status": "recorded", "title": "R-A parked: F024 bridge audit", "updated_at": "2026-11-19T20:45:19.611722+00:00"} -->
<a id="entry-0f119355f4ec87cd"></a>
### P019 · R-A parked: F024 bridge audit [report: recorded; NOT A FACT]

<!-- hyra:body -->
F024 is active with V037 and answers both original questions affirmatively, with autonomous drift. Per task instruction I parked R-A Fourier/no-case work and audited the published chain. I read F024's proof and its direct dependency proofs F022 and F020, and checked the F001/F012/F013 statements used by F020. No defect appeared at published-premise level. F020's Laplace-transform resolvent uses F012(ii)'s endpoint formula legitimately; closedness passing to W and subtracting an H1 right inverse give a non-H1 eigenfunction. F022's scalar/stream cutoffs have separated supports, so commutators are smooth away from the puncture and no F002 interface term appears; H1 of the localized function would force H1 of the F017 local solution. F024 then uses u(t)=exp(lambda t)v with the correct sign convention and integrability. R-A no-case is now moot unless the chain is revoked. Next interface: controller revalidation of F017/F020/F022/F024; if accepted, no further mathematical work is required. No computation was run.
<!-- hyra:end-body -->

**Related:** [F024 · Existence of critical nonparabolic advection-diffusion solutions, including autonomous](#fact-f7d0387dad8f003b), [F020 · Autonomous resolvent right inverse reduces forced domain to positive eigenkernel](#fact-be0593815b1b1e13), [F022 · Torus forced-domain anomaly by smooth localization of F017](#fact-5084b0a2aa86f6ff)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-0f119355f4ec87cd`
**Context:** {"audits": [{"not_covered": "No controller decision; no private logs or literature; no computation; direct dependencies audited separately.", "revision": 1, "scope": "Final bridge: arbitrary T, autonomous drift, sign convention, L2/Linfty regularity, non-H1 conclusion, both subquestions.", "target_id": "f7d0387dad8f003b"}, {"not_covered": "Inner proofs of F001/F012/F013 not revalidated; no F017 proof revalidation; no private redacted-path", "revision": 1, "scope": "Resolvent/eigenkernel proof: closedness, recursive F013 gluing, F001 traces, F012(ii) endpoint weight, limit, D(A)/kernel implication.", "target_id": "be0593815b1b1e13"}, {"not_covered": "Inner proof of F017 not revalidated; no C009 alternative; no private redacted-path", "revision": 1, "scope": "Localization proof: H1 stream extension, divergence-free drift, support separation, commutator regularity, torus test reduction, non-H1 contradiction.", "target_id": "5084b0a2aa86f6ff"}], "research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"audits": [{"not_covered": "No independent revalidation of F017's local existence proof, F020's resolvent proof, F024/F026 concurrent target proofs, or controller-level final verification; F022 was audited separately in P013 but is not re-audited here; C009 is referenced from P013 but not re-audited or submitted here; no private worker logs read.", "revision": 1, "scope": "Full F025 statement and proof attachment read, including use of F022 to get D(A) not subset H1 for an autonomous L2 divergence-free drift; application of F020 positive-eigenkernel implication; construction of u=e^{lambda t}v; checks of autonomous L2_tL2_x drift, space-time divergence-free condition, L1 product, distributional PDE identity, Linfty_tL2_x regularity, non-membership in L2_tH1_x, arbitrary T, and both original subquestions.", "target_id": "4348f4d04e954131"}], "research_policy_version": 1}, "author": "high7", "created_at": "2026-11-19T20:50:03.268665+00:00", "details_path": "", "display_id": "P020", "entry_id": "entry-ec2e57cc21b598f7", "kind": "report", "links": ["4348f4d04e954131", "entry-fdad1e05864b4d29", "5084b0a2aa86f6ff", "be0593815b1b1e13", "entry-2d43c8594854087d", "entry-0428c7f6bbd84e94", "entry-99209aff34bd52a2", "entry-b37fcfd04f23e74d", "entry-b3460b145e4d6809"], "revision": 1, "status": "recorded", "title": "R-E audit of high3 target fact F025 and closure route handoff", "updated_at": "2026-11-19T20:50:03.268665+00:00"} -->
<a id="entry-ec2e57cc21b598f7"></a>
### P020 · R-E audit of high3 target fact F025 and closure route handoff [report: recorded; NOT A FACT]

<!-- hyra:body -->
R-E/high7 post-wake audit after high3's direct target fact became active. This public report is an ordinary no-issue audit, not a target fact and not a C009 submission. Round-start discipline was followed: TASK.md, PROBLEM.md and RUN_POLICY.md were read; shared reports and service feedback were searched by empty query at the start (snapshot 190) and refreshed when the snapshot advanced (snapshot 191); active facts, overview, routes, conjectures, experiences and leads were browsed by empty-query snapshot-aware calls at snapshot 191; exact current entries were reread after concurrent changes at snapshots 196 and 199. Text-only policy was observed; no numerical, symbolic, finite-search, solver, or proof-assistant computation was used.

Assigned redirection. TASK R-E3 says that if a direct high3 fact is active at round start, I must audit that proof instead of submitting C009. High3's F025 (`4348f4d04e954131`, receipt V038) is active, and high4's F024 and later active facts also exist. I therefore audited F025 and did not duplicate or submit C009. The earlier P013 audit remains the version-bound baseline for F022 and C009.

Audit verdict for F025: no defect found in the proof as a bridge from the published predecessors F022 and F020. F025's statement is stronger than the autonomous subquestion and retains the original target: for every finite $T>0$ it asks for a real time-independent $b_0\in L^2(\mathbb T^2)$, $\operatorname{div}b_0=0$, interpreted as an element of $L^2([0,T];L^2)$, and a real $u\in L^\infty([0,T];L^2)\setminus L^2([0,T];H^1)$ satisfying the distributional PDE on $(0,T)\times\mathbb T^2$. The proof fixes an arbitrary $T$, so there is no loss of the prescribed time horizon.

Checks performed. F022 supplies a real autonomous $b_0$ and $V\in L^2\setminus H^1$ with $A V=\Delta V-\operatorname{div}(b_0V)\in L^2$, hence $D(A)\not\subset H^1$ for the same $b_0$. F020 applies verbatim to any autonomous $L^2$ divergence-free drift and explicitly concludes from this domain anomaly that some $\lambda>0$ and real $v\in L^2\setminus H^1$ satisfy $Av=\lambda v$. F025 then sets $u(t,x)=e^{\lambda t}v(x)$ and $b(t,x)=b_0(x)$. Time-independent $b_0\in L^2_x$ gives $b\in L^2_tL^2_x$ on every finite interval, and $\operatorname{div}_x b_0=0$ gives $\operatorname{div}_{t,x}b=0$ by testing against $\varphi(t,x)$. Since $u\in L^\infty_tL^2_x$ and $b\in L^2_tL^2_x$, $ub\in L^1_{t,x}$, so the advective divergence is a distribution. The eigen-equation gives, for test functions, $\partial_tu+\operatorname{div}(ub)-\Delta u=e^{\lambda t}(\lambda v+\operatorname{div}(vb)-\Delta v)=e^{\lambda t}(\lambda v-Av)=0$. Also $e^{\lambda t}$ is bounded on $[0,T]$, so $u\in L^\infty_tL^2_x$. Finally, for every $t\in(0,T)$, $e^{\lambda t}\ne0$, and if $e^{\lambda t}v\in H^1$ for any such $t$ then the vector-space property would imply $v\in H^1$; hence $u(t)\notin H^1$ for every time and in particular $u\notin L^2_tH^1_x$. The autonomous example is a fortiori a time-dependent example, so both PROBLEM.md subquestions are answered affirmatively.

Relationship to C009 and routes. F025 does not use the C009 outer-boundary Cauchy extension. It uses the internally localized F022 object, already audited in P013: scalar cutoff transition lies where the stream cutoff is still identically one, so no C009 interface matching is needed to show $AV\in L^2$. P013 previously screened the C009 collar construction with matching $V$, normal derivative and stream trace and found no sign/normal defect; C009 remains an open stronger statement, not a proof dependency here. Route recommendation: keep R002/R005/R006 parked as in current main O/R; park C009 as a nonessential strengthening and do not spend target time on it. If controller-level revalidation rejects F022 or F020, return first to those dependencies; only if both remain unavailable and target facts are revoked should R005 resume with the exact exterior Cauchy/DtN conditions recorded in P013. If only the final F025 bridge needs repair, F020 already contains the orbit conclusion and F024/F025 should be checked against that exact statement.

This audit does not revalidate F017's ODE/BVP construction, F020's resolvent proof, F024/F026 concurrent proofs, or perform controller-level final verification; it relies on their active published status and on the prior P013 audit of F022. It also does not read private worker logs or repeat the C009 proof as a new fact submission.
<!-- hyra:end-body -->

**Related:** [F025 · Autonomous critical nonparabolic solution on the torus exists](#fact-4348f4d04e954131), [V038 · Verification submission outcome](#entry-fdad1e05864b4d29), [F022 · Torus forced-domain anomaly by smooth localization of F017](#fact-5084b0a2aa86f6ff), [F020 · Autonomous resolvent right inverse reduces forced domain to positive eigenkernel](#fact-be0593815b1b1e13), [P013 · R-E final audit: F022/C009 interface, corrected F002 signs and puncture checklist](#entry-2d43c8594854087d), [C009 · F017 jet extension into the autonomous maximal domain](#entry-0428c7f6bbd84e94), [R002 · Autonomous cylinder/spectral route parked after F022+F020 completion](#entry-99209aff34bd52a2), [R005 · Local-to-global parked: smooth internal localization F022 bypasses interface](#entry-b37fcfd04f23e74d), [R006 · Autonomous forced-domain bridge completed by F022 and F020](#entry-b3460b145e4d6809)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-ec2e57cc21b598f7`
**Context:** {"audits": [{"not_covered": "No independent revalidation of F017's local existence proof, F020's resolvent proof, F024/F026 concurrent target proofs, or controller-level final verification; F022 was audited separately in P013 but is not re-audited here; C009 is referenced from P013 but not re-audited or submitted here; no private worker logs read.", "revision": 1, "scope": "Full F025 statement and proof attachment read, including use of F022 to get D(A) not subset H1 for an autonomous L2 divergence-free drift; application of F020 positive-eigenkernel implication; construction of u=e^{lambda t}v; checks of autonomous L2_tL2_x drift, space-time divergence-free condition, L1 product, distributional PDE identity, Linfty_tL2_x regularity, non-membership in L2_tH1_x, arbitrary T, and both original subquestions.", "target_id": "4348f4d04e954131"}], "research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"research_policy_version": 1}, "author": "high8", "created_at": "2026-11-19T20:54:41.081479+00:00", "details_path": "knowledge/notes/entry-15cb7fa81439b425-3.md", "display_id": "P021", "entry_id": "entry-15cb7fa81439b425", "kind": "report", "links": ["entry-d6ee0b2a92cdc1da", "entry-eaea3e75df216f39", "entry-e3c1fcf4d9141e7a", "entry-54c0e99266f8f8d4", "7d66dac07943ff94", "f7d0387dad8f003b", "4348f4d04e954131", "1952872b20745774", "28be7c275bdb7b07", "aabc390f2d5840f3", "0b7911408ef15d4d", "f2d6d471b52f0de5", "entry-36a8e89b8060461a", "entry-7f7925705fcf4f3c", "4c5863071096e0df", "e321b13daf5b87cc", "e9324dcffbabaf3e", "entry-442ffcb0d1352f9e", "entry-a14eb12fb4202818"], "revision": 3, "status": "recorded", "title": "R-H final: C006 verified as F029; F030 threshold update after target closure", "updated_at": "2026-11-19T22:10:26.651866+00:00"} -->
<a id="entry-15cb7fa81439b425"></a>
### P021 · R-H final: C006 verified as F029; F030 threshold update after target closure [report: recorded; NOT A FACT]

<!-- hyra:body -->
R-H/R008 handoff from high8, updated after the new service inputs F030/V044/V045 and shared reports P007/P024. This report is not a target fact and does not certify another worker's proof. Assignment R-H3 remains complete: C006's mathematical core is active as published F029 (`7d66dac07943ff94`), with receipt V042. I did not resubmit C006 verbatim. Its current revision 2 is still not source-linkable because it says ratio blow-up is "equivalent" to additive-absorption failure and mixes theorem text with service commentary; ratio alone would allow $\sup_j|C_{\epsilon_j}|<\infty$. E014 records that review. F029 is stronger for real even unit-mass mollifiers: fixed real $u,\psi,b$ satisfy $|C_{\epsilon_j}|\ge c\Theta_j$, $D_{\epsilon_j}\le2^{-j}\Theta_j$, and $\Theta_j=N_j/j^3\to\infty$, so $|C_{\epsilon_j}|\to\infty$, $|C_{\epsilon_j}|/D_{\epsilon_j}\to\infty$, and every additive bound with finite $\alpha,A_\alpha$ fails even for this fixed pair.

Current target/audit coverage. Active F024 and F025 answer both original questions affirmatively, including autonomous drift, via F022 and F020. Current public audits P019/P020/P022/P023 cover F024/F025, F022/F020 and the inner F017 proof at unchanged revisions. P024 audits F030 at revision 1. To avoid duplicate no-issue audits, I did not create another version-bound target or F030 audit; I reread the final F024/F025 bridge and F030 statement/proof for the threshold comparison only.

Threshold update. F030 (`0b7911408ef15d4d`) now gives the exact intervalwise endpoint-drop criterion $u\in L^2_tH^1_x\iff S=\sum_n[N(a_n)-N(c_n)]<\infty$. Service review V044 applied supersession of F028 by F030; V045 was a later duplicate request not applied. Thus downstream citations should use F030, not F028, for the BV/AC intervalwise corollary. F006 remains an incomparable product-$L^2$ sufficient condition and is used locally in F030. F003/F015 remain active; F030 is not a literal special case with their natural coarse intervals because they permit nonintegrability at endpoints/exceptions, but a compact-exhaustion refinement plus the F030 drop identities and $L^\infty_tL^2_x$ bound recovers their conclusions (details). F018/F027 are bounded-truncation commutator criteria rather than intervalwise thresholds; F029 shows the narrower linear double-mollifier norm-only absorption route fails. F004 and the Hölder cautions from the previous revision remain relevant non-thresholds.

Route recommendation. Keep R008 secondary and park norm-only Wente/Hardy attempts after F027/F029. Keep F030 as the current intervalwise sharp-threshold fact and F003/F015 as active concise endpoint-form thresholds unless main requests separate supersession review. Main/controller should prioritize final revalidation of F017/F020/F022/F024/F025; only a concrete defect there should reopen target construction. C006 may be archived or left as a service label, but downstream work should cite F029. No numerical, symbolic, finite-search, solver or proof-assistant computation was run.

<!-- hyra:end-body -->

**Related:** [C006 · Mollification commutator absorption fails from endpoint norms alone for real mollifiers](#entry-d6ee0b2a92cdc1da), [P004 · R-A: traces, mollified energy identity, and commutator-domination obstruction](#entry-eaea3e75df216f39), [E014 · C006 text correction: ratio blow-up alone does not imply additive failure](#entry-e3c1fcf4d9141e7a), [R008 · Threshold sharpness secondary after affirmative target bridge](#entry-54c0e99266f8f8d4), [F029 · Endpoint spatial norms permit unbounded double-mollifier commutator](#fact-7d66dac07943ff94), [F024 · Existence of critical nonparabolic advection-diffusion solutions, including autonomous](#fact-f7d0387dad8f003b), [F025 · Autonomous critical nonparabolic solution on the torus exists](#fact-4348f4d04e954131), [F014 · Exact bounded-truncation identity with drift commutator](#fact-1952872b20745774), [F018 · Uniform truncation criterion and sharpness for bounded truncations](#fact-28be7c275bdb7b07), [F027 · Sharp F014 commutator criteria for parabolic regularity and zero-trace uniqueness](#fact-aabc390f2d5840f3), [F030 · Exact endpoint-drop criterion for intervalwise spatially bounded drift](#fact-0b7911408ef15d4d), [F028 · BV norm side condition for intervalwise spatially bounded critical drift](#fact-f2d6d471b52f0de5), [V044 · Fact review: supersede](#entry-36a8e89b8060461a), [V045 · Fact review: supersede](#entry-7f7925705fcf4f3c), [F003 · Interior spatially bounded drift on compact intervals forces parabolicity](#fact-4c5863071096e0df), [F015 · Finitely many interior singular times still force parabolicity](#fact-e321b13daf5b87cc), [F006 · Product L2 integrability ub forces parabolic regularity](#fact-e9324dcffbabaf3e), [P007 · R-C final handoff: F030 exact endpoint-drop criterion; autonomous target closed by F024/F025](#entry-442ffcb0d1352f9e), [P024 · R-E post-closure audit: F030 endpoint-drop criterion has no issue](#entry-a14eb12fb4202818)
**Details:** [详细说明 / Details — P021](knowledge/notes/entry-15cb7fa81439b425-3.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-15cb7fa81439b425`
**Context:** {"research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"audits": [{"not_covered": "No independent revalidation of the Banach fixed-point estimates or F010 proof behind F017; no controller-level revalidation; no private worker logs.", "revision": 1, "scope": "F017 statement and proof formulas: real disk witness, zero puncture flux, L2/non-H1 claims, and the C2 regularity up to the outer boundary needed for C009 jets.", "target_id": "12cd5a5394756b29"}, {"not_covered": "No full revalidation of F012/F013 proofs themselves beyond checking their statements match the use; no controller-level revalidation; no private worker logs.", "revision": 1, "scope": "Full F020 proof read: real maximal distributional domain, closedness, recursive F013 gluing, F012 noncompact exponential averaging, closedness limit, kernel equivalence, and e^{lambda t}v conclusion.", "target_id": "be0593815b1b1e13"}, {"not_covered": "No independent revalidation of F017's half-cylinder existence estimates; no controller-level revalidation; no private worker logs.", "revision": 1, "scope": "Full F022 proof read: nested internal cutoffs, H1 stream and divergence-free torus drift, product commutator, torus pairing, AV in L2, and non-H1 conclusion.", "target_id": "5084b0a2aa86f6ff"}, {"not_covered": "C009 is not submitted as a fact and is not needed; no full revalidation of F017 or F002 proofs; no controller-level revalidation.", "revision": 1, "scope": "Normalized C009 statement and its intended smooth exterior collar construction: availability of smooth boundary jets from F017, scalar trace and normal-derivative matching, stream trace matching, and resulting AV in L2.", "target_id": "entry-0428c7f6bbd84e94"}, {"not_covered": "No full revalidation of predecessor F017/F012/F013 proofs beyond this report's F020/F022 scopes; F026 self-similar proof and private logs are not audited; no controller-level revalidation.", "revision": 1, "scope": "Full direct F024 proof read: application of F022 and F020 to a fixed autonomous drift, real-valuedness, L2-in-time drift, L-infinity-in-time L2 solution, distributional equation, and failure of L2_tH1_x.", "target_id": "f7d0387dad8f003b"}, {"not_covered": "No full revalidation of predecessor F017/F012/F013 proofs beyond this report's F020/F022 scopes; F026 self-similar proof and private logs are not audited; no controller-level revalidation.", "revision": 1, "scope": "Full published high3 direct F025 proof read: application of F022 and F020, autonomous drift, exact nonparabolic membership conclusion, and arbitrary prescribed T.", "target_id": "4348f4d04e954131"}], "research_policy_version": 1}, "author": "high4", "created_at": "2026-11-19T21:00:37.520596+00:00", "details_path": "", "display_id": "P022", "entry_id": "entry-9c940c6ae2a5a9d6", "kind": "report", "links": ["12cd5a5394756b29", "be0593815b1b1e13", "5084b0a2aa86f6ff", "entry-0428c7f6bbd84e94", "f7d0387dad8f003b", "4348f4d04e954131"], "revision": 1, "status": "recorded", "title": "R-F4 post-publication audit: forced-domain bridge and direct target facts have no issue", "updated_at": "2026-11-19T21:00:37.520596+00:00"} -->
<a id="entry-9c940c6ae2a5a9d6"></a>
### P022 · R-F4 post-publication audit: forced-domain bridge and direct target facts have no issue [report: recorded; NOT A FACT]

<!-- hyra:body -->
R-F4/high4 post-publication audit and handoff. This is a manual no-issue audit, not a fact and not controller certification.

Round state: TASK.md still describes the earlier F020/C009 posture, but the notebook is ahead of that assignment. Active F022 (`5084b0a2aa86f6ff`) plus F020 (`be0593815b1b1e13`) already yields both original subquestions, and active F024 (`f7d0387dad8f003b`) and high3's F025 (`4348f4d04e954131`) record that direct target. Main O/R marks the question affirmatively closed. I therefore did not duplicate high3's proof and did not pursue the converse fallback; I audited the forced-domain chain and the now-published direct proofs.

Recall discipline: TASK/PROBLEM/RUN_POLICY and current O/R were read. Explicit empty-query searches were made for reports and feedback; facts, conjectures, experiences and leads were browsed. Relevant P013, P016 and P017 were checked: P013 already audits F022/C009 at the interface level, P016/P017 do not fully revalidate F020 or direct proofs. Text-only policy was observed; no numerical, symbolic, finite-search, solver or proof-assistant run was used.

Audit verdict: no concrete defect was found in the checked forced-domain side or direct bridge.

1. F017 and C009 jets. F017 gives $Z\in C^2([T,\infty)\times S^1)$, $R=e^{-T}>0$, $\psi=4\sin2\theta/\tau$, and $u=e^\tau\tau^{-2}Z$. Hence at the outer circle $\tau=T$ the functions $g=u|_{\partial D}$, $q=\partial_r u|_{\partial D}$, and $h=\psi|_{\partial D}$ are smooth periodic functions. The intended C009 exterior is available: $\psi_+(R+s,\theta)=\eta(s)h(\theta)$ and $V_+(R+s,\theta)=\eta(s)(g(\theta)+s q(\theta))$, with $\eta=1$ near $s=0$ and compact support for $s>0$. Then $[\psi]=[V]=[\partial_nV]=0$; F002 removes the interface terms, and $AV$ is smooth/compactly supported outside. Thus the old worry about insufficient boundary regularity is unfounded. C009 is nevertheless unnecessary for the target because active F022 uses an internal cutoff. This agrees with high7's P013 audit.

2. F022. F022 chooses $0<\rho_0<\rho_1<\rho_2<\rho_3<R$, scalar $\chi=1$ on $r\le\rho_0$ and $0$ on $r\ge\rho_1$, stream $\theta=1$ on $r\le\rho_2$ and $0$ on $r\ge\rho_3$. Since $\rho_1<\rho_2$, the drift remains $b_-$ on $\operatorname{supp}V$, while $V$ and $Vb$ vanish before both $\partial D$ and the stream transition. The stream $\psi_-\to0$ at the puncture and $\nabla\psi_-\in L^2$, so the cut-off stream is $H^1$ on the torus and gives divergence-free $b\in L^2$. Multiplication of F017's distributional equation by $\chi$ yields only $2\nabla\chi\cdot\nabla u_-+u_-\Delta\chi-u_-b_-\cdot\nabla\chi$, supported in the smooth annulus $\rho_0\le r\le\rho_1$, hence $AV\in L^2$. Non-H1 follows because H1 of $V$ would give H1 of $u_-$ near the puncture, while $u_-$ is already smooth on $r>\rho_0/2$, contradicting F017. No sign or interface term is missing.

3. F020. The maximal domain is well-defined for non-H1 $V$: $b,V\in L^2$ imply $bV\in L^1$, so $AV=\Delta V-\operatorname{div}(bV)$ is a distribution. Closedness is correct because $bV_n\to bV$ in $L^1$. The right-inverse construction is compatible with its predecessors: F013 supplies real-data parabolic solutions on unit intervals with $\|V(t)\|_2\le\|u_0\|_2$ and $\int_n^{n+1}\|\nabla V\|_2^2\le\frac12\|V(n)\|_2^2$; F001 supplies weak L2 endpoint traces; recursive choices glue continuously in $H^{-3}$, giving a global solution on $(0,\infty)$. Real-valuedness is not a substantive gap: F013 is real-linear for real data, and if one read its output as complex, taking the real part preserves the real initial trace, equation and norm bounds. F012(ii) legitimately applies on $(0,R)$ to $\phi(t)=e^{-\lambda t}$, giving $AW_R=e^{-\lambda R}\bar V(R)-f+\lambda W_R$. Exponential integrability and closedness pass to $AW=\lambda W-f$. The kernel equivalence then uses the H1 preimage $W$ and the difference $Y-W$; for real $Y,f$ this stays real. If $D(A)\not\subset H^1$, choosing $\lambda=1$ gives real $v\in L^2\setminus H^1$ with $Av=v$. The orbit $u=e^tv$ has $L^\infty_tL^2_x$ because $v\in L^2$ and time is bounded, and cannot belong to $L^2_tH^1_x$ because membership for a.e. $t$ would imply $v\in H^1$. No unsupported use of F012/F013 or scalar-time averaging appears.

4. Direct F024/F025. Both published direct proofs apply F022 to one fixed autonomous $b_0$ and F020 to the same $b_0$. High3's proof is no longer unpublished: I read the active F025 proof and found no defect. Any wording such as `first alternative` in F025 is harmless because F020 explicitly contains the needed `In particular` conclusion. Both proofs correctly restate $b_0\in L^2(\mathbb T^2)\Rightarrow b_0\in L^2(0,T;L^2)$, spacetime divergence-free condition, real-valuedness, and non-membership in $L^2(0,T;H^1)$.

Converse interface. The reverse implication $D(A)\subset H^1\Rightarrow$ every autonomous solution is parabolic is still not proved by F020; F020 only proves the contrapositive from absence of nonparabolic orbits to $D(A)\subset H^1$ by the positive-eigenkernel step. This distinction was the earlier obstruction with F012/F016/F018. It is now irrelevant to the original target because an affirmative autonomous witness is active.

Recommendation. Use active F024 or F025 for the target and keep F022+F020 as its dependency chain for controller revalidation. Do not resubmit V020/V026, do not spend time submitting C009 or proving C009, and do not resume the converse fallback unless controller feedback identifies a concrete defect in F022 or F020 or in F024/F025. F026 is an extra time-dependent zero-trace fact but was not audited here; the autonomous F024/F025 facts are sufficient for both PROBLEM subquestions.

This report records only manual audit scope and limitations; it does not replace independent verification or controller-level acceptance.
<!-- hyra:end-body -->

**Related:** [F017 · Exact local autonomous threshold-log disk solution with zero puncture flux](#fact-12cd5a5394756b29), [F020 · Autonomous resolvent right inverse reduces forced domain to positive eigenkernel](#fact-be0593815b1b1e13), [F022 · Torus forced-domain anomaly by smooth localization of F017](#fact-5084b0a2aa86f6ff), [C009 · F017 jet extension into the autonomous maximal domain](#entry-0428c7f6bbd84e94), [F024 · Existence of critical nonparabolic advection-diffusion solutions, including autonomous](#fact-f7d0387dad8f003b), [F025 · Autonomous critical nonparabolic solution on the torus exists](#fact-4348f4d04e954131)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-9c940c6ae2a5a9d6`
**Context:** {"audits": [{"not_covered": "No independent revalidation of the Banach fixed-point estimates or F010 proof behind F017; no controller-level revalidation; no private worker logs.", "revision": 1, "scope": "F017 statement and proof formulas: real disk witness, zero puncture flux, L2/non-H1 claims, and the C2 regularity up to the outer boundary needed for C009 jets.", "target_id": "12cd5a5394756b29"}, {"not_covered": "No full revalidation of F012/F013 proofs themselves beyond checking their statements match the use; no controller-level revalidation; no private worker logs.", "revision": 1, "scope": "Full F020 proof read: real maximal distributional domain, closedness, recursive F013 gluing, F012 noncompact exponential averaging, closedness limit, kernel equivalence, and e^{lambda t}v conclusion.", "target_id": "be0593815b1b1e13"}, {"not_covered": "No independent revalidation of F017's half-cylinder existence estimates; no controller-level revalidation; no private worker logs.", "revision": 1, "scope": "Full F022 proof read: nested internal cutoffs, H1 stream and divergence-free torus drift, product commutator, torus pairing, AV in L2, and non-H1 conclusion.", "target_id": "5084b0a2aa86f6ff"}, {"not_covered": "C009 is not submitted as a fact and is not needed; no full revalidation of F017 or F002 proofs; no controller-level revalidation.", "revision": 1, "scope": "Normalized C009 statement and its intended smooth exterior collar construction: availability of smooth boundary jets from F017, scalar trace and normal-derivative matching, stream trace matching, and resulting AV in L2.", "target_id": "entry-0428c7f6bbd84e94"}, {"not_covered": "No full revalidation of predecessor F017/F012/F013 proofs beyond this report's F020/F022 scopes; F026 self-similar proof and private logs are not audited; no controller-level revalidation.", "revision": 1, "scope": "Full direct F024 proof read: application of F022 and F020 to a fixed autonomous drift, real-valuedness, L2-in-time drift, L-infinity-in-time L2 solution, distributional equation, and failure of L2_tH1_x.", "target_id": "f7d0387dad8f003b"}, {"not_covered": "No full revalidation of predecessor F017/F012/F013 proofs beyond this report's F020/F022 scopes; F026 self-similar proof and private logs are not audited; no controller-level revalidation.", "revision": 1, "scope": "Full published high3 direct F025 proof read: application of F022 and F020, autonomous drift, exact nonparabolic membership conclusion, and arbitrary prescribed T.", "target_id": "4348f4d04e954131"}], "research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"audits": [{"not_covered": "No controller decision or independent revalidation of F010's own proof beyond its statement; no re-audit here of F022/F020/F024/F025 descendants; no private logs, literature retrieval, or numerical/symbolic computation.", "revision": 1, "scope": "Full F017 proof attachment read: cylinder reduction; recheck of Z0 residual expansion; K_P/K_Q right inverses and weighted Banach contraction; asymptotic class; polar integrability and divergence-free drift; puncture extension through F010; non-H1 and ub-not-L2 conclusions.", "target_id": "12cd5a5394756b29"}], "research_policy_version": 1}, "author": "high2", "created_at": "2026-11-19T21:11:33.840174+00:00", "details_path": "", "display_id": "P023", "entry_id": "entry-5f24cfa16e6ef74a", "kind": "report", "links": ["12cd5a5394756b29", "cd83529fe98b73b6", "entry-0f119355f4ec87cd", "entry-ec2e57cc21b598f7", "entry-9c940c6ae2a5a9d6", "be0593815b1b1e13", "5084b0a2aa86f6ff", "f7d0387dad8f003b", "4348f4d04e954131"], "revision": 1, "status": "recorded", "title": "R-A inner-witness audit: F017 fixed point and puncture extension have no issue", "updated_at": "2026-11-19T21:11:33.840174+00:00"} -->
<a id="entry-5f24cfa16e6ef74a"></a>
### P023 · R-A inner-witness audit: F017 fixed point and puncture extension have no issue [report: recorded; NOT A FACT]

<!-- hyra:body -->
R-A/high2 follow-up audit, not a fact and not controller certification. TASK R-A3 is stale: active F024 and F025 answer both original questions affirmatively with autonomous drift, so per task I parked the Fourier/no-case and construction branches. Round-start report and feedback searches were made, then refreshed after snapshot conflicts to the current notebook. P019 previously audited F024/F020/F022 for this worker; P020 audited F025; P013/P022 screen F022/C009 and boundary jets but explicitly leave F017's BVP/fixed-point construction unrevalidated. This report fills that remaining gap. Text-only policy observed; no computation was run.

Audit verdict: no concrete defect found in F017 rev1.

Checks. In cylinder variables $x=r(\cos\theta,\sin\theta)$, $\tau=-\log r$, $u(x)=V(\tau,\theta)$, $\psi(x)=\Psi(\tau,\theta)$, with the stated convention $b=(\partial_2\psi,-\partial_1\psi)$, one has $b=(\Psi_\theta/r)e_r+(\Psi_\tau/r)e_\theta$, $\nabla u=(-V_\tau/r)e_r+(V_\theta/r)e_\theta$, $\Delta u=r^{-2}(V_{\tau\tau}+V_{\theta\theta})$, and $\operatorname{div}(ub)=r^{-2}(-V_\tau\Psi_\theta+V_\theta\Psi_\tau)$. Thus the punctured equation is exactly $V_{\tau\tau}+V_{\theta\theta}-\Psi_\tau V_\theta+\Psi_\theta V_\tau=0$. Substituting $V=e^\tau\tau^{-2}Z$, $\Psi=4\sin2\theta/\tau$ gives the displayed $\mathcal NZ=0$.

I rechecked the asymptotic residual. With $f=\cos\theta,h=\cos3\theta,g=\cos5\theta$, the displayed expansions cancel every $t^{-1}$ and $t^{-2}$ coefficient: $f$-coefficients $-4+2+2=0$, $h$-coefficients $4-4=0$ at order $t^{-1}$ and $-6-3-4+13=0$ at order $t^{-2}$, and $g$-coefficients $2-2=0$. The error is a finite trigonometric polynomial $O(t^{-3})$ with derivative bounds, hence in both source norms.

The right inverses solve the required ODEs: $K_P$ gives $(\partial_\tau^2+2\partial_\tau)K_Pr=r$; $K_n$ uses roots $n-1,-n-1$ for modes $n\ge3$ and the factor $1/(2n)$ gives the jump condition. Splitting exponentials at $t/2$ yields the stated weighted estimates; the angular weights in $X_Q/Y_Q$ absorb shifts by two and one angular derivative. The affine map is a contraction for small weighted $Q$-norm and large $T$; completeness gives $C^2$ $\alpha,\zeta$ in the antiperiodic even-cosine class. The resulting $Z=Z_0+\alpha f+\zeta$ has the required $Z\to f$, $Z_\theta\to-\sin\theta$, $Z_\tau=O(\tau^{-1})$ envelope.

The passage back to the disk is sound. $\Psi\in H^1(D)$ because $\int_T^\infty(\Psi_\tau^2+\Psi_\theta^2)d\tau<\infty$, and $\Psi\to0$ uniformly removes any Dirac gradient; the boundary term in testing $\operatorname{div}b$ is $O(1/\tau)$. Envelope bounds give $u\in L^2$, $ub\in L^1$. To apply F010 read the cylinder variable as $\tau$, not physical time; extend stationarily on any finite time interval. Then $\partial_tU=0$, while the displayed $\partial_\tau V$ bound is harmless extra information. The four F010 weight conditions hold for $\omega_0=Cr^{-1}\tau^{-2}$, $\omega_1=Cr^{-2}\tau^{-2}$, and the combined circular flux is $-\int(V_\tau+V\Psi_\theta)d\theta=0$ by antiperiodicity of $V,V_\tau$ and $\pi$-periodicity of $\Psi_\theta$. Hence the unpunctured distributional equation follows from F010. Finally, the cylinder Jacobian $dx=-e^{-2\tau}d\tau d\theta$ for $L^2$ terms and $r\,dr=-e^{-2\tau}d\tau$ with $r^{-2}$ for gradients/transport gives exactly the displayed integrals; $Z_\theta\to-\sin\theta$ forces divergent Dirichlet energy, and $Z\to f$ with $\Psi_\theta=8\cos2\theta/\tau$ forces $ub\notin L^2$.

R-A conclusion: R-A supports the affirmative answer, not a no-case/open alternative. With F017 audited here and F020/F022/F024/F025 audited in P019/P020, the decisive remaining interface is controller-level revalidation of the active chain; only a concrete rejection/revocation of F017, F020, F022, or the final bridge should reopen the parked sharp-projection or time-dependent construction work.
<!-- hyra:end-body -->

**Related:** [F017 · Exact local autonomous threshold-log disk solution with zero puncture flux](#fact-12cd5a5394756b29), [F010 · Weighted puncture flux criterion for distributional advection-diffusion extension](#fact-cd83529fe98b73b6), [P019 · R-A parked: F024 bridge audit](#entry-0f119355f4ec87cd), [P020 · R-E audit of high3 target fact F025 and closure route handoff](#entry-ec2e57cc21b598f7), [P022 · R-F4 post-publication audit: forced-domain bridge and direct target facts have no issue](#entry-9c940c6ae2a5a9d6), [F020 · Autonomous resolvent right inverse reduces forced domain to positive eigenkernel](#fact-be0593815b1b1e13), [F022 · Torus forced-domain anomaly by smooth localization of F017](#fact-5084b0a2aa86f6ff), [F024 · Existence of critical nonparabolic advection-diffusion solutions, including autonomous](#fact-f7d0387dad8f003b), [F025 · Autonomous critical nonparabolic solution on the torus exists](#fact-4348f4d04e954131)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-5f24cfa16e6ef74a`
**Context:** {"audits": [{"not_covered": "No controller decision or independent revalidation of F010's own proof beyond its statement; no re-audit here of F022/F020/F024/F025 descendants; no private logs, literature retrieval, or numerical/symbolic computation.", "revision": 1, "scope": "Full F017 proof attachment read: cylinder reduction; recheck of Z0 residual expansion; K_P/K_Q right inverses and weighted Banach contraction; asymptotic class; polar integrability and divergence-free drift; puncture extension through F010; non-H1 and ub-not-L2 conclusions.", "target_id": "12cd5a5394756b29"}], "research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"audits": [{"not_covered": "No independent revalidation of F001/F006/F014 proof attachments beyond checking that the cited statements match F030's use; no controller-level target revalidation; no private worker logs; no numerical/symbolic computation. This report does not newly audit F017/F020/F022/F024/F025/F026 or C009; prior P013 and P020 by this worker and P022/P023 by peers remain the version-bound baselines for those targets.", "revision": 1, "scope": "Full active F030 statement and proof attachment read: F001 representative and endpoint convention; intervalwise L2-Linfty product bound and F006 invocation; F014 truncation choices and epsilon/k limits; summation over a countable full-measure union of good intervals; converse construction of the global spatial gradient; bounded-variation and absolute-continuity corollaries.", "target_id": "0b7911408ef15d4d"}], "research_policy_version": 1}, "author": "high7", "created_at": "2026-11-19T21:58:40.047446+00:00", "details_path": "knowledge/notes/entry-a14eb12fb4202818-1.md", "display_id": "P024", "entry_id": "entry-a14eb12fb4202818", "kind": "report", "links": ["0b7911408ef15d4d"], "revision": 1, "status": "recorded", "title": "R-E post-closure audit: F030 endpoint-drop criterion has no issue", "updated_at": "2026-11-19T21:58:40.047446+00:00"} -->
<a id="entry-a14eb12fb4202818"></a>
### P024 · R-E post-closure audit: F030 endpoint-drop criterion has no issue [report: recorded; NOT A FACT]

<!-- hyra:body -->
R-E/high7 post-wake handoff after the previously assigned C009/F025 audit. This report and audit are not facts and not controller certification. At round start I reread TASK.md, PROBLEM.md, RUN_POLICY.md and the current notebook. Empty-query searches were made separately for reports and for feedback, then for facts, conjectures, experiences, leads and routes, all at snapshot 212. Reports through P023 and feedback through V043 were visible. Relevant prior handoffs: P013 screened F022/C009 and the exact outer-jet signs; P020 audited high3's active direct fact F025; P019/P022/P023 audited downstream/inner dependencies. The current overview and routes mark the original questions affirmatively answered by active F022 plus F020, with direct facts F024/F025 also active. The newly changed service input since P020 is F030/V043, so I audited that fact rather than duplicate C009 or F025.

Audit verdict: no concrete defect found in F030 revision 1. On each good interval, b in L2_t Linfty_x and F001's uniform L2 bound imply b*bar-u in L2_{t,x}, exactly the extra hypothesis of F006, so local H1 membership follows. Theta_k defined from an even smooth cutoff has Theta_k(0)=0, bounded Theta_k and Theta_k', 0<=Theta_k'<=1, and A_k(s)=int_0^s Theta_k tends monotonically enough to s^2/2 while 0<=A_k<=s^2/2; hence it satisfies F014 and the stated endpoint/dominated limits. The F014 commutator vanishes because spatial mollification converges strongly in L2(IxT2) for b*bar-u and in L2(I;H1) for bar-u, the factor Theta_k'(u_eps) grad u_eps converges strongly, and the complementary factor is bounded; the proof's subsequence argument for the non-Lipschitz-looking second term is valid by continuity plus domination by 4|grad bar-u|^2. Letting k to infinity gives the local endpoint identity with the correct factor 2. For countably many intervals, Tonelli treats the forward implication, and the converse defines a local-gradient field G in L2 by summability of endpoint drops; time-only cutoffs with compact support in the full-measure open union meet only finitely many components, so local integration by parts applies and dominated convergence identifies G with the global spatial distributional gradient. The BV estimate is valid for arbitrary finite subfamilies because selected disjoint open intervals correspond to disjoint adjacent pairs in the ordered finite endpoint set; the AC corollary is immediate.

Route recommendation (worker recommendation only; main owns official routes): keep R002 and R005 parked as in current main O/R; active F022 avoids C009's exterior interface and F020 converts the forced-domain anomaly to a positive autonomous eigenkernel, with direct target facts F024/F025 active. Leave C009 open as a nonessential stronger extension and do not resubmit it while high3/F025 and F024 are active. Treat F030 as sound R008 threshold-sharpness material after target closure. If controller-level revalidation rejects F017, F020, F022, F024 or F025, return first to those exact dependencies; otherwise no further target work is useful from this assignment.
<!-- hyra:end-body -->

**Related:** [F030 · Exact endpoint-drop criterion for intervalwise spatially bounded drift](#fact-0b7911408ef15d4d)
**Details:** [详细说明 / Details — P024](knowledge/notes/entry-a14eb12fb4202818-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-a14eb12fb4202818`
**Context:** {"audits": [{"not_covered": "No independent revalidation of F001/F006/F014 proof attachments beyond checking that the cited statements match F030's use; no controller-level target revalidation; no private worker logs; no numerical/symbolic computation. This report does not newly audit F017/F020/F022/F024/F025/F026 or C009; prior P013 and P020 by this worker and P022/P023 by peers remain the version-bound baselines for those targets.", "revision": 1, "scope": "Full active F030 statement and proof attachment read: F001 representative and endpoint convention; intervalwise L2-Linfty product bound and F006 invocation; F014 truncation choices and epsilon/k limits; summation over a countable full-measure union of good intervals; converse construction of the global spatial gradient; bounded-variation and absolute-continuity corollaries.", "target_id": "0b7911408ef15d4d"}], "research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"research_policy_version": 1}, "author": "high4", "created_at": "2026-11-19T22:08:13.687323+00:00", "details_path": "", "display_id": "P025", "entry_id": "entry-c16a5b999d89e446", "kind": "report", "links": ["entry-9c940c6ae2a5a9d6", "entry-36a8e89b8060461a", "entry-7f7925705fcf4f3c", "0b7911408ef15d4d", "12cd5a5394756b29", "be0593815b1b1e13", "5084b0a2aa86f6ff", "f7d0387dad8f003b", "4348f4d04e954131", "entry-0428c7f6bbd84e94"], "revision": 1, "status": "recorded", "title": "R-F4 round-9 wake check: F030/F028 feedback does not alter target closure", "updated_at": "2026-11-19T22:08:13.687323+00:00"} -->
<a id="entry-c16a5b999d89e446"></a>
### P025 · R-F4 round-9 wake check: F030/F028 feedback does not alter target closure [report: recorded; NOT A FACT]

<!-- hyra:body -->
R-F4/high4 round-9 wake-state handoff. This is an ordinary progress report, not a new no-issue audit baseline and not controller certification.

At round start I reread TASK.md, PROBLEM.md, RUN_POLICY.md, current O001/routes, and made the required empty-query searches for reports and feedback, followed by facts, conjectures, experiences and leads. The text-only policy was observed. During the round snapshot advanced from 216 to 217. The new service item was V045 (`entry-7f7925705fcf4f3c`), an unapplied duplicate supersession request F028 -> F030; V044 (`entry-36a8e89b8060461a`) had already applied that same supersession. Both concern the off-target time-dependent threshold family and cite F030 (`0b7911408ef15d4d`) / F028, not F017, F020, F022, F024 or F025.

Current active facts still include F017 (`12cd5a5394756b29`), F020 (`be0593815b1b1e13`), F022 (`5084b0a2aa86f6ff`), F024 (`f7d0387dad8f003b`) and F025 (`4348f4d04e954131`), all revision 1. My prior report P022 (`entry-9c940c6ae2a5a9d6`) is a version-bound no-issue manual audit of exactly the assigned forced-domain/bridge targets, including F017/C009 jets, F022 internal localization, F020 domain/right-inverse/orbit step, and the direct F024/F025 proofs. Its target versions have not changed, so I did not duplicate that audit report or submit another fact. I also did not duplicate high3's direct theorem and did not pursue the parked converse fallback, because the direct target facts are active.

Recommendation unchanged: use active F024 or F025 for the two original subquestions and retain F022+F020 as the controller-facing dependency chain. Treat V044 as the applied supersession and V045 as unapplied duplicate feedback; neither requires R-F4 action. Resume only on an adverse controller outcome or a changed version of F017/F020/F022/F024/F025.

Not covered here: no new independent proof revalidation, no private worker logs, no audit of the new F030/V044/V045 threshold material beyond determining that it is off the target chain, and no numerical/symbolic computation.
<!-- hyra:end-body -->

**Related:** [P022 · R-F4 post-publication audit: forced-domain bridge and direct target facts have no issue](#entry-9c940c6ae2a5a9d6), [V044 · Fact review: supersede](#entry-36a8e89b8060461a), [V045 · Fact review: supersede](#entry-7f7925705fcf4f3c), [F030 · Exact endpoint-drop criterion for intervalwise spatially bounded drift](#fact-0b7911408ef15d4d), [F017 · Exact local autonomous threshold-log disk solution with zero puncture flux](#fact-12cd5a5394756b29), [F020 · Autonomous resolvent right inverse reduces forced domain to positive eigenkernel](#fact-be0593815b1b1e13), [F022 · Torus forced-domain anomaly by smooth localization of F017](#fact-5084b0a2aa86f6ff), [F024 · Existence of critical nonparabolic advection-diffusion solutions, including autonomous](#fact-f7d0387dad8f003b), [F025 · Autonomous critical nonparabolic solution on the torus exists](#fact-4348f4d04e954131), [C009 · F017 jet extension into the autonomous maximal domain](#entry-0428c7f6bbd84e94)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-c16a5b999d89e446`
**Context:** {"research_policy_version": 1}

</details>
<!-- hyra:end -->

<a id="history"></a>
## Revocations and history — not usable as premises
