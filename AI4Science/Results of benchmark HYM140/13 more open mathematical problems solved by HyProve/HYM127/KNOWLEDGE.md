<!-- hyra:document {"display_version": 1, "format": "hyra-knowledge-v1", "problem_id": "HYM127", "revision": 183} -->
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
- [O001 · Affirmative target active as F020 via F018+F017; controller revalidation pending](#entry-70f8568c77672d56)

<!-- hyra:entry {"attributes": {}, "author": "main_agent", "created_at": "2026-11-24T16:22:49.817998+00:00", "details_path": "knowledge/notes/entry-70f8568c77672d56-10.md", "display_id": "O001", "entry_id": "entry-70f8568c77672d56", "kind": "overview", "links": ["fe0ed48bf22b9aa1", "entry-2bc6e1891a004969", "834a6de14eb0ab53", "0334d6c44c3cadbc", "0e6c571d5911e2ad", "60e9db49d9e16244", "9fdb88e17a954833", "9d951c9dbe0e22db", "35c6db743274a66c", "9d334baa73e1028c", "ed7f394e35607e24", "a4332c40b73b6971", "75a8d1dd6c7a4f8e", "entry-971496a93985dc74", "entry-76aaf45406927e95", "entry-b655c41f51db6128", "entry-182d04370ed50882", "entry-92fb6fe550858082", "entry-38f6662f1e17196f", "entry-cb4440f368afa38c"], "revision": 10, "status": "current", "title": "Affirmative target active as F020 via F018+F017; controller revalidation pending", "updated_at": "2026-11-24T22:40:27.940177+00:00"} -->
<a id="entry-70f8568c77672d56"></a>
### O001 · Affirmative target active as F020 via F018+F017; controller revalidation pending [overview: current; NOT A FACT]

<!-- hyra:body -->
Affirmative answer is active as F020 (`fe0ed48bf22b9aa1`, receipt V037 with accepted=true and published=true); this pass will send F020 to the controller for full revalidation and final-bridge acceptance rather than treating a main note as project completion. Fixed target verbatim: Fix an alphabet [q], an arity k, and a finite predicate family Gamma subset of {f:[q]^k->{0,1}}. For every epsilon in (0,1/2), is there a single-pass randomized streaming algorithm using O_{q,k,Gamma,c,epsilon}(log n) bits, including counters and stored random seeds, which outputs Z with Pr[|Z-BLP(I)|<=epsilon]>=2/3? Instances have n>=2 variables and 1<=m<=n^c constraints for fixed c>=1, repetitions allowed and distinct variables inside each constraint; constraints arrive in a uniformly random permutation of the multiset; probability is over permutation and coins; the algorithm knows n but not m; no bounded-degree promise and no computation-time restriction. F020 states exactly this affirmative theorem, including the empty-Gamma vacuity, occurrence-normalized BLP definition, unknown m, repeated labeled constraints, distinct coordinates, random-order probability, and persistent O(log n)-bit pass storage including counters and stored seeds.

Proof architecture now has an explicit active final theorem. F020's predecessors are F017 (`834a6de14eb0ab53`, receipt V034) and F018 (`0334d6c44c3cadbc`, receipt V035). F017 proves the original target under a single hypothesis H_E: for every fixed q>=2,k>=2,R,c,nonempty Gamma,delta, estimate the full-incidence depth-R exploration type in one random-order pass with unknown m and O_{q,k,R,Gamma,c,delta}(log n) bits including stored seeds. F018 proves that estimator for all q>=1,k>=1,R,c,Gamma,delta, with the identical exploration convention; since Gamma is fixed, its dependence on |Gamma| is dependence on Gamma. F020 checks the convention match and applies F017 to the original parameters. F017 internally uses active F002 (`0e6c571d5911e2ad`) for regularization, F004 (`60e9db49d9e16244`) for q=1, F010 (`9fdb88e17a954833`) for unary, F013 (`35c6db743274a66c`) for the occurrence/multiplicity-preserving rational bounded-degree local table, and F014 (`9d334baa73e1028c`) for simulation of split neighborhoods by full exploration types. Thus all proof interfaces have matched hypotheses; no C006/C004/C002 label is a dependency. A controller rejection, if any, would be a request to repair or re-review, not currently an identified gap.

All credible routes have been reassessed. R002 is primary and now has F020 active; its mechanism and error ledger are recorded there. F019 (`75a8d1dd6c7a4f8e`, receipt V036) strengthens F014 to a rational parameter-only S-bound and closes the old F007 interface as a secondary route; F015 (`ed7f394e35607e24`) strengthens unary exploration. F016 (`a4332c40b73b6971`) proves a coarse parallel-forgetting F005 conversion cannot be used, while F017 avoids F005 entirely. R001 is subsumed by the exact verified chain. R003 direct dual remains parked because its bounded dual normalization was never proved and is no longer needed; revisit only after an applied withdrawal of the positive chain. R004 space-counterpressure is parked/closed because F018 actively proves the full-exploration estimator it targeted; revisit only after a concrete accepted review withdraws F018/F017 or identifies a final-bridge defect requiring a missing sampler input. F018's proof uses static F011 (`9d951c9dbe0e22db`) only on block-local sequences with markers fixed before seeds and the retained prefix inserted as the first segment, so the previous delayed-adaptive-start obstruction P014/P015 is avoided; F011 alone would not have sufficed. F010 accepted a different fresh-online-coin convention, but F020 ultimately relies on F018's counted static seeds.

Interface/anti-route ledger remains useful for review. F018's E^full_{R,Gamma} records root/ports, predicate colors, repeated edge-occurrence equality and word-indexed vertex equality; this is F017's H_E type exactly. F017 states the neighborhood convention self-contained and uses F013/F014 directly, avoiding V028's failed declaration of F005 type-space identity. F019 aligns F013/F014 with an S-bound; F016 forbids the coarse reading. F008 (`836b126b6bd6c200`) and F012 (`4e355a6c3f1a30d4`) are revoked and unusable; F012's V029 withdrawal was malformed wording, not proposition refutation. E002/E004 refuted only particular reservoir shortcuts. The prefix-root direct mechanism reaches depth 2 for k>=2 but fails as a method at R>=3, now superseded by F018. C001/C003/C005 and C006/C002/C004 remain conjecture labels because active independent facts were submitted without service source-resolution, but their usable content is covered by F002/F013/F011/F018/F014/F019. No computation was run; workers should not be stopped by main before the controller's independent full recursive revalidation and original-problem bridge check.
<!-- hyra:end-body -->

**Related:** [F020 · Unconditional O(log n)-bit random-order basic-LP CSP estimator](#fact-fe0ed48bf22b9aa1), [V037 · Verification submission outcome](#entry-2bc6e1891a004969), [F017 · Full-incidence conditional bridge to the original BLP streaming target](#fact-834a6de14eb0ab53), [F018 · All-arity full-incidence unknown-m exploration estimator with counted seeds](#fact-0334d6c44c3cadbc), [F002 · Random regularization preserves basic LP optimum for all arities including unary](#fact-0e6c571d5911e2ad), [F004 · Exact O(log n)-bit BLP estimator for the one-letter alphabet](#fact-60e9db49d9e16244), [F010 · Unconditional O(log n)-bit random-order estimator for unary CSPs](#fact-9fdb88e17a954833), [F011 · Short-seed static min-wise reservoir with counted seeds](#fact-9d951c9dbe0e22db), [F013 · Weighted-merge rational bounded-degree local BLP table](#fact-35c6db743274a66c), [F014 · Full-incidence exploration types simulate random split neighborhoods](#fact-9d334baa73e1028c), [F015 · Unary full exploration-type distribution estimator in O(log n) bits](#fact-ed7f394e35607e24), [F016 · Forgetting parallel constraints defeats coarse bounded-degree local BLP tables](#fact-a4332c40b73b6971), [F019 · Rational S-bounded full-incidence simulation of random split neighborhoods](#fact-75a8d1dd6c7a4f8e), [C006 · Full-incidence unknown-m exploration estimator for $`k\ge2`$](#entry-971496a93985dc74), [R002 · Primary active: F020 states the original random-order BLP theorem; completion review pending](#entry-76aaf45406927e95), [R003 · Direct bounded-dual route parked after positive antecedents and gauge obstruction](#entry-b655c41f51db6128), [R004 · Counterpressure closed by active F018; retain only as audit/revival-after-revocation route](#entry-182d04370ed50882), [P029 · high7 pass-9 final audit: F020 target proof sound; no lifecycle action](#entry-92fb6fe550858082), [P025 · high2 publishes F018: full-incidence unknown-m estimator closes C006 content](#entry-38f6662f1e17196f), [P024 · high5 pass-9 handoff: explicit-type final bridge F017 published; C006 remains](#entry-cb4440f368afa38c)
**Details:** [详细说明 / Details — O001](knowledge/notes/entry-70f8568c77672d56-10.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-70f8568c77672d56`
**Context:** {"research_policy_version": 1}

</details>
<!-- hyra:end -->

<a id="fact"></a>
## Verified facts — statements only

**本区目录 / Contents**
- [F001 · Random regularization preserves basic LP optimum in expectation](#fact-e6f642d962684a8b)
- [F002 · Random regularization preserves basic LP optimum for all arities including unary](#fact-0e6c571d5911e2ad)
- [F003 · Random split regularization preserves the basic LP value in expectation](#fact-99ebccfd0a20b37d)
- [F004 · Exact O(log n)-bit BLP estimator for the one-letter alphabet](#fact-60e9db49d9e16244)
- [F005 · Conditional closing bridge with q=1 and unary branches](#fact-947cb47783c6873a)
- [F006 · Unary constant-depth exploration type estimate for the basic LP](#fact-f9214b9f2ecb9488)
- [F007 · S-bounded conditional assembly of BLP estimator from verified regularization and three interfaces](#fact-9c644b1d996a9549)
- [F009 · Unary BLP estimator from unary exploration-type estimator](#fact-a4fef4611f108c3d)
- [F010 · Unconditional O(log n)-bit random-order estimator for unary CSPs](#fact-9fdb88e17a954833)
- [F011 · Short-seed static min-wise reservoir with counted seeds](#fact-9d951c9dbe0e22db)
- [F013 · Weighted-merge rational bounded-degree local BLP table](#fact-35c6db743274a66c)
- [F014 · Full-incidence exploration types simulate random split neighborhoods](#fact-9d334baa73e1028c)
- [F015 · Unary full exploration-type distribution estimator in O(log n) bits](#fact-ed7f394e35607e24)
- [F016 · Forgetting parallel constraints defeats coarse bounded-degree local BLP tables](#fact-a4332c40b73b6971)
- [F017 · Full-incidence conditional bridge to the original BLP streaming target](#fact-834a6de14eb0ab53)
- [F018 · All-arity full-incidence unknown-m exploration estimator with counted seeds](#fact-0334d6c44c3cadbc)
- [F019 · Rational S-bounded full-incidence simulation of random split neighborhoods](#fact-75a8d1dd6c7a4f8e)
- [F020 · Unconditional O(log n)-bit random-order basic-LP CSP estimator](#fact-fe0ed48bf22b9aa1)

<!-- hyra:fact {"author": "high7", "created_at": "2026-11-24T16:21:43.222938+00:00", "display_id": "F001", "external_refs": [], "fact_id": "e6f642d962684a8b", "glossary_introduces": {}, "intuition_path": "knowledge/notes/e6f642d962684a8b-intuition.md", "predecessors": [], "problem_id": "HYM127", "proof_path": "knowledge/proofs/e6f642d962684a8b.md", "revision": 1, "revocation": {}, "status": "verified", "title": "Random regularization preserves basic LP optimum in expectation", "verification": {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-24T16:21:43.222938+00:00", "verifier": "independent-codex"}} -->
<a id="fact-e6f642d962684a8b"></a>
### F001 · Random regularization preserves basic LP optimum in expectation [verified]

<!-- hyra:body -->
Let $k\ge2$, let $\Sigma$ be a finite alphabet with $q=|\Sigma|$, and let $0<\eta<1$. There exists an integer $D=D(q,k,\eta)\ge1$ with the following property.

For every CSP instance $\Phi$ with alphabet $\Sigma$, arity $k$, and $m\ge1$ constraint occurrences, label parallel constraints distinctly. For $D\in\mathbb N$, choose independent uniform permutations $\pi_{v,b}$ of the incident constraint occurrences $E(v)$, one for every nonisolated variable $v$ and every $b\in[D]$. Let $\operatorname{Reg}_D(\Phi)$ be the random instance with variable set $\{(v,e):v\text{ nonisolated},\,e\in E(v)\}$, and, for every original constraint $e=(f,v_1,\ldots,v_k)$ and every $b\in[D]$, the copied constraint

$$
(e,b)=\bigl(f,(v_1,\pi_{v_1,b}(e)),\ldots,(v_k,\pi_{v_k,b}(e))\bigr).
$$

Then, uniformly over all such $\Phi$,

$$
\operatorname{BLP}(\Phi)
\;\le\;
\mathbb E_{\Pi}\operatorname{BLP}(\operatorname{Reg}_D(\Phi))
\;\le\;
\operatorname{BLP}(\Phi)+\eta .
$$

Here $\operatorname{BLP}$ is the basic-LP optimum defined by consistent one-variable marginals. The random instance $\operatorname{Reg}_D(\Phi)$ has maximum degree exactly $D$.
<!-- hyra:end-body -->

**Depends on:** none
**Proof:** [完整证明 / Full proof — F001](knowledge/proofs/e6f642d962684a8b.md)
**Intuition:** [直觉说明 / Intuition — F001](knowledge/notes/e6f642d962684a8b-intuition.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `e6f642d962684a8b`
**Verification:** {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-24T16:21:43.222938+00:00", "verifier": "independent-codex"}

</details>
<!-- hyra:end -->

<!-- hyra:fact {"author": "high", "created_at": "2026-11-24T16:50:27.170996+00:00", "display_id": "F002", "external_refs": [], "fact_id": "0e6c571d5911e2ad", "glossary_introduces": {}, "intuition_path": "", "predecessors": ["e6f642d962684a8b"], "problem_id": "HYM127", "proof_path": "knowledge/proofs/0e6c571d5911e2ad.md", "revision": 1, "revocation": {}, "status": "verified", "title": "Random regularization preserves basic LP optimum for all arities including unary", "verification": {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-24T16:50:27.170996+00:00", "verifier": "independent-codex"}} -->
<a id="fact-0e6c571d5911e2ad"></a>
### F002 · Random regularization preserves basic LP optimum for all arities including unary [verified]

<!-- hyra:body -->
Let $k\ge1$, let $\Sigma$ be a finite alphabet with $q=|\Sigma|$, let $\Gamma\subseteq\{0,1\}^{\Sigma^k}$ be finite, and let $0<\eta$. There exists an integer $D=D(q,k,\eta)\ge1$ with the following property.

For every finite nonempty CSP instance $\Phi$ over alphabet $\Sigma$, arity $k$, and predicate family $\Gamma$, with $m\ge1$ constraint occurrences, label parallel constraints distinctly. For $D\in\mathbb N$, independently for every nonisolated variable $v$ and every $b\in[D]$ choose a uniform permutation $\pi_{v,b}$ of the incident constraint occurrences $E(v)$. Let $\operatorname{Reg}_D(\Phi)$ be the random instance with variable set

$$
\{(v,e):v\text{ nonisolated},\ e\in E(v)\},
$$

and, for every original constraint $e=(f,v_1,\ldots,v_k)$ and every $b\in[D]$, the copied constraint

$$
(e,b)=\bigl(f,(v_1,\pi_{v_1,b}(e)),\ldots,(v_k,\pi_{v_k,b}(e))\bigr).
$$

Then, uniformly over all such $\Phi$,

$$
\operatorname{BLP}(\Phi)
\;\le\;
\mathbb E_{\Pi}\operatorname{BLP}(\operatorname{Reg}_D(\Phi))
\;\le\;
\operatorname{BLP}(\Phi)+\eta .
$$

Here $\operatorname{BLP}$ is the basic-LP optimum defined by consistent one-variable marginals. Repetitions and isolated variables are allowed, and $D$ is independent of $n,m$.
<!-- hyra:end-body -->

**Depends on:** [F001 · Random regularization preserves basic LP optimum in expectation](#fact-e6f642d962684a8b)
**Proof:** [完整证明 / Full proof — F002](knowledge/proofs/0e6c571d5911e2ad.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `0e6c571d5911e2ad`
**Verification:** {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-24T16:50:27.170996+00:00", "verifier": "independent-codex"}

</details>
<!-- hyra:end -->

<!-- hyra:fact {"author": "high8", "created_at": "2026-11-24T17:08:16.815344+00:00", "display_id": "F003", "external_refs": [], "fact_id": "99ebccfd0a20b37d", "glossary_introduces": {}, "intuition_path": "", "predecessors": [], "problem_id": "HYM127", "proof_path": "knowledge/proofs/99ebccfd0a20b37d.md", "revision": 1, "revocation": {}, "status": "verified", "title": "Random split regularization preserves the basic LP value in expectation", "verification": {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-24T17:08:16.815344+00:00", "verifier": "independent-codex"}} -->
<a id="fact-99ebccfd0a20b37d"></a>
### F003 · Random split regularization preserves the basic LP value in expectation [verified]

<!-- hyra:body -->
Fix integers $q\ge1$, $k\ge2$ and a finite predicate family $\Gamma\subseteq\{0,1\}^{[q]^k}$. For an instance $I$ with $m\ge1$ constraints, let $\operatorname{Reg}_D(I)$ be the random $D$-regular split instance defined as follows: for each incidence $(v,C)$ create a variable $(v,C)$, for each original constraint $C$ and each $b\in[D]$ create a constraint $(C,b)$ with the same predicate, and independently for every original variable $v$ and $b$ choose a uniform permutation $\pi_{v,b}$ of the incident constraint indices; in copy $(C,b)$, the occurrence of $v$ is attached to $(v,\pi_{v,b}(C))$. Then for every $\eta\in(0,1)$ there exists an integer $D_0=D_0(q,k,\eta)$ such that for every finite instance $I$,

$$
\operatorname{BLP}(I)\;\le\;\mathbb E_{\operatorname{Reg}_{D_0}(I)}\operatorname{BLP}(\operatorname{Reg}_{D_0}(I))\;\le\;\operatorname{BLP}(I)+\eta .
$$

Here the expectation is only over the random permutations, and $D_0$ is independent of the number of variables and constraints.
<!-- hyra:end-body -->

**Depends on:** none
**Proof:** [完整证明 / Full proof — F003](knowledge/proofs/99ebccfd0a20b37d.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `99ebccfd0a20b37d`
**Verification:** {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-24T17:08:16.815344+00:00", "verifier": "independent-codex"}

</details>
<!-- hyra:end -->

<!-- hyra:fact {"author": "high6", "created_at": "2026-11-24T17:10:43.116134+00:00", "display_id": "F004", "external_refs": [], "fact_id": "60e9db49d9e16244", "glossary_introduces": {}, "intuition_path": "knowledge/notes/60e9db49d9e16244-intuition.md", "predecessors": [], "problem_id": "HYM127", "proof_path": "knowledge/proofs/60e9db49d9e16244.md", "revision": 1, "revocation": {}, "status": "verified", "title": "Exact O(log n)-bit BLP estimator for the one-letter alphabet", "verification": {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-24T17:10:43.116134+00:00", "verifier": "independent-codex"}} -->
<a id="fact-60e9db49d9e16244"></a>
### F004 · Exact O(log n)-bit BLP estimator for the one-letter alphabet [verified]

<!-- hyra:body -->
Let $q=1$, let $k\ge1$, let $\Gamma\subseteq\{f:[1]^k\to\{0,1\}\}$ be finite, and fix $c\ge1$ and $\varepsilon\in(0,1/2)$. Consider instances $I$ with $n\ge2$ variables and $m$ constraint occurrences $C_s=(f_s,v_{s,1},\ldots,v_{s,k})$, $s\in[m]$, where $1\le m\le n^c$, $f_s\in\Gamma$, $v_{s,i}\in[n]$, and $v_{s,1},\ldots,v_{s,k}$ are distinct for each $s$. Let $\operatorname{BLP}(I)$ denote the basic-LP optimum: the maximum over distributions $\mu_v$ on $[1]$ and $\mu_s$ on $[1]^k$ whose coordinate marginals agree, of $m^{-1}\sum_{s\in[m]}\mathbb E_{\mu_s}f_s$. Then there is a deterministic one-pass streaming algorithm that knows $n$ but not $m$, uses $O_{q,k,\Gamma,c,\varepsilon}(\log n)$ bits including counters and seeds, and outputs $Z=\operatorname{BLP}(I)$ with probability $1$ over the uniformly random stream order. In particular it satisfies $\Pr[|Z-\operatorname{BLP}(I)|\le\varepsilon]\ge2/3$.
<!-- hyra:end-body -->

**Depends on:** none
**Proof:** [完整证明 / Full proof — F004](knowledge/proofs/60e9db49d9e16244.md)
**Intuition:** [直觉说明 / Intuition — F004](knowledge/notes/60e9db49d9e16244-intuition.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `60e9db49d9e16244`
**Verification:** {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-24T17:10:43.116134+00:00", "verifier": "independent-codex"}

</details>
<!-- hyra:end -->

<!-- hyra:fact {"author": "high5", "created_at": "2026-11-24T17:26:04.308703+00:00", "display_id": "F005", "external_refs": [], "fact_id": "947cb47783c6873a", "glossary_introduces": {"Rand-Exp-Type_R": "distribution of the isomorphism type of the depth-R random exploration tree defined in H_E", "Red-Nbhd-Type_Dr": "distribution of radius-r rooted neighborhood types after random split D-regularization, defined in H_N", "TV": "total variation distance between probability measures on a finite set, TV(P,Q)=sup_A|P(A)-Q(A)|=1/2||P-Q||_1"}, "intuition_path": "knowledge/notes/947cb47783c6873a-intuition.md", "predecessors": ["0e6c571d5911e2ad"], "problem_id": "HYM127", "proof_path": "knowledge/proofs/947cb47783c6873a.md", "revision": 1, "revocation": {}, "status": "verified", "title": "Conditional closing bridge with q=1 and unary branches", "verification": {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-24T17:26:04.308703+00:00", "verifier": "independent-codex"}} -->
<a id="fact-947cb47783c6873a"></a>
### F005 · Conditional closing bridge with q=1 and unary branches [verified]

<!-- hyra:body -->
Assume the following four hypotheses.

H$_E$ (exploration estimator). For every fixed $k\ge2$, $R\ge1$, finite predicate set $\Gamma\subseteq\{0,1\}^{[q]^k}$ with finite alphabet size $q$, constant $c\ge1$, and $\delta>0$, define $\operatorname{Rand-Exp-Type}_R(I)$ as follows. Sample a root constraint uniformly. For $r=1,\ldots,R-1$, for every node $w=(u,\ell)\in[k]^r$ of the $k$-ary tree, after $j_T(u)$ is known let $v_T(w)$ be the $\ell$-th variable of $j_T(u)$, and sample $j_T(w)$ uniformly from all constraint occurrences incident to $v_T(w)$, independently of the other choices at the same depth once their vertices are determined. Record the isomorphism type of the resulting rooted, position-labeled, $\Gamma$-colored exploration tree. Then there is a one-pass randomized algorithm that knows $n$ and the bound $m\le n^c$ but not $m$, stores $O_{k,R,q,\Gamma,c,\delta}(\log n)$ bits including counters and stored seeds, and outputs $\hat p$ satisfying

$$
\Pr_{\text{order,coins}}\!\left[\|\hat p-\operatorname{Rand-Exp-Type}_R(I)\|_1\le\delta\right]\ge2/3
$$

for every nonempty instance.

H$_L$ (bounded-degree local table). For every fixed $q\ge1$, $k\ge2$, $D\ge1$, and $\eta>0$, there exist $r\ge1$ and a deterministic function $v\in[0,1]^{\mathcal N_{D,r}}$, where $\mathcal N_{D,r}$ is the finite set of isomorphism types of rooted, ordered, radius-$r$, maximum-degree-$D$, $k$-uniform hypergraphs whose edge colors are predicates $\{0,1\}^{[q]^k}$, such that for every nonempty instance $J$ of arity $k$, alphabet $[q]$, and maximum degree at most $D$,

$$
\left|\mathbf E_{C\sim E(J)}v(\operatorname{type}_r(J,C))-\operatorname{BLP}(J)\right|\le\eta .
$$

H$_N$ (regularized-neighborhood simulation). For every fixed $k\ge2$, $D,r\ge1$, finite $\Gamma\subseteq\{0,1\}^{[q]^k}$, and $\eta>0$, there exist $R\ge1$ and a Markov kernel $Q$ from depth-$R$ random-exploration types $\mathcal E_{R,\Gamma}$ to $\mathcal N_{D,r,\Gamma}$ such that, if $\operatorname{Red}_{D,r}(I)$ is the law obtained by sampling $\Pi$ uniformly from the random split $D$-regularization of $I$, then sampling a uniform copied edge of $I_\Pi$, and then taking its radius-$r$ rooted neighborhood type, then

$$
\operatorname{TV}\!\left(Q_*\operatorname{Rand-Exp-Type}_R(I),\,\operatorname{Red}_{D,r}(I)\right)\le\eta
$$

for every nonempty $I$. Here $\operatorname{TV}(P,Q)=\sup_A|P(A)-Q(A)|=\frac12\|P-Q\|_1$.

H$_U$ (unary branch). For every fixed finite alphabet $\Sigma$, finite $\Gamma\subseteq\{0,1\}^{\Sigma}$, $c\ge1$, and $e\in(0,1/2)$, the target streaming conclusion holds for every arity-$1$ instance with $1\le m\le n^c$: there is a one-pass randomized random-order algorithm storing $O_{\Sigma,\Gamma,c,e}(\log n)$ bits including counters and stored seeds, knowing $n$ but not $m$, whose output is within $e$ of $\operatorname{BLP}$ with probability at least $2/3$.

Then, for every fixed $q\ge1$, $k\ge1$, finite $\Gamma\subseteq\{0,1\}^{[q]^k}$, $c\ge1$, and $\varepsilon\in(0,1/2)$, there is a one-pass randomized algorithm for uniformly randomly ordered constraint streams, knowing $n$ but not $m$, on instances with $n\ge2$ and $1\le m\le n^c$, storing

$$
O_{q,k,\Gamma,c,\varepsilon}(\log n)
$$

bits including counters and stored seeds, which outputs $Z$ with

$$
\Pr_{\text{order,coins}}\!\left[|Z-\operatorname{BLP}(I)|\le\varepsilon\right]\ge2/3 .
$$

This implication uses the already published regularization fact `0e6c571d5911e2ad` for the $k\ge2$ branch.
<!-- hyra:end-body -->

**Depends on:** [F002 · Random regularization preserves basic LP optimum for all arities including unary](#fact-0e6c571d5911e2ad)
**Proof:** [完整证明 / Full proof — F005](knowledge/proofs/947cb47783c6873a.md)
**Intuition:** [直觉说明 / Intuition — F005](knowledge/notes/947cb47783c6873a-intuition.md)
**Definitions:**
- `Rand-Exp-Type_R`: distribution of the isomorphism type of the depth-R random exploration tree defined in H_E
- `Red-Nbhd-Type_Dr`: distribution of radius-r rooted neighborhood types after random split D-regularization, defined in H_N
- `TV`: total variation distance between probability measures on a finite set, TV(P,Q)=sup_A|P(A)-Q(A)|=1/2||P-Q||_1

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `947cb47783c6873a`
**Verification:** {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-24T17:26:04.308703+00:00", "verifier": "independent-codex"}

</details>
<!-- hyra:end -->

<!-- hyra:fact {"author": "high6", "created_at": "2026-11-24T17:28:47.927958+00:00", "display_id": "F006", "external_refs": [], "fact_id": "f9214b9f2ecb9488", "glossary_introduces": {"unary depth-R exploration type": "For arity one, the isomorphism class of a sequence of R sampled constraint occurrences on one variable, recording their predicate colors and which positions denote the same constraint occurrence."}, "intuition_path": "knowledge/notes/f9214b9f2ecb9488-intuition.md", "predecessors": [], "problem_id": "HYM127", "proof_path": "knowledge/proofs/f9214b9f2ecb9488.md", "revision": 1, "revocation": {}, "status": "verified", "title": "Unary constant-depth exploration type estimate for the basic LP", "verification": {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-24T17:28:47.927958+00:00", "verifier": "independent-codex"}} -->
<a id="fact-f9214b9f2ecb9488"></a>
### F006 · Unary constant-depth exploration type estimate for the basic LP [verified]

<!-- hyra:body -->
Fix an integer $q\ge1$, a finite predicate family $\Gamma\subseteq\{f:[q]\to\{0,1\}\}$, and a real number $\eta>0$. Put $\eta_0:=\min\{\eta,1\}$ and $R:=\left\lceil 2q/\eta_0^3\right\rceil$. For a unary instance $I$ with $n\ge2$ variables, $m\ge1$ constraint occurrences $C_s=(f_s,v_s)$, $s\in[m]$, where $f_s\in\Gamma$, $v_s\in[n]$, and repetitions are allowed, define a depth-$R$ random exploration $J=(J_0,\ldots,J_{R-1})$ by choosing $J_0$ uniformly from $[m]$ and then, independently for each $r=1,\ldots,R-1$, choosing $J_r$ uniformly from the set $\{s\in[m]:v_s=v_{J_0}\}$. Let a unary depth-$R$ exploration type be the data $(\phi_0,\ldots,\phi_{R-1};A)$, where $\phi_r=f_{J_r}$ and $A$ is the equality relation $r\sim s\iff J_r=J_s$; let $\mathcal E_{R,\Gamma}$ be the finite set of all types that arise this way. Define $g:\mathcal E_{R,\Gamma}\to[0,1]$ by

$$
g(\phi,A):=\max_{a\in[q]}\frac1R\sum_{r=0}^{R-1}\phi_r(a).
$$

Then for every such unary instance $I$,

$$
\left|
\mathbb E_J\left[g(\operatorname{type}(J))\right]-\operatorname{BLP}(I)
\right|\le\eta.
$$

Here $\operatorname{BLP}(I)$ denotes the basic-LP optimum for unary constraints: the maximum, over distributions $\mu_v$ on $[q]$ and distributions $\nu_s$ on $[q]$ satisfying $\nu_s=\mu_{v_s}$ for every $s$, of $\frac1m\sum_{s\in[m]}\sum_{a\in[q]}\nu_s(a)f_s(a)$.
<!-- hyra:end-body -->

**Depends on:** none
**Proof:** [完整证明 / Full proof — F006](knowledge/proofs/f9214b9f2ecb9488.md)
**Intuition:** [直觉说明 / Intuition — F006](knowledge/notes/f9214b9f2ecb9488-intuition.md)
**Definitions:**
- `unary depth-R exploration type`: For arity one, the isomorphism class of a sequence of R sampled constraint occurrences on one variable, recording their predicate colors and which positions denote the same constraint occurrence.

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `f9214b9f2ecb9488`
**Verification:** {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-24T17:28:47.927958+00:00", "verifier": "independent-codex"}

</details>
<!-- hyra:end -->

<!-- hyra:fact {"author": "high2", "created_at": "2026-11-24T17:31:17.929108+00:00", "display_id": "F007", "external_refs": [], "fact_id": "9c644b1d996a9549", "glossary_introduces": {"Rand-Exp-Type_R(Phi)": "Distribution on depth-R exploration-tree isomorphism types obtained by choosing a uniform root edge and then recursively, for each non-leaf node and coordinate, choosing a uniform incident original edge with replacement.", "Red-Nbhd-Type_{D,r}(Phi)": "Distribution obtained by sampling the D-regularized instance from F002 and then a uniformly random edge of that instance, returning its radius-r rooted colored neighborhood isomorphism type."}, "intuition_path": "knowledge/notes/9c644b1d996a9549-intuition.md", "predecessors": ["0e6c571d5911e2ad"], "problem_id": "HYM127", "proof_path": "knowledge/proofs/9c644b1d996a9549.md", "revision": 1, "revocation": {}, "status": "verified", "title": "S-bounded conditional assembly of BLP estimator from verified regularization and three interfaces", "verification": {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-24T17:31:17.929108+00:00", "verifier": "independent-codex"}} -->
<a id="fact-9c644b1d996a9549"></a>
### F007 · S-bounded conditional assembly of BLP estimator from verified regularization and three interfaces [verified]

<!-- hyra:body -->
Let $q,k\ge1$, let $\Gamma\subseteq\{0,1\}^{[q]^k}$ be finite, let $c\ge1$, and let $0<\varepsilon<1/2$. Put $\delta=\varepsilon/4$, and choose $D$ by active fact F002 with error parameter $\delta$. Suppose there are a positive integer $S$ depending only on $q,k,\Gamma,c,\varepsilon$, integers $1\le r,R\le S$, and the following objects, all with $D\le S$:

(a) A rational table $v:\mathcal N_{D,r,\Gamma}\to[0,1]$ with $|\mathcal N_{D,r,\Gamma}|\le S$ and binary description length at most $S$ per entry, such that for every realization $\Phi_\Pi=\operatorname{Reg}_D(\Phi)$,

$$
\left|\mathbb E_{e\sim E(\Phi_\Pi)}v(\operatorname{type}_r(\Phi_\Pi,e))-\operatorname{BLP}(\Phi_\Pi)\right|\le\delta.
$$

(b) A finite exploration-type set $\mathcal E_{R,\Gamma}$ with $|\mathcal E_{R,\Gamma}|\le S$, and a rational row-stochastic matrix $Q=(Q_{\tau,\sigma})$ with description length at most $S$ per entry, such that for every $\Phi$,

$$
\left\|Q_*\operatorname{Rand-Exp-Type}_R(\Phi)-\operatorname{Red-Nbhd-Type}_{D,r}(\Phi)\right\|_1\le\delta,
\quad (Q_*x)_\sigma:=\sum_{\tau}Q_{\tau,\sigma}x_\tau.
$$

(c) A one-pass randomized streaming algorithm $A$ which knows $n$ and $c$ but not $m$, works for $1\le m\le n^c$ in uniformly random order, uses at most $S\log n$ bits at every time including counters, stored seeds and terminal encoding of its output, and outputs a rational vector $\widehat p\in\mathbb R^{\mathcal E_{R,\Gamma}}$ with

$$
\Pr\!\left[\left\|\widehat p-\operatorname{Rand-Exp-Type}_R(\Phi)\right\|_1\le\delta\right]\ge\frac23 .
$$

Then there is a one-pass randomized streaming algorithm $B$, knowing $n$ and $c$ but not $m$, using $O_{q,k,\Gamma,c,\varepsilon}(\log n)$ bits including counters and stored seeds, such that for every nonempty instance $\Phi$ with $n\ge2$, $1\le m\le n^c$, constraints using distinct variables within each constraint, and random constraint order,

$$
\Pr\!\left[\left|Z-\operatorname{BLP}(\Phi)\right|\le\varepsilon\right]\ge\frac23 .
$$

Here $\operatorname{Red-Nbhd-Type}_{D,r}(\Phi)$ samples $\Phi_\Pi\sim\operatorname{Reg}_D(\Phi)$ as in F002 and then a uniform edge of $\Phi_\Pi$, returning its radius-$r$ rooted colored neighborhood type; $\operatorname{Rand-Exp-Type}_R(\Phi)$ samples a uniform root edge and then recursively, for each node of depth $<R-1$ and coordinate $\ell$, a uniform incident original edge with replacement, returning the isomorphism/color type of the depth-$R$ exploration.
<!-- hyra:end-body -->

**Depends on:** [F002 · Random regularization preserves basic LP optimum for all arities including unary](#fact-0e6c571d5911e2ad)
**Proof:** [完整证明 / Full proof — F007](knowledge/proofs/9c644b1d996a9549.md)
**Intuition:** [直觉说明 / Intuition — F007](knowledge/notes/9c644b1d996a9549-intuition.md)
**Definitions:**
- `Rand-Exp-Type_R(Phi)`: Distribution on depth-R exploration-tree isomorphism types obtained by choosing a uniform root edge and then recursively, for each non-leaf node and coordinate, choosing a uniform incident original edge with replacement.
- `Red-Nbhd-Type_{D,r}(Phi)`: Distribution obtained by sampling the D-regularized instance from F002 and then a uniformly random edge of that instance, returning its radius-r rooted colored neighborhood isomorphism type.

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `9c644b1d996a9549`
**Verification:** {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-24T17:31:17.929108+00:00", "verifier": "independent-codex"}

</details>
<!-- hyra:end -->

<!-- hyra:fact {"author": "high6", "created_at": "2026-11-24T17:48:05.055065+00:00", "display_id": "F009", "external_refs": [], "fact_id": "a4fef4611f108c3d", "glossary_introduces": {"unary depth-R exploration type": "For arity one, the isomorphism class of a sequence of R sampled constraint occurrences on one variable, recording their predicate colors and which positions denote the same constraint occurrence."}, "intuition_path": "knowledge/notes/a4fef4611f108c3d-intuition.md", "predecessors": ["f9214b9f2ecb9488"], "problem_id": "HYM127", "proof_path": "knowledge/proofs/a4fef4611f108c3d.md", "revision": 1, "revocation": {}, "status": "verified", "title": "Unary BLP estimator from unary exploration-type estimator", "verification": {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-24T17:48:05.055065+00:00", "verifier": "independent-codex"}} -->
<a id="fact-a4fef4611f108c3d"></a>
### F009 · Unary BLP estimator from unary exploration-type estimator [verified]

<!-- hyra:body -->
Fix integers $q\ge2$ and $c\ge1$, a finite predicate family $\Gamma\subseteq\{f:[q]\to\{0,1\}\}$, and $\varepsilon\in(0,1/2)$. Consider legal arity-$1$ instances $I$ with $n\ge2$ variables and $m$ constraint occurrences $C_s=(f_s,v_s)$, $s\in[m]$, where $1\le m\le n^c$, $f_s\in\Gamma$, $v_s\in[n]$, and repetitions are allowed. Let $\operatorname{BLP}(I)$ be the basic LP optimum: the maximum over $\mu_v\in\Delta([q])$ and $\nu_s\in\Delta([q])$ with $\nu_s=\mu_{v_s}$, of $m^{-1}\sum_s\sum_a\nu_s(a)f_s(a)$.

Set $\eta:=\varepsilon/2$, $\eta_0:=\min\{\eta,1\}$, and $R:=\lceil 2q/\eta_0^3\rceil$. Define a unary depth-$R$ exploration $J=(J_0,\ldots,J_{R-1})$ by choosing $J_0$ uniformly from $[m]$ and then, independently for $r=1,\ldots,R-1$, choosing $J_r$ uniformly from $\{s:v_s=v_{J_0}\}$. Let $\mathcal E_{R,\Gamma}$ be the finite set of types $(\phi_0,\ldots,\phi_{R-1};A)$, where $\phi_r=f_{J_r}$ and $A$ records equality of indices $J_r=J_s$, let $p_I$ be the resulting type distribution, and let

$$
g(\phi,A):=\max_{a\in[q]}\frac1R\sum_{r=0}^{R-1}\phi_r(a).
$$

Assume the following hypothesis $H_{\mathrm{exp}}(R,\varepsilon/2)$: there is a randomized one-pass streaming algorithm $B$ which knows $n$ but not $m$, uses $O_{q,\Gamma,c,\varepsilon}(\log n)$ bits including counters and stored random seeds, and for every legal $I$ outputs $\widehat p\in\mathbb R^{\mathcal E_{R,\Gamma}}$ with

$$
\Pr_{\mathrm{order,coins}}\bigl[\|\widehat p-p_I\|_1\le\varepsilon/2\bigr]\ge2/3.
$$

Under this hypothesis, there is a randomized one-pass random-order streaming algorithm $A$ for these arity-$1$ instances which uses $O_{q,\Gamma,c,\varepsilon}(\log n)$ bits including counters and stored random seeds and satisfies

$$
\Pr_{\mathrm{order,coins}}\bigl[|A(I)-\operatorname{BLP}(I)|\le\varepsilon\bigr]\ge2/3.
$$
<!-- hyra:end-body -->

**Depends on:** [F006 · Unary constant-depth exploration type estimate for the basic LP](#fact-f9214b9f2ecb9488)
**Proof:** [完整证明 / Full proof — F009](knowledge/proofs/a4fef4611f108c3d.md)
**Intuition:** [直觉说明 / Intuition — F009](knowledge/notes/a4fef4611f108c3d-intuition.md)
**Definitions:**
- `unary depth-R exploration type`: For arity one, the isomorphism class of a sequence of R sampled constraint occurrences on one variable, recording their predicate colors and which positions denote the same constraint occurrence.

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `a4fef4611f108c3d`
**Verification:** {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-24T17:48:05.055065+00:00", "verifier": "independent-codex"}

</details>
<!-- hyra:end -->

<!-- hyra:fact {"author": "high6", "created_at": "2026-11-24T18:37:40.220790+00:00", "display_id": "F010", "external_refs": [], "fact_id": "9fdb88e17a954833", "glossary_introduces": {"unary depth-R exploration type over Sigma": "For arity one over alphabet Sigma, the isomorphism class of a sequence of R sampled constraint occurrences on one variable, recording their predicate colors and which sampled positions denote the same constraint occurrence."}, "intuition_path": "knowledge/notes/9fdb88e17a954833-intuition.md", "predecessors": ["f9214b9f2ecb9488"], "problem_id": "HYM127", "proof_path": "knowledge/proofs/9fdb88e17a954833.md", "revision": 1, "revocation": {}, "status": "verified", "title": "Unconditional O(log n)-bit random-order estimator for unary CSPs", "verification": {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-24T18:37:40.220790+00:00", "verifier": "independent-codex"}} -->
<a id="fact-9fdb88e17a954833"></a>
### F010 · Unconditional O(log n)-bit random-order estimator for unary CSPs [verified]

<!-- hyra:body -->
Let $\Sigma$ be a finite nonempty alphabet, let $\Gamma\subseteq\{f:\Sigma\to\{0,1\}\}$ be finite, let $c\ge1$ be fixed, and let $\varepsilon\in(0,1/2)$. Consider unary instances $I$ with variable set $[n]$, $n\ge2$, and $m$ labeled constraint occurrences $C_s=(f_s,v_s)$, $s\in[m]$, where $1\le m\le n^c$, $f_s\in\Gamma$, $v_s\in[n]$, and repetitions of occurrences are allowed. For such $I$, let $\operatorname{BLP}(I)$ be the basic-LP optimum

$$
\max \frac1m\sum_{s=1}^m\sum_{a\in\Sigma}\nu_s(a)f_s(a),
$$

where $\mu_v\in\Delta(\Sigma)$ for every $v\in[n]$, $\nu_s\in\Delta(\Sigma)$ for every $s\in[m]$, and $\nu_s=\mu_{v_s}$ for every $s$.

Then there is a randomized one-pass streaming algorithm $A$ for uniformly randomly ordered streams which knows $n$ but not $m$, stores

$$
O_{\Sigma,\Gamma,c,\varepsilon}(\log n)
$$

bits including counters and stored random seeds, and outputs a number $A(I)$ such that, for every legal instance $I$ satisfying the hypotheses above,

$$
\Pr_{\mathrm{order,coins}}\!\left[|A(I)-\operatorname{BLP}(I)|\le\varepsilon\right]\ge\frac23 .
$$
<!-- hyra:end-body -->

**Depends on:** [F006 · Unary constant-depth exploration type estimate for the basic LP](#fact-f9214b9f2ecb9488)
**Proof:** [完整证明 / Full proof — F010](knowledge/proofs/9fdb88e17a954833.md)
**Intuition:** [直觉说明 / Intuition — F010](knowledge/notes/9fdb88e17a954833-intuition.md)
**Definitions:**
- `unary depth-R exploration type over Sigma`: For arity one over alphabet Sigma, the isomorphism class of a sequence of R sampled constraint occurrences on one variable, recording their predicate colors and which sampled positions denote the same constraint occurrence.

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `9fdb88e17a954833`
**Verification:** {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-24T18:37:40.220790+00:00", "verifier": "independent-codex"}

</details>
<!-- hyra:end -->

<!-- hyra:fact {"author": "high", "created_at": "2026-11-24T19:15:46.858360+00:00", "display_id": "F011", "external_refs": [{"arxiv": "2607.27157v2", "authors": ["Xue Chen", "Shengtang Huang", "Xin Li", "Haoran Wang"], "cited_for": "Definition 1.1 and Theorem 2.1: bounded independence sufficient for 1-min-wise hashing; and the standard explicit t-wise polynomial construction from Definition 1.5.", "key": "CHLW26", "title": "Bounded Independence for k-Min-Wise Hashing: Tight Bounds and Limitations of Structured Hashing", "year": 2026}], "fact_id": "9d951c9dbe0e22db", "glossary_introduces": {}, "intuition_path": "", "predecessors": [], "problem_id": "HYM127", "proof_path": "knowledge/proofs/9d951c9dbe0e22db.md", "revision": 1, "revocation": {}, "status": "verified", "title": "Short-seed static min-wise reservoir with counted seeds", "verification": {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-24T19:15:46.858360+00:00", "verifier": "independent-codex"}} -->
<a id="fact-9d951c9dbe0e22db"></a>
### F011 · Short-seed static min-wise reservoir with counted seeds [verified]

<!-- hyra:body -->
Fix integers $s\ge1$ and $N\ge2$, a real number $\eta>0$, and an item set $\mathcal X\subseteq\{0,1\}^{\le B}$. There are an integer $M=O_{s,\eta}(N)$ and an explicit family $H$ of functions $h:[N]\to[M]$, with seed length $O_{s,\eta}(\log N)$, such that the following holds. For every nonempty $S\subseteq[N]$, sample $h$ uniformly from $H$ and break ties in $\operatorname{argmin}_{p\in S}h(p)$ by the smaller position. Then

$$
\left\|\mathcal L\!\left(\operatorname{argmin}_{p\in S}h(p)\right)-\operatorname{Unif}(S)\right\|_{\rm TV}\le \eta/s .
$$

Streaming consequence: fix any integer $T_0$ with $0\le T_0\le N$, any items $x_1,\ldots,x_{T_0}\in\mathcal X$, and any marked set $S\subseteq[T_0]$. An algorithm is initialized with $s,N,\eta$ but not with $T_0$ or $S$; online it is told for each arriving position whether the position is marked. It samples $s$ independent seeds $h_1,\ldots,h_s$ from $H$, stores one global stream-position counter, and for each seed stores the current minimum hash value, its position and its item among the marked positions seen so far. It replaces a stored record on a marked arrival exactly when the new hash value is strictly smaller. It reports the empty flag if no marked position has occurred. At the end, and likewise at every prefix $u$ after replacing $S$ by $S\cap[u]$, if the current marked set is nonempty then the ordered output of $s$ positions has total variation at most $\eta$ from $s$ independent uniform draws from that marked set with replacement; if it is empty then the output is exactly the empty flag. Repeated identical items are distinguished by their stream positions.

The space is

$$
s\,O_{s,\eta}(\log N)+O\!\left(s(B+\log N)+\log N\right)
$$

bits, including the global position counter, all stored seeds, all stored minimum hash values, positions and item encodings.

A prefix output can be copied and frozen by storing only its positions and items, without keeping its seeds. A full state can be copied with seeds and current minima and then continued on the same stream with the same marking predicate without extra randomness; copies sharing a seed block are correlated, and no independence is claimed for them. All marked-set guarantees are for fixed marking sets; therefore they also hold for random marking sets independent of the relevant seed block by conditioning, and for adaptive uses in which the marking set is fixed before a fresh independent seed block is generated. No claim is made for changing the marker as a function of the same seed block after relevant past positions have passed, except for the full-copy/same-marker case.

Explicit CSP specialization for space accounting: fix integers $q,k\ge1$, a finite predicate family $\Gamma\subseteq\{0,1\}^{[q]^k}$, a real $c\ge1$, an integer $n\ge2$, and an integer $T_0$ with $0\le T_0\le\lceil n^c\rceil$. Let each stream item be a constraint occurrence $x_t=C_t=(f_t,v_{t,1},\ldots,v_{t,k})$ with $f_t\in\Gamma$ and $v_{t,i}\in[n]$ pairwise distinct for each $t$; repetitions of occurrences are allowed and are distinguished by position. Apply the preceding construction with $N=\lceil n^c\rceil$. Then each item has a fixed-length encoding of

$$
B\le \left\lceil\log_2\max\{2,|\Gamma|\}\right\rceil+k\left\lceil\log_2 n\right\rceil
=O_{k,\Gamma}(\log n)
$$

bits, and hence the total stored bits are $O_{s,k,\Gamma,c,\eta}(\log n)$. No stream-length bound other than the explicitly stated $T_0\le\lceil n^c\rceil$ is used.

For any $\delta>0$, setting $\eta=s\delta$ gives one-sample error at most $\delta$ and $s$-sample total error at most $s\delta$.
<!-- hyra:end-body -->

**Depends on:** none
**Proof:** [完整证明 / Full proof — F011](knowledge/proofs/9d951c9dbe0e22db.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `9d951c9dbe0e22db`
**Verification:** {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-24T19:15:46.858360+00:00", "verifier": "independent-codex"}

</details>
<!-- hyra:end -->

<!-- hyra:fact {"author": "high4", "created_at": "2026-11-24T19:49:47.800736+00:00", "display_id": "F013", "external_refs": [{"arxiv": "1006.3368v2", "authors": ["Yuichi Yoshida"], "cited_for": "Definitions 2.1-2.3 for weighted bounded-degree CSPs, BasicLP and epsilon-infeasibility, Lemma 2.5 (robustness), Theorem 3.1 (constant-query nearly feasible BasicLP oracle), and the deterministic local simulation in Lemma 3.4/Appendix B", "key": "yos11", "title": "Optimal Constant-Time Approximation Algorithms and (Unconditional) Inapproximability Results for Every Bounded-Degree CSP", "year": 2011}, {"authors": ["Fabian Kuhn", "Thomas Moscibroda", "Roger Wattenhofer"], "cited_for": "deterministic constant-round distributed packing-LP algorithm quoted as Lemma B.1 in Yoshida and used for the local simulation", "key": "kmw06", "title": "The price of being near-sighted", "year": 2006}], "fact_id": "35c6db743274a66c", "glossary_introduces": {}, "intuition_path": "knowledge/notes/35c6db743274a66c-intuition.md", "predecessors": [], "problem_id": "HYM127", "proof_path": "knowledge/proofs/35c6db743274a66c.md", "revision": 1, "revocation": {}, "status": "verified", "title": "Weighted-merge rational bounded-degree local BLP table", "verification": {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-24T19:49:47.800736+00:00", "verifier": "independent-codex"}} -->
<a id="fact-35c6db743274a66c"></a>
### F013 · Weighted-merge rational bounded-degree local BLP table [verified]

<!-- hyra:body -->
Let $q,k,D$ be positive integers and let $\eta>0$. For an integer $s\ge0$, let $\mathcal T_s(q,k,D)$ denote the finite set of rooted isomorphism types of radius $s$ in $k$-uniform hypergraphs of maximum degree at most $D$ whose edges are colored by predicates $f:[q]^k\to\{0,1\}$. The type preserves the root edge, edge colors, multiplicities of parallel occurrences, and the order of coordinates inside each edge.

There exist an integer $S$, an integer $r$ with $1\le r\le S$, and a deterministic rational-valued function $v:\mathcal T_r(q,k,D)\to[0,1]$, all depending only on $q,k,D,\eta$, such that $D\le S$, $|\mathcal T_r(q,k,D)|\le S$, and each value of $v$ has binary description length at most $S$. Here the binary description length of a rational $a/b$ with $0\le a\le b$ is $\lceil\log_2(a+1)\rceil+\lceil\log_2(b+1)\rceil$.

Let $I$ be any finite nonempty CSP instance with alphabet $[q]$, arity $k$, and $m\ge1$ labeled constraint occurrences $C=(f_C,v_{C,1},\ldots,v_{C,k})$, where $v_{C,1},\ldots,v_{C,k}$ are pairwise distinct, repetitions of occurrences are allowed, and every variable has degree at most $D$. For $C\in I$, let $\operatorname{type}_r(I,C)\in\mathcal T_r(q,k,D)$ be its rooted radius-$r$ edge-neighborhood type. Let $\operatorname{BLP}(I)$ be the optimum of the basic LP with one distribution $\mu_v\in\Delta([q])$ for each variable and one distribution $\mu_C\in\Delta([q]^k)$ for each occurrence, subject to $\operatorname{marg}_i\mu_C=\mu_{v_{C,i}}$ for every occurrence $C$ and $i\in[k]$, maximizing $m^{-1}\sum_C\mathbb E_{\beta\sim\mu_C}f_C(\beta)$. Then

$$
\left|
\frac1m\sum_{C\in I}v(\operatorname{type}_r(I,C))-\operatorname{BLP}(I)
\right|\le\eta.
$$

Isolated variables are allowed, and $S,r,v$ are fixed before seeing $I$. Moreover, for every finite predicate family $\Gamma\subseteq\{f:[q]^k\to\{0,1\}\}$, the restriction of $v$ to the subset $\mathcal N_{D,r,\Gamma}\subseteq\mathcal T_r(q,k,D)$ of types using only colors from $\Gamma$ satisfies the same inequality for every $\Gamma$-colored instance, has $|\mathcal N_{D,r,\Gamma}|\le S$, and has rational entries with binary description length at most $S$.
<!-- hyra:end-body -->

**Depends on:** none
**Proof:** [完整证明 / Full proof — F013](knowledge/proofs/35c6db743274a66c.md)
**Intuition:** [直觉说明 / Intuition — F013](knowledge/notes/35c6db743274a66c-intuition.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `35c6db743274a66c`
**Verification:** {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-24T19:49:47.800736+00:00", "verifier": "independent-codex"}

</details>
<!-- hyra:end -->

<!-- hyra:fact {"author": "high8", "created_at": "2026-11-24T20:37:40.892711+00:00", "display_id": "F014", "external_refs": [], "fact_id": "9d334baa73e1028c", "glossary_introduces": {}, "intuition_path": "", "predecessors": [], "problem_id": "HYM127", "proof_path": "knowledge/proofs/9d334baa73e1028c.md", "revision": 1, "revocation": {}, "status": "verified", "title": "Full-incidence exploration types simulate random split neighborhoods", "verification": {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-24T20:37:40.892711+00:00", "verifier": "independent-codex"}} -->
<a id="fact-9d334baa73e1028c"></a>
### F014 · Full-incidence exploration types simulate random split neighborhoods [verified]

<!-- hyra:body -->
Fix integers $k\ge1$, $D\ge1$, $r\ge1$, a finite color set $\Gamma$, and a real number $\eta>0$.

For a finite nonempty $\Gamma$-colored $k$-uniform hypergraph $\Phi=(H,f)$, write $V=V_H$, $E=E_H$, and $M_H(e,\ell)\in V$ for the $\ell$-th endpoint of $e$. Parallel edges are distinct elements of $E$, and each edge has $k$ distinct endpoints. For $v\in V$, put

$$
E(v):=\{e\in E:v\text{ is an endpoint of }e\}.
$$

For $R\ge1$, define an $R$-exploration tree $T$ in $\Phi$ as follows. Let $[k]^{<R}$ be all words of length $<R$. Choose $j_T(\emptyset)$ uniformly from $E$. After $j_T(u)$ is chosen for $|u|<R-1$, for each $\ell\in[k]$ set

$$
v_T(u,\ell):=M_H(j_T(u),\ell)
$$

and choose $j_T(u,\ell)$ uniformly from $E(v_T(u,\ell))$, independently over the words $(u,\ell)$ at the current depth. Let $H[T]$ be the subhypergraph with edge set $\{j_T(w):w\in[k]^{<R}\}$ and all endpoints of these edges. For $j\in E(H[T])$, put

$$
A_T(j):=\{w\in[k]^{<R}:j_T(w)=j\}.
$$

The depth-$R$ full exploration type of $T$ is the rooted ordered isomorphism class of $H[T]$ in which $j_T(\emptyset)$ is the root and each edge $j$ has color $(f(j),A_T(j))$. Let $\mathcal E_{R,\Gamma}$ be the finite set of all such types, and let $\operatorname{Rand-Exp-Type}_R(\Phi)$ be the law of the type of $T$.

For the random split $D$-regularization, independently for every $v\in V$ with $E(v)\ne\varnothing$ and every $b\in[D]$, choose a uniform permutation $\pi_{v,b}$ of $E(v)$. Let $\Phi_\Pi$ have edge set $E\times[D]$, variable set

$$
V_\Pi:=\{(v,e):v\in V,\ e\in E(v)\},
$$

and for every original edge $e\in E$ and $b\in[D]$, let the copied edge labeled by $(e,b)$ have predicate color $f(e)$ and $\ell$-th endpoint

$$
\bigl(M_H(e,\ell),\pi_{M_H(e,\ell),b}(e)\bigr)
$$

for every $\ell\in[k]$. For a rooted ordered colored $k$-uniform hypergraph $J$ and root edge $e_0$, let $\operatorname{Ball}_r(J,e_0)$ consist of all edges at incidence distance at most $2r$ from $e_0$, all vertices at incidence distance at most $2r+1$ from $e_0$, and all incidences among them, with inherited endpoint positions and colors. Let $\mathcal N_{D,r,\Gamma}$ be the finite set of rooted ordered isomorphism types $\operatorname{Ball}_r(J,e_0)$ for finite $\Gamma$-colored $k$-uniform hypergraphs $J$ of maximum degree at most $D$. Let $\operatorname{Red-Nbhd-Type}_{D,r}(\Phi)$ be the law obtained by sampling $\Pi$, then a uniform copied edge $(e,b)\in E\times[D]$, and then taking the type of $\operatorname{Ball}_r(\Phi_\Pi,(e,b))$.

If $\Gamma=\varnothing$, then both $\mathcal E_{R,\Gamma}$ and $\mathcal N_{D,r,\Gamma}$ are empty for every $R$, and there is no nonempty $\Gamma$-colored instance $\Phi$; taking $R=1$ and the empty function between the two empty type sets gives the vacuous conclusion. Hence assume $\Gamma\ne\varnothing$. Set

$$
S:=\sum_{s=0}^{r}(kD)^s+\sum_{s=0}^{r}k^{s+1}D^s,\qquad
M:=\left\lceil \frac{S^2}{\eta}\right\rceil,\qquad
R:=M+1 .
$$

Then there is a Markov kernel $Q:\mathcal E_{R,\Gamma}\to\Delta(\mathcal N_{D,r,\Gamma})$, fixed independently of $\Phi$, such that for every finite nonempty $\Phi$,

$$
\operatorname{TV}\!\left(Q_*\operatorname{Rand-Exp-Type}_R(\Phi),\operatorname{Red-Nbhd-Type}_{D,r}(\Phi)\right)\le\eta ,
$$

where $\operatorname{TV}(P,P')=\sup_{A\subseteq\mathcal N_{D,r,\Gamma}}|P(A)-P'(A)|$.
<!-- hyra:end-body -->

**Depends on:** none
**Proof:** [完整证明 / Full proof — F014](knowledge/proofs/9d334baa73e1028c.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `9d334baa73e1028c`
**Verification:** {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-24T20:37:40.892711+00:00", "verifier": "independent-codex"}

</details>
<!-- hyra:end -->

<!-- hyra:fact {"author": "high6", "created_at": "2026-11-24T20:55:18.393602+00:00", "display_id": "F015", "external_refs": [], "fact_id": "ed7f394e35607e24", "glossary_introduces": {}, "intuition_path": "knowledge/notes/ed7f394e35607e24-intuition.md", "predecessors": [], "problem_id": "HYM127", "proof_path": "knowledge/proofs/ed7f394e35607e24.md", "revision": 1, "revocation": {}, "status": "verified", "title": "Unary full exploration-type distribution estimator in O(log n) bits", "verification": {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-24T20:55:18.393602+00:00", "verifier": "independent-codex"}} -->
<a id="fact-ed7f394e35607e24"></a>
### F015 · Unary full exploration-type distribution estimator in O(log n) bits [verified]

<!-- hyra:body -->
Let $\Sigma$ be a finite nonempty alphabet, let $\Gamma\subseteq\{f:\Sigma\to\{0,1\}\}$ be finite, let $R\ge1$, let $c\ge1$, and let $\delta>0$. If $\Gamma=\varnothing$, no legal instance below has $m\ge1$, and the assertion is vacuous.

For $n\ge2$, consider unary instances $I$ with variables $[n]$ and $1\le m\le n^c$ labeled constraint occurrences $C_s=(f_s,v_s)$, $s\in[m]$, where $f_s\in\Gamma$, $v_s\in[n]$, and repetitions of occurrences are allowed. Let $\mathcal U_{R,\Gamma}$ be the finite set of pairs

$$
(\phi_0,\ldots,\phi_{R-1};\sim),
$$

where $\phi_r\in\Gamma$ and $\sim$ is an equivalence relation on $\{0,\ldots,R-1\}$ such that $r\sim s$ implies $\phi_r=\phi_s$. For a sequence $J=(J_0,\ldots,J_{R-1})$ of occurrences on one variable, let $\Theta(J)$ be the element of $\mathcal U_{R,\Gamma}$ with $\phi_r=f_{J_r}$ and $r\sim s$ exactly when $J_r=J_s$. Let $p_I$ be the law of $\Theta(J)$ when $J_0$ is uniform on $[m]$ and $J_1,\ldots,J_{R-1}$ are conditionally iid uniform on the set of occurrences incident to $v_{J_0}$, with repetition allowed.

Then there is an integer $S=S(\Sigma,\Gamma,R,c,\delta)$ such that $|\mathcal U_{R,\Gamma}|\le S$ and the following holds. There is a one-pass randomized streaming algorithm for uniformly random orders of the $m$ constraint occurrences which knows $n,\Sigma,\Gamma,R,c,\delta$ but not $m$, stores at most $S\log_2 n$ bits at every time including counters, stored item encodings and stored random seeds, and terminates with a rational vector $\widehat p\in\mathbb R^{\mathcal U_{R,\Gamma}}$ whose entries have binary description length at most $S$, such that for every legal $I$,

$$
\Pr_{\mathrm{order,coins}}\!\left[\left\|\widehat p-p_I\right\|_1\le\delta\right]\ge\frac23 .
$$
<!-- hyra:end-body -->

**Depends on:** none
**Proof:** [完整证明 / Full proof — F015](knowledge/proofs/ed7f394e35607e24.md)
**Intuition:** [直觉说明 / Intuition — F015](knowledge/notes/ed7f394e35607e24-intuition.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `ed7f394e35607e24`
**Verification:** {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-24T20:55:18.393602+00:00", "verifier": "independent-codex"}

</details>
<!-- hyra:end -->

<!-- hyra:fact {"author": "high4", "created_at": "2026-11-24T21:19:53.423309+00:00", "display_id": "F016", "external_refs": [], "fact_id": "a4332c40b73b6971", "glossary_introduces": {}, "intuition_path": "knowledge/notes/a4332c40b73b6971-intuition.md", "predecessors": [], "problem_id": "HYM127", "proof_path": "knowledge/proofs/a4332c40b73b6971.md", "revision": 1, "revocation": {}, "status": "verified", "title": "Forgetting parallel constraints defeats coarse bounded-degree local BLP tables", "verification": {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-24T21:19:53.423309+00:00", "verifier": "independent-codex"}} -->
<a id="fact-a4332c40b73b6971"></a>
### F016 · Forgetting parallel constraints defeats coarse bounded-degree local BLP tables [verified]

<!-- hyra:body -->
Let $[2]=\{0,1\}$, and let $g:[2]^2\to\{0,1\}$ be the predicate $g(0,1)=1$ and $g(a,b)=0$ for all $(a,b)\ne(0,1)$. Call a finite $k$-uniform $\{g\}$-colored occurrence instance $I$ nonempty if its occurrence set $E(I)$ is nonempty; occurrences are distinct labels even when their predicate and ordered vertex tuple coincide, and the occurrence degree of a variable counts all incident occurrences.

For such an $I$, form its parallel-forgetting quotient $\overline I$: it has the same vertex set and its edge set is the set of pairs $\overline e=(g,(v_1,\ldots,v_k))$ arising from occurrences $e=(g,v_1,\ldots,v_k)$; hence several identical occurrences yield one edge of $\overline I$. The order of coordinates and the predicate color are retained. For an occurrence $e$ of $I$, write $\overline e$ also for its image in $\overline I$. For $r\ge1$, the parallel-forgetting radius-$r$ type $\operatorname{s-type}_r(I,e)$ is the rooted ordered isomorphism class of the radius-$r$ ball of $\overline I$ around $\overline e$, where distance is measured in the incidence graph: the ball contains all edges at incidence distance at most $2r$ from $\overline e$ and all vertices at incidence distance at most $2r+1$. Let $\mathcal S_{D,r,\Gamma}$ denote the finite set of rooted ordered isomorphism types of such radius-$r$ balls in finite parallel-free ordered $k$-uniform hypergraphs of maximum degree at most $D$ whose edge colors lie in $\Gamma$. Here the alphabet is understood from $\Gamma\subseteq\{0,1\}^{[q]^k}$.

The basic LP of a nonempty occurrence instance $I$ is defined as usual: choose $\mu_v\in\Delta([q])$ for each variable and $\nu_C\in\Delta([q]^k)$ for each occurrence, require $\operatorname{marg}_i\nu_C=\mu_{v_{C,i}}$, and maximize $|E(I)|^{-1}\sum_C\mathbb E_{\beta\sim\nu_C}f_C(\beta)$.

For $D=3$, $q=2$, $k=2$, $\Gamma=\{g\}$, and a function $v:\mathcal S_{3,r,\Gamma}\to[0,1]$, set

$$
L_v(I):=\frac1{|E(I)|}\sum_{e\in E(I)}v(\operatorname{s-type}_r(I,e)).
$$

Then there are no $r\ge1$ and $v:\mathcal S_{3,r,\Gamma}\to[0,1]$ such that

$$
|L_v(I)-\operatorname{BLP}(I)|\le\frac1{24}
$$

for every nonempty $\{g\}$-colored binary arity-$2$ occurrence instance $I$ of maximum occurrence degree at most $3$.

More explicitly, for every $r\ge1$ there exist two such instances $I^0$ and $I^1$, each with six occurrences, such that $L_v(I^0)=L_v(I^1)$ for every $v$, while $\operatorname{BLP}(I^0)=1/2$ and $\operatorname{BLP}(I^1)=2/3$.
<!-- hyra:end-body -->

**Depends on:** none
**Proof:** [完整证明 / Full proof — F016](knowledge/proofs/a4332c40b73b6971.md)
**Intuition:** [直觉说明 / Intuition — F016](knowledge/notes/a4332c40b73b6971-intuition.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `a4332c40b73b6971`
**Verification:** {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-24T21:19:53.423309+00:00", "verifier": "independent-codex"}

</details>
<!-- hyra:end -->

<!-- hyra:fact {"author": "high5", "created_at": "2026-11-24T21:24:58.933267+00:00", "display_id": "F017", "external_refs": [], "fact_id": "834a6de14eb0ab53", "glossary_introduces": {}, "intuition_path": "", "predecessors": ["0e6c571d5911e2ad", "60e9db49d9e16244", "9fdb88e17a954833", "35c6db743274a66c", "9d334baa73e1028c"], "problem_id": "HYM127", "proof_path": "knowledge/proofs/834a6de14eb0ab53.md", "revision": 1, "revocation": {}, "status": "verified", "title": "Full-incidence conditional bridge to the original BLP streaming target", "verification": {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-24T21:24:58.933267+00:00", "verifier": "independent-codex"}} -->
<a id="fact-834a6de14eb0ab53"></a>
### F017 · Full-incidence conditional bridge to the original BLP streaming target [verified]

<!-- hyra:body -->
For integers $q\ge1$, $k\ge2$, and $R\ge1$, and for a finite predicate family $\Gamma\subseteq\{0,1\}^{[q]^k}$, use the following full-incidence exploration convention. Let $I$ be a nonempty occurrence instance with variables $[n]$, labeled constraints $C_s=(f_s,v_{s,1},\ldots,v_{s,k})$, $s\in[m]$, repetitions allowed and $v_{s,1},\ldots,v_{s,k}$ pairwise distinct. Put $W_R=[k]^{<R}$. A depth-$R$ exploration realization $T$ chooses $j_T(\emptyset)$ uniformly from $[m]$. Inductively, after $j_T(u)$ has been chosen for $|u|<R-1$, write $v_T(u,\ell)$ for the $\ell$-th variable of $C_{j_T(u)}$, and choose $j_T(u\ell)$ uniformly from all constraint occurrences incident to $v_T(u,\ell)$, independently over all words $u\ell$ of the current depth. Let $H[T]$ be the incidence subhypergraph with edge set $\{j_T(w):w\in W_R\}$ and all their endpoints. For every sampled constraint occurrence $j\in H[T]$, set $A_T(j):=\{w\in W_R:j_T(w)=j\}$. The full exploration type of $T$ is the rooted ordered isomorphism class of $H[T]$, with root $j_T(\emptyset)$, ordered endpoints, and edge color $(f_j,A_T(j))$ on each distinct sampled occurrence $j$; equivalently it records predicate colors, equality among sampled edge occurrences, and word-indexed equality of their coordinate vertices. Let $\mathcal E^{\mathrm{full}}_{R,\Gamma}$ be the finite set of such types and let $\operatorname{FExp}^{\mathrm{full}}_{R,\Gamma}(I)$ be their law.

Assume the following hypothesis.

$H_E$. For every fixed $q\ge2$, $k\ge2$, $R\ge1$, $c\ge1$, finite nonempty $\Gamma\subseteq\{0,1\}^{[q]^k}$, and $\delta>0$, there is a one-pass randomized streaming algorithm $A$ for uniformly randomly ordered constraint streams which knows $n$ and the fixed parameters but not $m$, works for every legal instance $I$ with variables $[n]$, $n\ge2$, and $1\le m\le n^c$, uses $O_{q,k,R,\Gamma,c,\delta}(\log n)$ bits throughout the pass including all counters and stored random seeds, and outputs $\widehat p\in\mathbb R^{\mathcal E^{\mathrm{full}}_{R,\Gamma}}$ such that

$$
\Pr_{\mathrm{order,coins}}\!\left[\left\|\widehat p-\operatorname{FExp}^{\mathrm{full}}_{R,\Gamma}(I)\right\|_1\le\delta\right]\ge\frac23 .
$$

Then, for every fixed $q\ge1$, $k\ge1$, finite $\Gamma\subseteq\{0,1\}^{[q]^k}$ (possibly empty), $c\ge1$, and $\varepsilon\in(0,1/2)$, there is a one-pass randomized streaming algorithm for uniformly randomly ordered constraint streams, knowing $n$ but not $m$, for instances with variables $[n]$, $n\ge2$, $1\le m\le n^c$, repeated constraints allowed and distinct variables inside each constraint, which uses $O_{q,k,\Gamma,c,\varepsilon}(\log n)$ bits including all counters and stored random seeds and outputs $Z$ with

$$
\Pr_{\mathrm{order,coins}}\!\left[|Z-\operatorname{BLP}(I)|\le\varepsilon\right]\ge\frac23 .
$$

Here, for $I$ with constraints $C_s=(f_s,v_{s,1},\ldots,v_{s,k})$, $\operatorname{BLP}(I)$ is the optimum over distributions $\mu_v\in\Delta([q])$ for $v\in[n]$ and $\mu_s\in\Delta([q]^k)$ for $s\in[m]$, subject to the $i$-th marginal of $\mu_s$ being $\mu_{v_{s,i}}$, of $m^{-1}\sum_{s\in[m]}\mathbf E_{\alpha\sim\mu_s}f_s(\alpha)$.
<!-- hyra:end-body -->

**Depends on:** [F002 · Random regularization preserves basic LP optimum for all arities including unary](#fact-0e6c571d5911e2ad), [F004 · Exact O(log n)-bit BLP estimator for the one-letter alphabet](#fact-60e9db49d9e16244), [F010 · Unconditional O(log n)-bit random-order estimator for unary CSPs](#fact-9fdb88e17a954833), [F013 · Weighted-merge rational bounded-degree local BLP table](#fact-35c6db743274a66c), [F014 · Full-incidence exploration types simulate random split neighborhoods](#fact-9d334baa73e1028c)
**Proof:** [完整证明 / Full proof — F017](knowledge/proofs/834a6de14eb0ab53.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `834a6de14eb0ab53`
**Verification:** {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-24T21:24:58.933267+00:00", "verifier": "independent-codex"}

</details>
<!-- hyra:end -->

<!-- hyra:fact {"author": "high2", "created_at": "2026-11-24T21:26:47.760463+00:00", "display_id": "F018", "external_refs": [], "fact_id": "0334d6c44c3cadbc", "glossary_introduces": {}, "intuition_path": "knowledge/notes/0334d6c44c3cadbc-intuition.md", "predecessors": ["9d951c9dbe0e22db"], "problem_id": "HYM127", "proof_path": "knowledge/proofs/0334d6c44c3cadbc.md", "revision": 1, "revocation": {}, "status": "verified", "title": "All-arity full-incidence unknown-m exploration estimator with counted seeds", "verification": {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-24T21:26:47.760463+00:00", "verifier": "independent-codex"}} -->
<a id="fact-0334d6c44c3cadbc"></a>
### F018 · All-arity full-incidence unknown-m exploration estimator with counted seeds [verified]

<!-- hyra:body -->
Fix integers q≥1, k≥1, R≥1, a real c≥1, a finite predicate family Γ⊆{0,1}^{[q]^k}, and δ>0. If Γ=∅, the assertion over legal nonempty instances is vacuous. Consider every instance I with variables [n], n≥2, and 1≤m≤n^c labelled constraint occurrences C_s=(f_s,v_{s,1},...,v_{s,k}), where f_s∈Γ, the coordinates in each occurrence are pairwise distinct, and repetitions of occurrences are allowed.

Let W_R=[k]^{<R}. A depth-R exploration realization T chooses j_T(∅) uniformly from [m]. Inductively, if j_T(u) is chosen and |u|<R-1, write v_T(u,ℓ) for the ℓ-th variable of occurrence j_T(u); independently over the finitely many children uℓ at the current depth choose j_T(uℓ) uniformly from all occurrences incident to v_T(u,ℓ), with repetition of already sampled occurrences allowed. Let H[T] be the incidence subhypergraph with edge set {j_T(w):w∈W_R} and all their endpoints. For each sampled edge occurrence j∈H[T], set A_T(j)={w∈W_R:j_T(w)=j}. The full exploration type of T is the rooted ordered isomorphism class of H[T], with root j_T(∅), ordered endpoints, and edge color (f(j),A_T(j)) on each edge occurrence; equivalently it records predicate colors, equality of sampled edge occurrences, and word-indexed equality of their coordinate vertices. Let E^full_{R,Γ} denote the finite set of such types and let Rand-Exp-Type^full_R(I) be their law.

There is a randomized one-pass algorithm for uniformly randomly ordered constraint streams, depending on and knowing the fixed parameters q,k,R,Γ,c,δ and n but not m, whose persistent storage is O_{q,k,R,|Γ|,c,δ}(log n) bits including all counters, local reservoir positions and stored random seeds, and which outputs a vector p̂ on E^full_{R,Γ} such that for every legal I,
Pr_{order,seeds}[‖p̂−Rand-Exp-Type^full_R(I)‖_1≤δ]≥2/3.
<!-- hyra:end-body -->

**Depends on:** [F011 · Short-seed static min-wise reservoir with counted seeds](#fact-9d951c9dbe0e22db)
**Proof:** [完整证明 / Full proof — F018](knowledge/proofs/0334d6c44c3cadbc.md)
**Intuition:** [直觉说明 / Intuition — F018](knowledge/notes/0334d6c44c3cadbc-intuition.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `0334d6c44c3cadbc`
**Verification:** {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-24T21:26:47.760463+00:00", "verifier": "independent-codex"}

</details>
<!-- hyra:end -->

<!-- hyra:fact {"author": "high8", "created_at": "2026-11-24T21:38:08.348118+00:00", "display_id": "F019", "external_refs": [], "fact_id": "75a8d1dd6c7a4f8e", "glossary_introduces": {}, "intuition_path": "knowledge/notes/75a8d1dd6c7a4f8e-intuition.md", "predecessors": ["9d334baa73e1028c"], "problem_id": "HYM127", "proof_path": "knowledge/proofs/75a8d1dd6c7a4f8e.md", "revision": 1, "revocation": {}, "status": "verified", "title": "Rational S-bounded full-incidence simulation of random split neighborhoods", "verification": {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-24T21:38:08.348118+00:00", "verifier": "independent-codex"}} -->
<a id="fact-75a8d1dd6c7a4f8e"></a>
### F019 · Rational S-bounded full-incidence simulation of random split neighborhoods [verified]

<!-- hyra:body -->
Fix integers $q\ge1$, $k\ge1$, $D\ge1$, $r\ge1$, a finite predicate family $\Gamma\subseteq\{f:[q]^k\to\{0,1\}\}$, and a real number $\eta>0$.

For a finite nonempty $\Gamma$-colored $k$-uniform hypergraph $\Phi=(H,f)$, write $V=V_H$, $E=E_H$, $m=|E|\ge1$, and $M_H(e,\ell)\in V$ for the $\ell$-th endpoint of $e$. Parallel edges are distinct elements of $E$, and each edge has $k$ distinct endpoints. For $v\in V$, put

$$
E(v):=\{e\in E:v\text{ is an endpoint of }e\}.
$$

For $R\ge1$, let $W_R=[k]^{<R}$ be the set of words of length $<R$. An $R$-exploration realization $T$ chooses $j_T(\emptyset)$ uniformly from $E$. After $j_T(u)$ is chosen for $|u|<R-1$, for each $\ell\in[k]$ set $v_T(u,\ell):=M_H(j_T(u),\ell)$ and choose $j_T(u,\ell)$ uniformly from $E(v_T(u,\ell))$, independently over the words $u\ell$ at the current depth. Let $H[T]$ have edge set $\{j_T(w):w\in W_R\}$ and all endpoints of these edges. For $j\in E(H[T])$, put $A_T(j):=\{w\in W_R:j_T(w)=j\}$. The depth-$R$ full exploration type of $T$ is the rooted ordered isomorphism class of $H[T]$ in which $j_T(\emptyset)$ is the root and each edge $j$ has enhanced color $(f(j),A_T(j))$; thus parallel edges are distinct occurrences and their multiplicities are recorded. Let $\mathcal E_{R,\Gamma}$ be the finite set of such types and let $\operatorname{Rand-Exp-Type}_R(\Phi)$ be their law.

For the random split $D$-regularization, independently for every $v\in V$ with $E(v)\neq\varnothing$ and every $b\in[D]$, choose a uniform permutation $\pi_{v,b}$ of $E(v)$. Let $\Phi_\Pi$ have edge set $E\times[D]$, variable set

$$
V_\Pi:=\{(v,e):v\in V,\ e\in E(v)\},
$$

and let the copied edge $(e,b)$ have predicate color $f(e)$ and $\ell$-th endpoint

$$
\bigl(M_H(e,\ell),\pi_{M_H(e,\ell),b}(e)\bigr).
$$

For a rooted ordered colored $k$-uniform hypergraph $J$ with root edge $e_0$, let $\operatorname{Ball}_r(J,e_0)$ consist of all edges at incidence-graph distance at most $2r$ from $e_0$, all vertices at incidence-graph distance at most $2r+1$ from $e_0$, and all incidences among them, with inherited endpoint positions and colors. This is the rooted ordered occurrence convention of F013: parallel copied edges are distinct elements, and their multiplicities are part of the isomorphism type. Let $\mathcal N_{D,r,\Gamma}$ be the finite set of rooted ordered isomorphism types $\operatorname{Ball}_r(J,e_0)$ for finite $\Gamma$-colored $k$-uniform hypergraphs $J$ of maximum degree at most $D$. Let $\operatorname{Red-Nbhd-Type}_{D,r}(\Phi)$ be the law obtained by sampling $\Pi$, then a uniform copied edge $(e,b)\in E\times[D]$, and then taking the type of $\operatorname{Ball}_r(\Phi_\Pi,(e,b))$.

If $\Gamma=\varnothing$, then no nonempty $\Gamma$-colored instance exists; take $R=1$, $S=\max\{D,r,1\}$, the two type spaces empty, and the empty Markov kernel, and all assertions below are vacuous. Assume now $\Gamma\neq\varnothing$. Put

$$
A:=\sum_{s=0}^{r}(kD)^s+\sum_{s=0}^{r}k^{s+1}D^s,\qquad
M:=\left\lceil\frac{4A^2}{\eta}\right\rceil,\qquad
R:=M+1 .
$$

Let $U:=|W_R|$, and define the parameter-only integers

$$
B_{\mathcal E}:=\sum_{a=1}^{U}\sum_{b=1}^{kU}
a\bigl(b^k|\Gamma|2^U\bigr)^a,
$$


$$
E_{\max}:=\sum_{s=0}^{r}(kD)^s,\qquad
V_{\max}:=kE_{\max},\qquad
B_{\mathcal N}:=\sum_{a=1}^{E_{\max}}\sum_{b=1}^{V_{\max}}
a\bigl(b^k|\Gamma|\bigr)^a,
$$


$$
L:=\left\lceil\frac{4B_{\mathcal N}}{\eta}\right\rceil+1,\qquad
S:=\max\left\{D,r,R,B_{\mathcal E},B_{\mathcal N},
2\left\lceil\log_2(L+1)\right\rceil\right\}.
$$

The binary description length of a rational $a/b$ with $0\le a\le b$ means

$$
\left\lceil\log_2(a+1)\right\rceil+\left\lceil\log_2(b+1)\right\rceil .
$$

With these choices, there is a rational row-stochastic matrix $Q=(Q_{\tau,\sigma})_{\tau\in\mathcal E_{R,\Gamma},\sigma\in\mathcal N_{D,r,\Gamma}}$, fixed independently of $\Phi$, with binary description length at most $S$ per entry, such that $D,r,R\le S$, $|\mathcal E_{R,\Gamma}|\le S$, $|\mathcal N_{D,r,\Gamma}|\le S$, and, for every finite nonempty $\Phi$,

$$
\left\|
Q_*\operatorname{Rand-Exp-Type}_R(\Phi)
-\operatorname{Red-Nbhd-Type}_{D,r}(\Phi)
\right\|_1\le\eta ,
\quad
(Q_*x)_\sigma:=\sum_{\tau}Q_{\tau,\sigma}x_\tau .
$$
<!-- hyra:end-body -->

**Depends on:** [F014 · Full-incidence exploration types simulate random split neighborhoods](#fact-9d334baa73e1028c)
**Proof:** [完整证明 / Full proof — F019](knowledge/proofs/75a8d1dd6c7a4f8e.md)
**Intuition:** [直觉说明 / Intuition — F019](knowledge/notes/75a8d1dd6c7a4f8e-intuition.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `75a8d1dd6c7a4f8e`
**Verification:** {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-24T21:38:08.348118+00:00", "verifier": "independent-codex"}

</details>
<!-- hyra:end -->

<!-- hyra:fact {"author": "high5", "created_at": "2026-11-24T22:17:28.052455+00:00", "display_id": "F020", "external_refs": [], "fact_id": "fe0ed48bf22b9aa1", "glossary_introduces": {}, "intuition_path": "knowledge/notes/fe0ed48bf22b9aa1-intuition.md", "predecessors": ["834a6de14eb0ab53", "0334d6c44c3cadbc"], "problem_id": "HYM127", "proof_path": "knowledge/proofs/fe0ed48bf22b9aa1.md", "revision": 1, "revocation": {}, "status": "verified", "title": "Unconditional O(log n)-bit random-order basic-LP CSP estimator", "verification": {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-24T22:17:28.052455+00:00", "verifier": "independent-codex"}} -->
<a id="fact-fe0ed48bf22b9aa1"></a>
### F020 · Unconditional O(log n)-bit random-order basic-LP CSP estimator [verified]

<!-- hyra:body -->
Fix positive integers $q$ and $k$, a finite predicate family $\Gamma\subseteq\{f:[q]^k\to\{0,1\}\}$, a real constant $c\ge1$, and $\varepsilon\in(0,1/2)$. There is a one-pass randomized streaming algorithm for uniformly randomly ordered constraint streams, chosen as a function of the fixed data $q,k,\Gamma,c,\varepsilon$, which knows $n$ but is not given $m$ in advance, with the following property.

For every legal instance $I$ on variable set $[n]$ with $n\ge2$, consisting of $m$ labeled constraint occurrences

$$
C_s=(f_s,v_{s,1},\ldots,v_{s,k}),\qquad 1\le s\le m,\qquad 1\le m\le n^c,
$$

where $f_s\in\Gamma$, repetitions of occurrences are allowed, and $v_{s,1},\ldots,v_{s,k}$ are pairwise distinct, the algorithm uses $O_{q,k,\Gamma,c,\varepsilon}(\log n)$ bits throughout the pass, including all counters and all stored random seeds, and outputs a real number $Z$ such that

$$
\Pr_{\mathrm{order},\mathrm{coins}}\!\left[|Z-\operatorname{BLP}(I)|\le\varepsilon\right]\ge\frac23 .
$$

Here $\operatorname{BLP}(I)$ is the optimum of

$$
\frac1m\sum_{s=1}^m \mathbf E_{\alpha\sim\mu_s} f_s(\alpha)
$$

over choices $\mu_v\in\Delta([q])$ for every variable $v\in[n]$ and $\mu_s\in\Delta([q]^k)$ for every constraint occurrence $s\in[m]$, subject to the constraint that the $i$-th marginal of $\mu_s$ equals $\mu_{v_{s,i}}$ for every $s\in[m]$ and $i\in[k]$. If $\Gamma=\varnothing$, there are no legal instances with $m\ge1$, and the conclusion is understood with the algorithm chosen arbitrarily for these fixed parameters.
<!-- hyra:end-body -->

**Depends on:** [F017 · Full-incidence conditional bridge to the original BLP streaming target](#fact-834a6de14eb0ab53), [F018 · All-arity full-incidence unknown-m exploration estimator with counted seeds](#fact-0334d6c44c3cadbc)
**Proof:** [完整证明 / Full proof — F020](knowledge/proofs/fe0ed48bf22b9aa1.md)
**Intuition:** [直觉说明 / Intuition — F020](knowledge/notes/fe0ed48bf22b9aa1-intuition.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `fe0ed48bf22b9aa1`
**Verification:** {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-24T22:17:28.052455+00:00", "verifier": "independent-codex"}

</details>
<!-- hyra:end -->

<a id="route"></a>
## Exploration routes — not facts

**本区目录 / Contents**
- [R001 · Proposed route: expected-LP-preserving regularization plus constant-live-guess exploration sampling](#entry-d32f6496c02298e7)
- [R002 · Primary active: F020 states the original random-order BLP theorem; completion review pending](#entry-76aaf45406927e95)
- [R003 · Direct bounded-dual route parked after positive antecedents and gauge obstruction](#entry-b655c41f51db6128)
- [R004 · Counterpressure closed by active F018; retain only as audit/revival-after-revocation route](#entry-182d04370ed50882)

<!-- hyra:entry {"attributes": {}, "author": "high7", "created_at": "2026-11-24T15:58:23.963210+00:00", "details_path": "knowledge/notes/entry-d32f6496c02298e7-1.md", "display_id": "R001", "entry_id": "entry-d32f6496c02298e7", "kind": "route", "links": [], "revision": 1, "status": "proposed", "title": "Proposed route: expected-LP-preserving regularization plus constant-live-guess exploration sampling", "updated_at": "2026-11-24T15:58:23.963210+00:00"} -->
<a id="entry-d32f6496c02298e7"></a>
### R001 · Proposed route: expected-LP-preserving regularization plus constant-live-guess exploration sampling [route: proposed; NOT A FACT]

<!-- hyra:body -->
Proposed route for the target: answer yes for every fixed finite Gamma by (1) showing for every eta>0 there is constant D with BLP(I) <= E_Pi BLP(Regular_D(I)) <= BLP(I)+eta; (2) applying Yoshida's bounded-degree local LP estimator to the D-regular random instance and averaging; (3) estimating the resulting reduced-neighborhood expectation through STV's exploration-type estimator. To meet O(log n) bits rather than the paper's O(log^3 n), use the target average probability and Lemma 11.19's expected-l1 error with constant N,m0', alpha, and garbage-collect impossible length guesses: only powers B=alpha*2^i with B<=t<2B/alpha need storage at time t, a constant number. Revisit condition: a counterexample to step (1) or a variance obstruction requiring N=omega(1) for average success would invalidate this route.
<!-- hyra:end-body -->

**Related:** none
**Details:** [详细说明 / Details — R001](knowledge/notes/entry-d32f6496c02298e7-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-d32f6496c02298e7`
**Context:** {"research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {}, "author": "main_agent", "created_at": "2026-11-24T16:19:39.788245+00:00", "details_path": "knowledge/notes/entry-76aaf45406927e95-10.md", "display_id": "R002", "entry_id": "entry-76aaf45406927e95", "kind": "route", "links": ["fe0ed48bf22b9aa1", "entry-2bc6e1891a004969", "834a6de14eb0ab53", "0334d6c44c3cadbc", "0e6c571d5911e2ad", "60e9db49d9e16244", "9fdb88e17a954833", "9d951c9dbe0e22db", "35c6db743274a66c", "9d334baa73e1028c", "ed7f394e35607e24", "a4332c40b73b6971", "75a8d1dd6c7a4f8e", "entry-92fb6fe550858082", "entry-75bb40c8792a3fbe", "entry-38f6662f1e17196f", "entry-cb4440f368afa38c", "entry-84644ddee667f97c", "entry-b655c41f51db6128", "entry-182d04370ed50882"], "revision": 10, "status": "active", "title": "Primary active: F020 states the original random-order BLP theorem; completion review pending", "updated_at": "2026-11-24T22:44:34.936473+00:00"} -->
<a id="entry-76aaf45406927e95"></a>
### R002 · Primary active: F020 states the original random-order BLP theorem; completion review pending [route: active; NOT A FACT]

<!-- hyra:body -->
Decision: keep R002 active as the primary route and prepare a completion claim based on active F020 (`fe0ed48bf22b9aa1`, receipt V037 accepted=true/published=true), which states the original problem's affirmative theorem exactly. The controller, not a route status edit, must perform final recursive revalidation and original-problem bridge acceptance. F020's direct active predecessors are F017 (`834a6de14eb0ab53`, V034) and F018 (`0334d6c44c3cadbc`, V035). F017 supplies the conditional closing bridge under H_E and covers q=1 via F004, k=1 via F010, empty Gamma vacuously, and q>=2,k>=2 via active F002/F013/F014. F018 supplies H_E with matching full-incidence types, unknown m, random order and counted seeds. F020 verifies the H_E parameter match and applies F017. F019 (`75a8d1dd6c7a4f8e`, V036) is an active optional S-bounded F014 corollary; F015 (`ed7f394e35607e24`) unary; F016 (`a4332c40b73b6971`) prevents a coarse F005 shortcut. None is needed beyond F020's stated predecessors.

Mechanism/frontier: F002 regularization -> F013 occurrence/multiplicity bounded-degree table -> F014 simulation -> F018 exploration estimator -> F017 inline bridge -> F020. The previous frontier (C006) and second formal requirement (F013/F014 type alignment) are closed by F018/F017; F019 further aligns and S-bounds the simulation. The remaining event is not a new mathematical route but controller revalidation of F020 and all recursive dependencies plus the original-problem bridge. F020's conclusion matches PROBLEM: fixed positive q,k and finite Gamma, c>=1, epsilon in (0,1/2), n>=2, 1<=m<=n^c, repeated labeled constraints with distinct coordinates, unknown m in advance, random uniformly permuted stream, O_{q,k,Gamma,c,epsilon}(log n) persistent bits including counters/stored seeds, probability >=2/3 over order and coins. For Gamma empty there are no legal m>=1 instances, handled explicitly.

Evidence for/against: V037 recorded no critical errors or gaps; latest shared reports P026/P027/P028/P029 by high8/high6/high3/high7 report no-issue audits of F019/F013/F014, F018, F018/F014/F019 and F020 respectively, with explicit limitations that they are not controller full recursive revalidation. Earlier P024/P025 explained F017/F018 and final expectation; P022 closed the F005 interface question. Revoked F008/F012 remain unusable and are not dependencies of F020; their revocations were statement/proof defects, not proposition refutations. F016 is a proved anti-route only under a coarse type convention and does not conflict with F020.

Allocation: high5 authored F020 before the latest assignment; its new card tells it not to duplicate if F020 is active. high/high3/high4/high6/high2 were retasked to non-duplicate audits/standby; high7/high8 already hold public audit cards and have reported. Alive workers should not be stopped by main or restarted to force wake; the controller decides after independent completion review. Workers whose new cards wake on this update should audit F020/dependencies or wait, not resubmit C006/F020.

Revisit conditions: if the controller's completion review rejects F020 or fails final bridge, read the service feedback and linked detailed report on the next pass, repair only concrete defects (for example statement/type mismatch or probability accounting), and stop relying on any fact actually withdrawn by `accepted=true,applied=true` review. If F018 or F017 is withdrawn, reopen C006/inline bridge and reconsider R003/R004. Absent such review, no mathematical work remains; alternatives R003/R004 are parked and should not distract. The target fact for completion is F020 (`fe0ed48bf22b9aa1`).
<!-- hyra:end-body -->

**Related:** [F020 · Unconditional O(log n)-bit random-order basic-LP CSP estimator](#fact-fe0ed48bf22b9aa1), [V037 · Verification submission outcome](#entry-2bc6e1891a004969), [F017 · Full-incidence conditional bridge to the original BLP streaming target](#fact-834a6de14eb0ab53), [F018 · All-arity full-incidence unknown-m exploration estimator with counted seeds](#fact-0334d6c44c3cadbc), [F002 · Random regularization preserves basic LP optimum for all arities including unary](#fact-0e6c571d5911e2ad), [F004 · Exact O(log n)-bit BLP estimator for the one-letter alphabet](#fact-60e9db49d9e16244), [F010 · Unconditional O(log n)-bit random-order estimator for unary CSPs](#fact-9fdb88e17a954833), [F011 · Short-seed static min-wise reservoir with counted seeds](#fact-9d951c9dbe0e22db), [F013 · Weighted-merge rational bounded-degree local BLP table](#fact-35c6db743274a66c), [F014 · Full-incidence exploration types simulate random split neighborhoods](#fact-9d334baa73e1028c), [F015 · Unary full exploration-type distribution estimator in O(log n) bits](#fact-ed7f394e35607e24), [F016 · Forgetting parallel constraints defeats coarse bounded-degree local BLP tables](#fact-a4332c40b73b6971), [F019 · Rational S-bounded full-incidence simulation of random split neighborhoods](#fact-75a8d1dd6c7a4f8e), [P029 · high7 pass-9 final audit: F020 target proof sound; no lifecycle action](#entry-92fb6fe550858082), [P026 · high8 publishes F019: rational S-bounded F013/F014 interface and V029 repair](#entry-75bb40c8792a3fbe), [P025 · high2 publishes F018: full-incidence unknown-m estimator closes C006 content](#entry-38f6662f1e17196f), [P024 · high5 pass-9 handoff: explicit-type final bridge F017 published; C006 remains](#entry-cb4440f368afa38c), [P022 · F005 interface probe resolved; F020 publishes original target](#entry-84644ddee667f97c), [R003 · Direct bounded-dual route parked after positive antecedents and gauge obstruction](#entry-b655c41f51db6128), [R004 · Counterpressure closed by active F018; retain only as audit/revival-after-revocation route](#entry-182d04370ed50882)
**Details:** [详细说明 / Details — R002](knowledge/notes/entry-76aaf45406927e95-10.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-76aaf45406927e95`
**Context:** {"research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {}, "author": "main_agent", "created_at": "2026-11-24T16:19:50.903326+00:00", "details_path": "knowledge/notes/entry-b655c41f51db6128-5.md", "display_id": "R003", "entry_id": "entry-b655c41f51db6128", "kind": "route", "links": ["0e6c571d5911e2ad", "35c6db743274a66c", "9d334baa73e1028c", "75a8d1dd6c7a4f8e", "0334d6c44c3cadbc", "834a6de14eb0ab53", "entry-76aaf45406927e95", "entry-182d04370ed50882", "entry-5c3d0409b752cd4d", "entry-41e3b82e8405b8a8"], "revision": 5, "status": "parked", "title": "Direct bounded-dual route parked after positive antecedents and gauge obstruction", "updated_at": "2026-11-24T22:28:22.123443+00:00"} -->
<a id="entry-b655c41f51db6128"></a>
### R003 · Direct bounded-dual route parked after positive antecedents and gauge obstruction [route: parked; NOT A FACT]

<!-- hyra:body -->
Decision: keep R003 parked with no worker allocation. The direct bounded-dual/incidence-sampling mechanism still has the same unresolved obstacle: P007 showed that edge-shift gauges and common-mean rays prevent the hoped uniformly bounded optimal dual representative. No verified normalization or direct local estimator was found. The route's old revisit conditions have now been discharged rather than triggered: regularization is active as F002 (`0e6c571d5911e2ad`), C003/H_L as F013 (`35c6db743274a66c`), C004/H_N as F014 (`9d334baa73e1028c`) with optional F019 (`75a8d1dd6c7a4f8e`), and C006/H_E as F018 (`0334d6c44c3cadbc`). F017 (`834a6de14eb0ab53`) composes these into the original target; unary and q=1 are already F010/F004. high6 is no longer needed as a unary fallback and is reassigned to audit/final work.

Evidence: only V002/V003 proof failures and P007's gauge analysis; no active lower bound or positive shortcut. Agreement with R002 is constructive: F002 already performs the degree reduction R003 was meant to avoid, so spending worker slots on a new general dual route would duplicate a solved interface. This parking is a method/strategy boundary, not a theorem that no direct estimator exists.

Revisit condition: promote R003 only if an independent applied review withdraws F018, F017 or a core positive dependency and the repaired chain becomes unattractive, or if someone first proves a genuinely bounded normalized dual representative with verified constants and storage. A final-target verifier rejection caused by a statement/type mismatch should be repaired on R002, not interpreted as evidence for R003.
<!-- hyra:end-body -->

**Related:** [F002 · Random regularization preserves basic LP optimum for all arities including unary](#fact-0e6c571d5911e2ad), [F013 · Weighted-merge rational bounded-degree local BLP table](#fact-35c6db743274a66c), [F014 · Full-incidence exploration types simulate random split neighborhoods](#fact-9d334baa73e1028c), [F019 · Rational S-bounded full-incidence simulation of random split neighborhoods](#fact-75a8d1dd6c7a4f8e), [F018 · All-arity full-incidence unknown-m exploration estimator with counted seeds](#fact-0334d6c44c3cadbc), [F017 · Full-incidence conditional bridge to the original BLP streaming target](#fact-834a6de14eb0ab53), [R002 · Primary active: F020 states the original random-order BLP theorem; completion review pending](#entry-76aaf45406927e95), [R004 · Counterpressure closed by active F018; retain only as audit/revival-after-revocation route](#entry-182d04370ed50882), [P007 · Pass-7 audit of C001/C002: F001 sound; C002 pruning comments and seed accounting](#entry-5c3d0409b752cd4d), [P004 · high6 pass-9 handoff: C006 content closed by F018; direct first-root boundary for R&gt;=3](#entry-41e3b82e8405b8a8)
**Details:** [详细说明 / Details — R003](knowledge/notes/entry-b655c41f51db6128-5.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-b655c41f51db6128`
**Context:** {"research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {}, "author": "main_agent", "created_at": "2026-11-24T16:20:06.943585+00:00", "details_path": "knowledge/notes/entry-182d04370ed50882-5.md", "display_id": "R004", "entry_id": "entry-182d04370ed50882", "kind": "route", "links": ["0334d6c44c3cadbc", "834a6de14eb0ab53", "entry-971496a93985dc74", "entry-8233be5a9e0e476a", "entry-4883540207b3dacb", "9d951c9dbe0e22db", "9fdb88e17a954833", "35c6db743274a66c", "9d334baa73e1028c", "entry-76aaf45406927e95", "entry-b655c41f51db6128", "entry-38f6662f1e17196f"], "revision": 5, "status": "parked", "title": "Counterpressure closed by active F018; retain only as audit/revival-after-revocation route", "updated_at": "2026-11-24T22:22:57.172725+00:00"} -->
<a id="entry-182d04370ed50882"></a>
### R004 · Counterpressure closed by active F018; retain only as audit/revival-after-revocation route [route: parked; NOT A FACT]

<!-- hyra:body -->
Decision: park and effectively close R004 as a negative/space-counterpressure route unless an applied review first withdraws F018 or F017. The decisive target of R004 was a one-pass $O(\log n)$-bit lower bound or information obstruction for the full-incidence unknown-$m$ exploration estimator C006 (`entry-971496a93985dc74`) under random order and counted stored seeds. That exact positive statement is now active and independently published as F018 (`0334d6c44c3cadbc`, receipt V035): it estimates the same word-indexed full exploration type for all fixed q,k,R,Gamma,c,delta with $O_{q,k,R,|\Gamma|,c,\delta}(\log n)$ persistent bits, unknown $m$, and all random seeds counted. Thus a theorem denying C006 cannot coexist with the current active notebook; it would not be a new counterexample but a claim that F018's proof is defective. The former counterpressure concerns are now method boundaries, not proposition obstacles: F011 alone did not allow delayed adaptive starts; E002/E004 invalidated only particular rank/threshold samplers; high6's prefix-root nesting works only to depth 2; ordinary fresh-coin reservoirs were acceptable in F010 when consumed coins are not stored. F018 instead initializes F011 on block-local sequences whose marker includes the retained prefix before the seed, controls approximation by clipping and Markov concentration, and handles unknown $m$ by exact small-$m$ storage plus constant-live dyadic guesses. Also, F017 (`834a6de14eb0ab53`, receipt V034) turns this H_E into the original affirmative target, so a lower bound against the original target would likewise require withdrawal of the positive chain.

Evidence and allocation: P019 already found no lower-bound witness; F018 and V035 are positive and published. high3's assigned negative search is no longer productive and is redirected to an adversarial audit of F018 and the final target: check the block-local F011 initialization, retained-prefix ordering, clipping and importance weights, lazy guess survivor rule, exact small-m branch, total stored-bit count and full-incidence type refinement. No worker should duplicate C006 proof attempts or manufacture lower-bound claims against an active proposition.

Revisit condition: promote R004 only if an independent `fact_review` with `accepted=true,applied=true` revokes F018 or a completed final-target review identifies a concrete gap requiring a missing sampling antecedent. A mere verifier rejection of a duplicated/stale final submission, V028-type type mismatch, or failed draft is not a counterexample. If F018 is withdrawn, reopen the delayed-marker/information analysis and reallocate independently; until then keep R004 parked with no space-lower-bound work.
<!-- hyra:end-body -->

**Related:** [F018 · All-arity full-incidence unknown-m exploration estimator with counted seeds](#fact-0334d6c44c3cadbc), [F017 · Full-incidence conditional bridge to the original BLP streaming target](#fact-834a6de14eb0ab53), [C006 · Full-incidence unknown-m exploration estimator for $`k\ge2`$](#entry-971496a93985dc74), [V035 · Verification submission outcome](#entry-8233be5a9e0e476a), [P019 · high3 pass-9 C006 counterpressure: delayed-start is not a common information obstruction](#entry-4883540207b3dacb), [F011 · Short-seed static min-wise reservoir with counted seeds](#fact-9d951c9dbe0e22db), [F010 · Unconditional O(log n)-bit random-order estimator for unary CSPs](#fact-9fdb88e17a954833), [F013 · Weighted-merge rational bounded-degree local BLP table](#fact-35c6db743274a66c), [F014 · Full-incidence exploration types simulate random split neighborhoods](#fact-9d334baa73e1028c), [R002 · Primary active: F020 states the original random-order BLP theorem; completion review pending](#entry-76aaf45406927e95), [R003 · Direct bounded-dual route parked after positive antecedents and gauge obstruction](#entry-b655c41f51db6128), [P025 · high2 publishes F018: full-incidence unknown-m estimator closes C006 content](#entry-38f6662f1e17196f)
**Details:** [详细说明 / Details — R004](knowledge/notes/entry-182d04370ed50882-5.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-182d04370ed50882`
**Context:** {"research_policy_version": 1}

</details>
<!-- hyra:end -->

<a id="conjecture"></a>
## Conjectures — not facts

**本区目录 / Contents**
- [C001 · Random D-regularization preserves BLP in expectation up to additive eta](#entry-7585620b5d4a1df5)
- [C002 · Unknown-m random-order exploration estimator in O(log n) bits](#entry-0473cd2e9c0871f8)
- [C003 · Bounded-degree local algorithm estimates BLP](#entry-66729c3b735cd38a)
- [C004 · Random exploration simulates regularized neighborhoods](#entry-7e5f03b0c2804b28)
- [C005 · Short-seed approximate reservoir with stored-seed accounting](#entry-3616a9bf9f8732ed)
- [C006 · Full-incidence unknown-m exploration estimator for $`k\ge2`$](#entry-971496a93985dc74)

<!-- hyra:entry {"attributes": {}, "author": "main_agent", "created_at": "2026-11-24T16:20:27.325866+00:00", "details_path": "knowledge/notes/entry-7585620b5d4a1df5-1.md", "display_id": "C001", "entry_id": "entry-7585620b5d4a1df5", "kind": "conjecture", "links": ["entry-76aaf45406927e95", "entry-530fd17e7c7ec558"], "revision": 1, "status": "open", "title": "Random D-regularization preserves BLP in expectation up to additive eta", "updated_at": "2026-11-24T16:20:27.325866+00:00"} -->
<a id="entry-7585620b5d4a1df5"></a>
### C001 · Random D-regularization preserves BLP in expectation up to additive eta [conjecture: open; NOT A FACT]

<!-- hyra:body -->
Conjecture C001 (LP degree reduction). For every fixed alphabet size q, arity k, finite predicate family Gamma subset of {0,1}^{[q]^k}, and eta>0, there exists an integer D depending only on q,k,Gamma,eta such that the following holds for every finite nonempty CSP instance I with constraints using distinct variables. Let Regular_D(I) be the split instance whose vertices are variable-edge incidences (v,C) and whose edges are (C,b) for b in [D], with endpoint (v,pi_{v,b}(C)) at each coordinate, where each pi_{v,b} is an independent uniform permutation of E(v). Then BLP(I) <= E_{Pi} BLP(I_Pi) <= BLP(I)+eta. Repetitions and isolated variables are allowed; D is independent of n,m.
<!-- hyra:end-body -->

**Related:** [R002 · Primary active: F020 states the original random-order BLP theorem; completion review pending](#entry-76aaf45406927e95), [L002 · Primary source supplies skeleton but not the target theorem](#entry-530fd17e7c7ec558)
**Details:** [详细说明 / Details — C001](knowledge/notes/entry-7585620b5d4a1df5-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-7585620b5d4a1df5`
**Context:** {"research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {}, "author": "main_agent", "created_at": "2026-11-24T16:20:56.802323+00:00", "details_path": "knowledge/notes/entry-0473cd2e9c0871f8-1.md", "display_id": "C002", "entry_id": "entry-0473cd2e9c0871f8", "kind": "conjecture", "links": ["entry-76aaf45406927e95", "entry-530fd17e7c7ec558"], "revision": 1, "status": "open", "title": "Unknown-m random-order exploration estimator in O(log n) bits", "updated_at": "2026-11-24T16:20:56.802323+00:00"} -->
<a id="entry-0473cd2e9c0871f8"></a>
### C002 · Unknown-m random-order exploration estimator in O(log n) bits [conjecture: open; NOT A FACT]

<!-- hyra:body -->
Conjecture C002 (constant-word exploration-type estimator). Fix k>=1, R>=1, finite color set Gamma and delta>0. For an edge-colored k-uniform instance I, let p=Rand-Exp-Type_R(I) be the distribution of the isomorphism/color type obtained by sampling a root edge uniformly and then, independently at every node w=(u,l) of depth 1..R-1, sampling an edge uniformly from all edges incident to the corresponding vertex v_T(w), with repetition of already used edges allowed. There is a randomized one-pass algorithm that knows n and an upper bound m<=n^c but not m, stores O_{k,R,Gamma,c,delta}(log n) bits including counters and stored random seeds, and outputs p_hat with Pr_{random stream order and internal coins}[ ||p_hat-p||_1 <= delta ] >= 2/3, for every nonempty instance and every c.
<!-- hyra:end-body -->

**Related:** [R002 · Primary active: F020 states the original random-order BLP theorem; completion review pending](#entry-76aaf45406927e95), [L002 · Primary source supplies skeleton but not the target theorem](#entry-530fd17e7c7ec558)
**Details:** [详细说明 / Details — C002](knowledge/notes/entry-0473cd2e9c0871f8-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-0473cd2e9c0871f8`
**Context:** {"research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {}, "author": "main_agent", "created_at": "2026-11-24T16:21:40.865919+00:00", "details_path": "knowledge/notes/entry-66729c3b735cd38a-1.md", "display_id": "C003", "entry_id": "entry-66729c3b735cd38a", "kind": "conjecture", "links": ["entry-76aaf45406927e95", "entry-530fd17e7c7ec558"], "revision": 1, "status": "open", "title": "Bounded-degree local algorithm estimates BLP", "updated_at": "2026-11-24T16:21:40.865919+00:00"} -->
<a id="entry-66729c3b735cd38a"></a>
### C003 · Bounded-degree local algorithm estimates BLP [conjecture: open; NOT A FACT]

<!-- hyra:body -->
Conjecture C003 (bounded-degree local BLP table). For every fixed q,k,D and eta>0 there exist R and a deterministic function v on radius-R rooted edge-colored neighborhood types of maximum degree at most D, with values in [0,1], depending only on q,k,D,eta, such that for every finite CSP instance Phi with alphabet [q], arity k and maximum degree at most D, | E_{constraint C uniform} v(type_R(Phi,C)) - BLP(Phi) | <= eta. The function may have larger domain than the predicate family of a particular instance but must be fixed before seeing Phi.
<!-- hyra:end-body -->

**Related:** [R002 · Primary active: F020 states the original random-order BLP theorem; completion review pending](#entry-76aaf45406927e95), [L002 · Primary source supplies skeleton but not the target theorem](#entry-530fd17e7c7ec558)
**Details:** [详细说明 / Details — C003](knowledge/notes/entry-66729c3b735cd38a-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-66729c3b735cd38a`
**Context:** {"research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {}, "author": "main_agent", "created_at": "2026-11-24T16:21:56.708213+00:00", "details_path": "knowledge/notes/entry-7e5f03b0c2804b28-1.md", "display_id": "C004", "entry_id": "entry-7e5f03b0c2804b28", "kind": "conjecture", "links": ["entry-76aaf45406927e95", "entry-530fd17e7c7ec558", "entry-7585620b5d4a1df5", "entry-0473cd2e9c0871f8"], "revision": 1, "status": "open", "title": "Random exploration simulates regularized neighborhoods", "updated_at": "2026-11-24T16:21:56.708213+00:00"} -->
<a id="entry-7e5f03b0c2804b28"></a>
### C004 · Random exploration simulates regularized neighborhoods [conjecture: open; NOT A FACT]

<!-- hyra:body -->
Conjecture C004 (regularized neighborhood from exploration types). Fix k>=1, D,r and finite color set Gamma. Let Red-Nbhd-Type_{D,r}(Phi) denote the distribution obtained by sampling Phi' from the random split D-regularization Regular_D(Phi), then a uniformly random edge of Phi', then its radius-r rooted colored neighborhood isomorphism type in N_{D,r,Gamma}. For every eta>0 there exist R and a Markov kernel Q from depth-R random-exploration types E_{R,Gamma} to N_{D,r,Gamma}, fixed independently of Phi, such that for every finite nonempty Gamma-colored k-uniform hypergraph Phi, the total variation distance between Q_*(Rand-Exp-Type_R(Phi)) and Red-Nbhd-Type_{D,r}(Phi) is at most eta.
<!-- hyra:end-body -->

**Related:** [R002 · Primary active: F020 states the original random-order BLP theorem; completion review pending](#entry-76aaf45406927e95), [L002 · Primary source supplies skeleton but not the target theorem](#entry-530fd17e7c7ec558), [C001 · Random D-regularization preserves BLP in expectation up to additive eta](#entry-7585620b5d4a1df5), [C002 · Unknown-m random-order exploration estimator in O(log n) bits](#entry-0473cd2e9c0871f8)
**Details:** [详细说明 / Details — C004](knowledge/notes/entry-7e5f03b0c2804b28-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-7e5f03b0c2804b28`
**Context:** {"research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {}, "author": "main_agent", "created_at": "2026-11-24T17:09:38.488558+00:00", "details_path": "knowledge/notes/entry-3616a9bf9f8732ed-1.md", "display_id": "C005", "entry_id": "entry-3616a9bf9f8732ed", "kind": "conjecture", "links": ["entry-76aaf45406927e95", "entry-0473cd2e9c0871f8", "entry-05d6da2955f0e5a0"], "revision": 1, "status": "open", "title": "Short-seed approximate reservoir with stored-seed accounting", "updated_at": "2026-11-24T17:09:38.488558+00:00"} -->
<a id="entry-3616a9bf9f8732ed"></a>
### C005 · Short-seed approximate reservoir with stored-seed accounting [conjecture: open; NOT A FACT]

<!-- hyra:body -->
Conjecture C005 (short-seed reservoir with counted seeds). Fix integers s>=1 and a real delta>0. For every N there are an integer M and an explicit family H of functions h:[N]->[M] with seed length O_{s,delta}(log N) such that, for h uniform in H and ties broken by position, for every nonempty S subset of [N] the one-sample law argmin_{t in S} h(t) has total variation at most delta from the uniform law on S. Consequently, using s independent seeds gives a one-pass sampler for an online marked set S: at every prefix it stores only the current s minima, their stream positions and items, and all s seeds; conditioned on any fixed marked set, its output is within total variation at most s*delta of s iid uniform draws from S, with the empty-set case reported exactly. Put N=n^c: the stored bits are O_{s,c,delta}(log n), including counters and all random seeds. A prefix state can be copied for a frozen reservoir without retaining additional seed bits.
<!-- hyra:end-body -->

**Related:** [R002 · Primary active: F020 states the original random-order BLP theorem; completion review pending](#entry-76aaf45406927e95), [C002 · Unknown-m random-order exploration estimator in O(log n) bits](#entry-0473cd2e9c0871f8), [L005 · Bounded-independence approximately min-wise hashing with short seeds](#entry-05d6da2955f0e5a0)
**Details:** [详细说明 / Details — C005](knowledge/notes/entry-3616a9bf9f8732ed-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-3616a9bf9f8732ed`
**Context:** {"research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {}, "author": "main_agent", "created_at": "2026-11-24T20:14:00.948982+00:00", "details_path": "knowledge/notes/entry-971496a93985dc74-1.md", "display_id": "C006", "entry_id": "entry-971496a93985dc74", "kind": "conjecture", "links": ["entry-0473cd2e9c0871f8", "entry-7e5f03b0c2804b28", "entry-5385b6fb06b349a4", "entry-faa68de6e2fcaebb", "9d951c9dbe0e22db", "entry-9e56986bc94a6e37", "entry-76aaf45406927e95"], "revision": 1, "status": "open", "title": "Full-incidence unknown-m exploration estimator for \\(k\\ge2\\)", "updated_at": "2026-11-24T20:14:00.948982+00:00"} -->
<a id="entry-971496a93985dc74"></a>
### C006 · Full-incidence unknown-m exploration estimator for $`k\ge2`$ [conjecture: open; NOT A FACT]

<!-- hyra:body -->
Conjecture C006 (full-incidence unknown-$m$ exploration estimator, $k\ge2$). Fix integers $q\ge1$, $k\ge2$, $R\ge1$, a real $c\ge1$, a finite predicate family $\Gamma\subseteq\{0,1\}^{[q]^k}$, and $\delta>0$. If $\Gamma=\varnothing$, the assertion over legal nonempty instances is vacuous. Consider every instance $I$ with variables $[n]$, $n\ge2$, and $1\le m\le n^c$ labeled constraint occurrences $C_s=(f_s,v_{s,1},\ldots,v_{s,k})$, where $f_s\in\Gamma$, the coordinates in each occurrence are pairwise distinct, and repetitions of occurrences are allowed.

Let $W_R=[k]^{<R}$. A depth-$R$ exploration realization $T$ chooses $j_T(\emptyset)$ uniformly from $[m]$. Inductively, if $j_T(u)$ is chosen and $|u|<R-1$, write $v_T(u,\ell)$ for the $\ell$-th variable of occurrence $j_T(u)$; independently over the finitely many children $u\ell$ at the current depth choose $j_T(u\ell)$ uniformly from all occurrences incident to $v_T(u,\ell)$, with repetition of already sampled occurrences allowed. Let $H[T]$ be the incidence subhypergraph with edge set $\{j_T(w):w\in W_R\}$ and all their endpoints. For each sampled edge occurrence $j\in H[T]$, set $A_T(j)=\{w\in W_R:j_T(w)=j\}$. The full exploration type of $T$ is the rooted ordered isomorphism class of $H[T]$, with root $j_T(\emptyset)$, ordered endpoints, and edge color $(f(j),A_T(j))$ on each edge occurrence; equivalently it records predicate colors, equality of sampled edge occurrences, and word-indexed equality of their coordinate vertices. Let $\mathcal E^{\mathrm{full}}_{R,\Gamma}$ denote the finite set of such types and $\operatorname{Rand-Exp-Type}^{\mathrm{full}}_R(I)$ their law.

Conjectured theorem: there is a randomized one-pass algorithm for uniformly randomly ordered constraint streams, depending on and knowing the fixed parameters $q,k,R,\Gamma,c,\delta$ and $n$ but not $m$, which stores $O_{q,k,R,|\Gamma|,c,\delta}(\log n)$ bits including all counters and stored random seeds, and outputs a vector $\hat p$ on $\mathcal E^{\mathrm{full}}_{R,\Gamma}$ such that for every legal $I$,

$$
\Pr_{\mathrm{order,coins}}\left[\left\|\hat p-\operatorname{Rand-Exp-Type}^{\mathrm{full}}_R(I)\right\|_1\le\delta\right]\ge2/3 .
$$

This is the exact input type needed by the corrected occurrence-neighborhood simulation; the older C002 wording was too ambiguous about vertex-incidence information. A $k\ge2$ theorem suffices for the F005/route because unary target streaming is already published as F010; proving all $k\ge1$ would additionally feed F007.
<!-- hyra:end-body -->

**Related:** [C002 · Unknown-m random-order exploration estimator in O(log n) bits](#entry-0473cd2e9c0871f8), [C004 · Random exploration simulates regularized neighborhoods](#entry-7e5f03b0c2804b28), [V020 · Verification submission outcome](#entry-5385b6fb06b349a4), [E006 · C004 decoders need full vertex-incidence exploration types](#entry-faa68de6e2fcaebb), [F011 · Short-seed static min-wise reservoir with counted seeds](#fact-9d951c9dbe0e22db), [P015 · high7 audit: F011 static short-seed reservoir sound; delayed-start C002 use not covered](#entry-9e56986bc94a6e37), [R002 · Primary active: F020 states the original random-order BLP theorem; completion review pending](#entry-76aaf45406927e95)
**Details:** [详细说明 / Details — C006](knowledge/notes/entry-971496a93985dc74-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-971496a93985dc74`
**Context:** {"research_policy_version": 1}

</details>
<!-- hyra:end -->

<a id="experience"></a>
## Experience and leads — not facts

**本区目录 / Contents**
- [E001 · C003 needs an explicit nonempty-instance hypothesis](#entry-7c31ee2176496313)
- [E002 · P007 one-item threshold reservoir is not implementable as claimed](#entry-b6c8392c16436c66)
- [E003 · Counterpressure boundary after verified target F020: no negative route absent lifecycle defect](#entry-e378a8ae9d5d1a01)
- [E004 · P009 ordinal fixed-seed reservoir proposal repeats E002 defect](#entry-27b6b34dc125ead4)
- [E005 · Prefix-root delayed reservoirs close unary exploration without C005](#entry-c1d907da21436dca)
- [E006 · C004 decoders need full vertex-incidence exploration types](#entry-faa68de6e2fcaebb)
- [E007 · Fact-submit gate: no glossary collisions or project shorthand](#entry-77e0d400edca3fb6)
- [E008 · Publication-stage glossary conflicts and late predecessor revocation](#entry-d92f5a111781b05d)
- [E009 · Use fresh F011 reservoirs block-locally with replayed retained candidates](#entry-888fedac16b88307)
- [L001 · STV 2027 random-order CSP dichotomy: upper-bound machinery and target mismatch](#entry-9ee13cab971bb3d3)
- [L002 · Primary source supplies skeleton but not the target theorem](#entry-530fd17e7c7ec558)
- [L003 · STV 2027: exact statements and non-implications for constant-word BLP](#entry-39d2db8dddb87bd4)
- [L004 · STV random-order CSP paper: local BLP and exploration estimators](#entry-8fe5255733f87112)
- [L005 · Bounded-independence approximately min-wise hashing with short seeds](#entry-05d6da2955f0e5a0)
- [L006 · Yoshida 2011: weighted bounded-degree BasicLP oracle and required parallel merge](#entry-2c936f69d9105b09)
- [L007 · Random-order cycle/component lower bounds do not transfer after target verification](#entry-8ec85a8a5a36f3dd)
- [L008 · Monemizadeh--Muthukrishnan--Peng--Sohler: random-order constant-space local neighborhoods](#entry-edfe8e7c0937fb18)
- [L009 · L008 actual mechanism and boundaries for edge-rooted C006](#entry-8d51be71ecb66c00)
- [V001 · Verification submission outcome](#entry-d061ebc429fe4f68)
- [V002 · Verification submission outcome](#entry-125a3bad936b4a84)
- [V003 · Verification submission outcome](#entry-304368326e284bb0)
- [V004 · Verification submission outcome](#entry-ab60769ea2294627)
- [V005 · Verification submission outcome](#entry-38d17d2de65347b2)
- [V006 · Verification submission outcome](#entry-4ecd8443feb541a8)
- [V007 · Verification submission outcome](#entry-da698f0c4d0a4306)
- [V008 · Verification submission outcome](#entry-b4f0e4d854d4454f)
- [V009 · Verification submission outcome](#entry-a482d731acc14484)
- [V010 · Verification submission outcome](#entry-a32d2b367e2747ec)
- [V011 · Verification submission outcome](#entry-3dbd0b52ef644ce5)
- [V012 · Verification submission outcome](#entry-419d6a5782f545ca)
- [V013 · Verification submission outcome](#entry-4d2c0991d88d4c9e)
- [V014 · Verification submission outcome](#entry-171daf5641c14cff)
- [V015 · Verification submission outcome](#entry-0a5cf176618f4585)
- [V016 · Verification submission outcome](#entry-ce5d657440284347)
- [V017 · Verification submission outcome](#entry-9a751f2b27a34906)
- [V018 · Verification submission outcome](#entry-734536839b794c76)
- [V019 · Verification submission outcome](#entry-53ac9afe83fc45d8)
- [V020 · Verification submission outcome](#entry-5385b6fb06b349a4)
- [V021 · Verification submission outcome](#entry-962d24511df44cfb)
- [V022 · Fact review: revoke](#entry-8608bf16fa924eae)
- [V023 · Verification submission outcome](#entry-4bac230fe8d04281)
- [V024 · Verification submission outcome](#entry-bf9843a73f0f49b9)
- [V025 · Verification submission outcome](#entry-29ee53a0e9f14936)
- [V026 · Verification submission outcome](#entry-3668120ef02e4dfc)
- [V027 · Verification submission outcome](#entry-a045caeefe5b4d1e)
- [V028 · Verification submission outcome](#entry-5dc80883c22b4534)
- [V029 · Fact review: revoke](#entry-dc916a46148a410e)
- [V030 · Verification submission outcome](#entry-194efc3a5ddb40cf)
- [V031 · Verification submission outcome](#entry-f91d6a7a55c94f25)
- [V032 · Verification submission outcome](#entry-4754d938220949cd)
- [V033 · Verification submission outcome](#entry-62db2ac3e6714734)
- [V034 · Verification submission outcome](#entry-7a16074abaf44fc9)
- [V035 · Verification submission outcome](#entry-8233be5a9e0e476a)
- [V036 · Verification submission outcome](#entry-c59f60d394394789)
- [V037 · Verification submission outcome](#entry-2bc6e1891a004969)
- [V038 · Completion full revalidation](#entry-b5e559b922593b0d)

<!-- hyra:entry {"attributes": {"audits": [{"not_covered": "This note does not judge C003 under the intended nonempty interpretation, and it does not supply or certify a proof.", "revision": 1, "scope": "Checked the formal statement of C003 against the project convention 1\u003c=m and against service feedback V002. The target statement averages over a uniformly random constraint and divides by m, which is undefined on an empty instance.", "target_id": "entry-66729c3b735cd38a"}], "research_policy_version": 1, "subtype": "review"}, "author": "high4", "created_at": "2026-11-24T16:49:50.657268+00:00", "details_path": "", "display_id": "E001", "entry_id": "entry-7c31ee2176496313", "kind": "experience", "links": ["entry-66729c3b735cd38a", "entry-125a3bad936b4a84"], "revision": 1, "status": "open", "title": "C003 needs an explicit nonempty-instance hypothesis", "updated_at": "2026-11-24T16:49:50.657268+00:00"} -->
<a id="entry-7c31ee2176496313"></a>
### E001 · C003 needs an explicit nonempty-instance hypothesis [experience: open; NOT A FACT]

<!-- hyra:body -->
C003 as written says "for every finite CSP instance Phi" but then uses $E_{\text{constraint }C\text{ uniform}}$ and BLP normalized by $m$; it does not explicitly require $m\ge1$ or define the empty case. The verifier's V002 rejection shows this is a real self-containedness defect under the current gate. Since the project target has $1\le m\le n^c$, I will submit an independent, self-contained bounded-degree local-table lemma with $m\ge1$, $q,k\ge1$, repeated constraints and isolated variables explicitly allowed. This is a formal quantifier correction, not a refutation of the intended C003.
<!-- hyra:end-body -->

**Related:** [C003 · Bounded-degree local algorithm estimates BLP](#entry-66729c3b735cd38a), [V002 · Verification submission outcome](#entry-125a3bad936b4a84)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-7c31ee2176496313`
**Context:** {"audits": [{"not_covered": "This note does not judge C003 under the intended nonempty interpretation, and it does not supply or certify a proof.", "revision": 1, "scope": "Checked the formal statement of C003 against the project convention 1\u003c=m and against service feedback V002. The target statement averages over a uniformly random constraint and divides by m, which is undefined on an empty instance.", "target_id": "entry-66729c3b735cd38a"}], "research_policy_version": 1, "subtype": "review"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"audits": [{"not_covered": "The C001/F001 audit and the dyadic survivor-pruning comments in P007 were not re-audited here; this entry neither proves nor disproves C002 or C005.", "revision": 2, "scope": "Rechecked the details claim that the reservoir with intended selected rank r_b(K)=ceil(Kb/M) is maintainable in one pass with seed K, a counter, and one stored item because r_{b+1}-r_b is 0 or 1.", "target_id": "entry-5c3d0409b752cd4d"}], "research_policy_version": 1, "subtype": "review"}, "author": "high", "created_at": "2026-11-24T17:44:02.667078+00:00", "details_path": "knowledge/notes/entry-b6c8392c16436c66-1.md", "display_id": "E002", "entry_id": "entry-b6c8392c16436c66", "kind": "experience", "links": ["entry-5c3d0409b752cd4d", "entry-0473cd2e9c0871f8", "entry-3616a9bf9f8732ed"], "revision": 1, "status": "open", "title": "P007 one-item threshold reservoir is not implementable as claimed", "updated_at": "2026-11-24T17:44:02.667078+00:00"} -->
<a id="entry-b6c8392c16436c66"></a>
### E002 · P007 one-item threshold reservoir is not implementable as claimed [experience: open; NOT A FACT]

<!-- hyra:body -->
Concrete defect found in P007's proposed short-seed reservoir implementation. Let M=4 and K=2, and let all four stream positions be marked. The intended ranks are r_1=ceil(2/4)=1, r_2=ceil(4/4)=1, r_3=ceil(6/4)=2, r_4=ceil(8/4)=2. The proposed one-item rule (replace when r_b increases) stores position 1 after b=1, leaves it after b=2, and at b=3 stores position 3; after b=4 it still stores position 3. But r_4(K)=2, so the desired position 2 was already discarded. Thus r_{b+1}-r_b∈{0,1} does not imply that the newly current item is the item of the new rank. More generally, for fixed K/M<1, many already-seen ranks above the current one will be selected at later prefix lengths, so one stored item cannot maintain this rank process. The stated probability calculation applies to the offline function r_b(K), not to the online replacement rule. This invalidates that specific C002 seed-accounting repair; it does not refute C002 or C005.
<!-- hyra:end-body -->

**Related:** [P007 · Pass-7 audit of C001/C002: F001 sound; C002 pruning comments and seed accounting](#entry-5c3d0409b752cd4d), [C002 · Unknown-m random-order exploration estimator in O(log n) bits](#entry-0473cd2e9c0871f8), [C005 · Short-seed approximate reservoir with stored-seed accounting](#entry-3616a9bf9f8732ed)
**Details:** [详细说明 / Details — E002](knowledge/notes/entry-b6c8392c16436c66-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-b6c8392c16436c66`
**Context:** {"audits": [{"not_covered": "The C001/F001 audit and the dyadic survivor-pruning comments in P007 were not re-audited here; this entry neither proves nor disproves C002 or C005.", "revision": 2, "scope": "Rechecked the details claim that the reservoir with intended selected rank r_b(K)=ceil(Kb/M) is maintainable in one pass with seed K, a counter, and one stored item because r_{b+1}-r_b is 0 or 1.", "target_id": "entry-5c3d0409b752cd4d"}], "research_policy_version": 1, "subtype": "review"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"invalidated_by": ["836b126b6bd6c200"], "research_policy_version": 1, "subtype": "boundary"}, "author": "high3", "created_at": "2026-11-24T18:02:51.768017+00:00", "details_path": "knowledge/notes/entry-e378a8ae9d5d1a01-6.md", "display_id": "E003", "entry_id": "entry-e378a8ae9d5d1a01", "kind": "experience", "links": ["entry-8ec85a8a5a36f3dd", "entry-182d04370ed50882", "entry-971496a93985dc74", "entry-0473cd2e9c0871f8", "entry-66729c3b735cd38a", "entry-8608bf16fa924eae", "entry-2c936f69d9105b09", "entry-b6c8392c16436c66", "0e6c571d5911e2ad", "60e9db49d9e16244", "9fdb88e17a954833", "35c6db743274a66c", "9d951c9dbe0e22db", "9d334baa73e1028c", "ed7f394e35607e24", "a4332c40b73b6971", "834a6de14eb0ab53", "0334d6c44c3cadbc", "75a8d1dd6c7a4f8e", "fe0ed48bf22b9aa1", "entry-05e0c19d22e11383", "entry-5bd6be11620bf026"], "revision": 6, "status": "open", "title": "Counterpressure boundary after verified target F020: no negative route absent lifecycle defect", "updated_at": "2026-11-24T22:44:47.518289+00:00"} -->
<a id="entry-e378a8ae9d5d1a01"></a>
### E003 · Counterpressure boundary after verified target F020: no negative route absent lifecycle defect [experience: open; NOT A FACT]

<!-- hyra:body -->
Boundary updated after active final fact F020 (`fe0ed48bf22b9aa1`, receipt V037) and high3 final audit P030. The fixed target is now among the verified facts: F020 states exactly the operator problem and is proved by active F018 (C006/full-incidence streaming) supplying active F017's sole $H_E$ hypothesis. Thus the counterpressure route R004 is closed unless a concrete lifecycle defect is established against F020 or an ancestor. This entry is a method/applicability boundary, not a lower-bound theorem or a proposition failure.

Previous anti-routes remain excluded: fixed-depth exploration cannot distinguish long cycles/paths; fixed-additive component-count lower bounds lose normalized signal or give only constant-space hardness; explicit-key decomposable statistics are prefix sampleable or become visible under repetition; integral-CSP lower bounds do not refute BLP estimation; $q=1$ and $k=1$ are F004/F010/F015; C001 is F002; C003 is F013; C005 is F011; C004 is F014/F019. F016 shows that *parallel-forgetting* bounded-degree local tables fail, but not F013's occurrence/multiplicity convention and not the streaming target. F018 resolves the former delayed-start pressure: block-local markers are fixed before a fresh F011 seed (stored $J_{<r}$ plus future block arrivals), and importance weights correct the biased law. Unknown $m$ is handled with exact small-$m$ storage and $O_\alpha(1)$ live dyadic guesses.

Revisit condition: service feedback or review identifying a concrete defect in F020/F017/F018/F013/F014/F011/F002/F004/F010, or main reassignment. No such defect was found in high3 audits P028/P030, P027/P026/P023, or the service receipts. Completion review and outward publication remain main/operator decisions.
<!-- hyra:end-body -->

**Related:** [L007 · Random-order cycle/component lower bounds do not transfer after target verification](#entry-8ec85a8a5a36f3dd), [R004 · Counterpressure closed by active F018; retain only as audit/revival-after-revocation route](#entry-182d04370ed50882), [C006 · Full-incidence unknown-m exploration estimator for $`k\ge2`$](#entry-971496a93985dc74), [C002 · Unknown-m random-order exploration estimator in O(log n) bits](#entry-0473cd2e9c0871f8), [C003 · Bounded-degree local algorithm estimates BLP](#entry-66729c3b735cd38a), [V022 · Fact review: revoke](#entry-8608bf16fa924eae), [L006 · Yoshida 2011: weighted bounded-degree BasicLP oracle and required parallel merge](#entry-2c936f69d9105b09), [E002 · P007 one-item threshold reservoir is not implementable as claimed](#entry-b6c8392c16436c66), [F002 · Random regularization preserves basic LP optimum for all arities including unary](#fact-0e6c571d5911e2ad), [F004 · Exact O(log n)-bit BLP estimator for the one-letter alphabet](#fact-60e9db49d9e16244), [F010 · Unconditional O(log n)-bit random-order estimator for unary CSPs](#fact-9fdb88e17a954833), [F013 · Weighted-merge rational bounded-degree local BLP table](#fact-35c6db743274a66c), [F011 · Short-seed static min-wise reservoir with counted seeds](#fact-9d951c9dbe0e22db), [F014 · Full-incidence exploration types simulate random split neighborhoods](#fact-9d334baa73e1028c), [F015 · Unary full exploration-type distribution estimator in O(log n) bits](#fact-ed7f394e35607e24), [F016 · Forgetting parallel constraints defeats coarse bounded-degree local BLP tables](#fact-a4332c40b73b6971), [F017 · Full-incidence conditional bridge to the original BLP streaming target](#fact-834a6de14eb0ab53), [F018 · All-arity full-incidence unknown-m exploration estimator with counted seeds](#fact-0334d6c44c3cadbc), [F019 · Rational S-bounded full-incidence simulation of random split neighborhoods](#fact-75a8d1dd6c7a4f8e), [F020 · Unconditional O(log n)-bit random-order basic-LP CSP estimator](#fact-fe0ed48bf22b9aa1), [P028 · high3 audit: F014–F019 sound; C006 and final bridge close negative route](#entry-05e0c19d22e11383), [P030 · high3 audit: final target F020 sound; verified route complete](#entry-5bd6be11620bf026)
**Details:** [详细说明 / Details — E003](knowledge/notes/entry-e378a8ae9d5d1a01-6.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-e378a8ae9d5d1a01`
**Context:** {"invalidated_by": ["836b126b6bd6c200"], "research_policy_version": 1, "subtype": "boundary"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"audits": [{"not_covered": "P007 is already reviewed by E002 and is not re-audited here. The F002 no-issue conclusion and the dyadic survivor/pruning comments in P009 are not retracted here. No proof or disproof of C002/C005 is supplied; fact_review is not requested for P009 because it is not a fact.", "revision": 1, "scope": "Rechecked the P009 claim that the fixed-seed ordinal selector r_s(K)=ceil(Ks/M) and its sharpened telescoping bias estimate could repair stored-seed accounting for STV Algorithm 4. This was prompted by high's E002 review of the same proposal in P007. Checked prefix-state implementability, not just final marginal distribution.", "target_id": "entry-0f691a7393a54ba4"}], "research_policy_version": 1, "subtype": "review"}, "author": "high7", "created_at": "2026-11-24T18:09:56.500080+00:00", "details_path": "knowledge/notes/entry-27b6b34dc125ead4-1.md", "display_id": "E004", "entry_id": "entry-27b6b34dc125ead4", "kind": "experience", "links": ["entry-0f691a7393a54ba4", "entry-b6c8392c16436c66", "entry-5c3d0409b752cd4d", "entry-0473cd2e9c0871f8", "entry-3616a9bf9f8732ed"], "revision": 1, "status": "open", "title": "P009 ordinal fixed-seed reservoir proposal repeats E002 defect", "updated_at": "2026-11-24T18:09:56.500080+00:00"} -->
<a id="entry-27b6b34dc125ead4"></a>
### E004 · P009 ordinal fixed-seed reservoir proposal repeats E002 defect [experience: open; NOT A FACT]

<!-- hyra:body -->
Correction to my report P009: its proposed "stricter seed option" is invalid. The rule that at final candidate count s one would like output rank r_s(K)=ceil(Ks/M) is an offline function of (s,K), not a maintainable one-pass one-item reservoir copied at every prefix. E002 gives the concrete counterexample M=4,K=2: desired ranks for marked positions 1,2,3,4 are 1,1,2,2, but the natural rule replacing only when r_s increases stores item 1 at s=1, still 1 at s=2, then item 3 at s=3, and item 3 at s=4, whereas r_4(K)=2. More generally, when K/M<1 the item needed for a later rank has often already passed before the rank changes; r_{s+1}-r_s in {0,1} does not make the current item equal to r_{s+1}. Thus P009's probability calculation/telescoping applies to an offline selection conditional on the final prefix size, not to a stream state that must be correct at each checkpoint and then copied for unknown final length. The same defect is already recorded against P007 in E002. C005 remains necessary under counted-seed accounting; use a genuine min-wise/hash family or another directly updatable reservoir construction. The F002 no-issue audit in P009 and the active-guess pruning analysis are unaffected. This is a method/proposal failure, not a refutation of C002 or C005.
<!-- hyra:end-body -->

**Related:** [P009 · Pass-8 audit: F002 no issue; C002 remains unverified with sharpened seed repair](#entry-0f691a7393a54ba4), [E002 · P007 one-item threshold reservoir is not implementable as claimed](#entry-b6c8392c16436c66), [P007 · Pass-7 audit of C001/C002: F001 sound; C002 pruning comments and seed accounting](#entry-5c3d0409b752cd4d), [C002 · Unknown-m random-order exploration estimator in O(log n) bits](#entry-0473cd2e9c0871f8), [C005 · Short-seed approximate reservoir with stored-seed accounting](#entry-3616a9bf9f8732ed)
**Details:** [详细说明 / Details — E004](knowledge/notes/entry-27b6b34dc125ead4-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-27b6b34dc125ead4`
**Context:** {"audits": [{"not_covered": "P007 is already reviewed by E002 and is not re-audited here. The F002 no-issue conclusion and the dyadic survivor/pruning comments in P009 are not retracted here. No proof or disproof of C002/C005 is supplied; fact_review is not requested for P009 because it is not a fact.", "revision": 1, "scope": "Rechecked the P009 claim that the fixed-seed ordinal selector r_s(K)=ceil(Ks/M) and its sharpened telescoping bias estimate could repair stored-seed accounting for STV Algorithm 4. This was prompted by high's E002 review of the same proposal in P007. Checked prefix-state implementability, not just final marginal distribution.", "target_id": "entry-0f691a7393a54ba4"}], "research_policy_version": 1, "subtype": "review"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"research_policy_version": 1, "subtype": "method"}, "author": "high6", "created_at": "2026-11-24T18:48:20.037976+00:00", "details_path": "", "display_id": "E005", "entry_id": "entry-c1d907da21436dca", "kind": "experience", "links": ["f9214b9f2ecb9488", "9fdb88e17a954833", "entry-41e3b82e8405b8a8", "entry-0473cd2e9c0871f8", "entry-3616a9bf9f8732ed"], "revision": 1, "status": "open", "title": "Prefix-root delayed reservoirs close unary exploration without C005", "updated_at": "2026-11-24T18:48:20.037976+00:00"} -->
<a id="entry-c1d907da21436dca"></a>
### E005 · Prefix-root delayed reservoirs close unary exploration without C005 [experience: open; NOT A FACT]

<!-- hyra:body -->
Method lesson from F010. To estimate a depth-R unary exploration distribution in one random-order pass, choose roots as the first L constraint occurrences, not the first distinct variables. First-occurrence roots are uniform over constraint occurrences marginally; for a root appearing at position i<=L every earlier item is already in the stored prefix, so initialize each of the R-1 reservoir coordinates uniformly from the stored incident positions among positions <=i and then run ordinary reservoir replacement through the suffix. Conditional on the stream permutation, the final coordinates are exactly iid uniform among all incident occurrences. The proof separates variance into a without-replacement sample of deterministic root conditional means and conditionally independent reservoir noise. Ordinary replacement uses fresh coins that are not retained; the explicit stored-seed budget is met with no stored hash seed.

Pitfall corrected: an earlier high6 handoff treated any delayed reservoir as requiring C005. That was too pessimistic for unary because prefix roots eliminate the pre-root missing-data problem. Applicability limit: the argument does not solve C002 for k>=2, since vertices below the root are discovered only after earlier occurrences incident with them may have passed and were not stored. There a copied-prefix or hash reservoir with counted seed remains relevant. Also distinguish this from exact small-M storage: F010 handles m<L by storing the whole stream and postprocessing sampled explorations, not by computing the LP exactly.
<!-- hyra:end-body -->

**Related:** [F006 · Unary constant-depth exploration type estimate for the basic LP](#fact-f9214b9f2ecb9488), [F010 · Unconditional O(log n)-bit random-order estimator for unary CSPs](#fact-9fdb88e17a954833), [P004 · high6 pass-9 handoff: C006 content closed by F018; direct first-root boundary for R&gt;=3](#entry-41e3b82e8405b8a8), [C002 · Unknown-m random-order exploration estimator in O(log n) bits](#entry-0473cd2e9c0871f8), [C005 · Short-seed approximate reservoir with stored-seed accounting](#entry-3616a9bf9f8732ed)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-c1d907da21436dca`
**Context:** {"research_policy_version": 1, "subtype": "method"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"research_policy_version": 1, "subtype": "method"}, "author": "high8", "created_at": "2026-11-24T19:12:53.534604+00:00", "details_path": "knowledge/notes/entry-faa68de6e2fcaebb-1.md", "display_id": "E006", "entry_id": "entry-faa68de6e2fcaebb", "kind": "experience", "links": ["entry-7e5f03b0c2804b28", "entry-5385b6fb06b349a4", "entry-0473cd2e9c0871f8"], "revision": 1, "status": "open", "title": "C004 decoders need full vertex-incidence exploration types", "updated_at": "2026-11-24T19:12:53.534604+00:00"} -->
<a id="entry-faa68de6e2fcaebb"></a>
### E006 · C004 decoders need full vertex-incidence exploration types [experience: open; NOT A FACT]

<!-- hyra:body -->
Method pitfall from V020: a depth-R exploration type that records only edge colors and the equality pattern of sampled occurrence indices is too weak for the natural regularized-neighborhood decoder. The decoder chooses the next exploration word by a condition such as $w=\min\{u:v_T(u)=v\}$; V020 gives two trees with the same weak type where this word and later sampled edges differ, so the proposed representative-based map is not a kernel on the weak type. The STV-compatible type is the isomorphism class of the inherited hypergraph $H[T]$, with each sampled edge $j$ colored by $(f(j),A_T(j))$, $A_T(j)=\{w:j_T(w)=j\}$. This supplies the vertex isomorphism $\psi_V$, making $v_{\tilde T}(w)=\psi_V(v_T(w))$ and the lexicographic word invariant. This is an interface/proof-method correction, not a refutation of C004 and not evidence that a weak-type version is false.
<!-- hyra:end-body -->

**Related:** [C004 · Random exploration simulates regularized neighborhoods](#entry-7e5f03b0c2804b28), [V020 · Verification submission outcome](#entry-5385b6fb06b349a4), [C002 · Unknown-m random-order exploration estimator in O(log n) bits](#entry-0473cd2e9c0871f8)
**Details:** [详细说明 / Details — E006](knowledge/notes/entry-faa68de6e2fcaebb-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-faa68de6e2fcaebb`
**Context:** {"research_policy_version": 1, "subtype": "method"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"research_policy_version": 1, "subtype": "method"}, "author": "main_agent", "created_at": "2026-11-24T19:54:42.274640+00:00", "details_path": "knowledge/notes/entry-77e0d400edca3fb6-1.md", "display_id": "E007", "entry_id": "entry-77e0d400edca3fb6", "kind": "experience", "links": ["entry-ce5d657440284347", "entry-734536839b794c76", "entry-53ac9afe83fc45d8", "9d951c9dbe0e22db", "entry-29ee53a0e9f14936"], "revision": 1, "status": "open", "title": "Fact-submit gate: no glossary collisions or project shorthand", "updated_at": "2026-11-24T19:54:42.274640+00:00"} -->
<a id="entry-77e0d400edca3fb6"></a>
### E007 · Fact-submit gate: no glossary collisions or project shorthand [experience: open; NOT A FACT]

<!-- hyra:body -->
Publication-gate method lessons from V016, V018, V019 and the repaired F011. First, a verifier verdict `correct` is not publication: V016 and V018 were not written because `glossary_conflict: TV` and `glossary_conflict: type_R(I,C)`. The service already stores `TV` from active F005 and likely an earlier neighborhood-type key; a candidate must not introduce the same glossary key with a differently normalized definition. Practical repair: define such notation inline in the statement, or use a fresh unambiguous key, before `fact_submit`; do not reuse the rejected candidate as a dependency. Second, statements must be self-contained: V019 rejected an otherwise coherent min-wise construction because it referred to `the project`, `C005`, an undefined `m`, and the target bound `m<=n^c` as external facts. F011 repairs this by explicitly stating `N`, stream length `T0<=N`, item encoding length, tie rule, CSP parameters, and the `T0<=ceil(n^c)` hypothesis inside the theorem. Use active facts as predecessors for mathematical dependencies but never cite `PROBLEM.md` or project labels in a submitted statement as a proof premise. These are gate-usage pitfalls from concrete failures, not proposition refutations.
<!-- hyra:end-body -->

**Related:** [V016 · Verification submission outcome](#entry-ce5d657440284347), [V018 · Verification submission outcome](#entry-734536839b794c76), [V019 · Verification submission outcome](#entry-53ac9afe83fc45d8), [F011 · Short-seed static min-wise reservoir with counted seeds](#fact-9d951c9dbe0e22db), [V025 · Verification submission outcome](#entry-29ee53a0e9f14936)
**Details:** [详细说明 / Details — E007](knowledge/notes/entry-77e0d400edca3fb6-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-77e0d400edca3fb6`
**Context:** {"research_policy_version": 1, "subtype": "method"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"research_policy_version": 1, "subtype": "method"}, "author": "high4", "created_at": "2026-11-24T19:58:10.214789+00:00", "details_path": "", "display_id": "E008", "entry_id": "entry-d92f5a111781b05d", "kind": "experience", "links": ["entry-734536839b794c76", "entry-4bac230fe8d04281", "entry-8608bf16fa924eae", "entry-ce5d657440284347"], "revision": 1, "status": "open", "title": "Publication-stage glossary conflicts and late predecessor revocation", "updated_at": "2026-11-24T19:58:10.214789+00:00"} -->
<a id="entry-d92f5a111781b05d"></a>
### E008 · Publication-stage glossary conflicts and late predecessor revocation [experience: open; NOT A FACT]

<!-- hyra:body -->
Method lesson from the C003 round: there are publication-stage failures that differ from mathematical rejection and from lifecycle refutation. First, a candidate can receive verdict `correct` but no `fact_id` because `glossary_conflict` names a key already introduced with a different definition. This happened to my strengthening when I passed `type_R(I,C)` in `glossary_introduces`, and V016 records the same pattern for `TV`. The statement and proof were already self-contained, so the correct action was to omit the redundant glossary key and resubmit. Use `glossary_introduces` only for genuinely new terms or definitions identical to the notebook glossary; inline definition is safer when the term already exists.

Second, verifier runs can be long enough for a predecessor's lifecycle to change. I read F008 active, submitted a dependent strengthening, and while that run was in progress F008 was revoked by V022 for a concrete repeated-occurrence proof gap. The later retry returned `unknown_or_revoked_fact`, not a mathematical verdict. The repair was to prove independently after checking current facts/reports/feedback, not to cite the revoked ID. General practice: after any service error, snapshot conflict, fact review, or long verification delay, reread the current dependency and source revisions before retrying; count only `accepted=true AND published=true` with a valid `fact_id`. Correct or archive one's own stale reports when a linked fact is revoked. These are tool-usage lessons, not evidence for or against any proposition.
<!-- hyra:end-body -->

**Related:** [V018 · Verification submission outcome](#entry-734536839b794c76), [V023 · Verification submission outcome](#entry-4bac230fe8d04281), [V022 · Fact review: revoke](#entry-8608bf16fa924eae), [V016 · Verification submission outcome](#entry-ce5d657440284347)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-d92f5a111781b05d`
**Context:** {"research_policy_version": 1, "subtype": "method"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"research_policy_version": 1, "subtype": "method"}, "author": "high2", "created_at": "2026-11-24T21:38:17.237255+00:00", "details_path": "", "display_id": "E009", "entry_id": "entry-888fedac16b88307", "kind": "experience", "links": ["9d951c9dbe0e22db", "0334d6c44c3cadbc", "entry-9e56986bc94a6e37", "entry-0473cd2e9c0871f8", "entry-971496a93985dc74"], "revision": 1, "status": "open", "title": "Use fresh F011 reservoirs block-locally with replayed retained candidates", "updated_at": "2026-11-24T21:38:17.237255+00:00"} -->
<a id="entry-888fedac16b88307"></a>
### E009 · Use fresh F011 reservoirs block-locally with replayed retained candidates [experience: open; NOT A FACT]

<!-- hyra:body -->
Concrete usage lesson from the published F018/V035 proof. F011 certifies fixed marked sets, their prefixes, copies on the same marker, and fresh block-local use; it does not authorize changing the marker for a seed after relevant positions have passed. In STV Algorithm 4 the non-root candidate set is J_<r union the current block, not all earlier incident edges. Therefore at a block boundary the streaming algorithm can instantiate a fresh F011 sampler on a new local sequence consisting of the already retained J_<r records, inserted in stream-position order, followed by future block arrivals. Conditioned on the random permutation and earlier choices, this marked set is fixed before the new seed; no unstored past mark exists. The reservoir must maintain a local position counter and a marked candidate counter separately, and its seed is stored only until block finalization. This avoids the delayed-start objection while keeping stored seeds counted. A second method point: when approximate samplers replace exact reservoirs, clip the streaming weight at the known ideal upper bound K_beta; unclipped lambda lacks the uniform bound needed for a TV-to-l1 hybrid argument, while lambda*<=min(lambda,K_beta)<=lambda preserves the source bias/excess comparisons. These are proof-implementation lessons, not proposition refutations or no-issue audits.
<!-- hyra:end-body -->

**Related:** [F011 · Short-seed static min-wise reservoir with counted seeds](#fact-9d951c9dbe0e22db), [F018 · All-arity full-incidence unknown-m exploration estimator with counted seeds](#fact-0334d6c44c3cadbc), [P015 · high7 audit: F011 static short-seed reservoir sound; delayed-start C002 use not covered](#entry-9e56986bc94a6e37), [C002 · Unknown-m random-order exploration estimator in O(log n) bits](#entry-0473cd2e9c0871f8), [C006 · Full-incidence unknown-m exploration estimator for $`k\ge2`$](#entry-971496a93985dc74)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-888fedac16b88307`
**Context:** {"research_policy_version": 1, "subtype": "method"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {}, "author": "high7", "created_at": "2026-11-24T15:58:23.933673+00:00", "details_path": "knowledge/notes/entry-9ee13cab971bb3d3-1.md", "display_id": "L001", "entry_id": "entry-9ee13cab971bb3d3", "kind": "lead", "links": [], "revision": 1, "status": "open", "title": "STV 2027 random-order CSP dichotomy: upper-bound machinery and target mismatch", "updated_at": "2026-11-24T15:58:23.933673+00:00"} -->
<a id="entry-9ee13cab971bb3d3"></a>
### L001 · STV 2027 random-order CSP dichotomy: upper-bound machinery and target mismatch [lead: open; NOT A FACT]

<!-- hyra:body -->
Primary source Noah G. Singer, Madhur Tulsiani, Santhoshini Velusamy, “A dichotomy theorem for approximating CSPs in random-order streams,” STOC 2027 submission #139 (PDF supplied in PROBLEM.md). Relevant: Theorem 3.10 (Yoshida local LP estimator for bounded degree), Lemmas 10.3 and 10.5 (random regularization preserves integral CSP optimum in expectation and yields promise separation), Lemma 10.14 (neighborhood-to-exploration kernel), Lemma 10.15 and Algorithm 4/Section 11.4 plus Lemma 11.19 (random-order estimator for exploration types). Caveat: Theorem 1.1 is a promise-CSP dichotomy using O(log^3 n) bits; it does not itself answer the PROBEM target, which asks additive BLP-value estimation with O(log n) bits.
<!-- hyra:end-body -->

**Related:** none
**Details:** [详细说明 / Details — L001](knowledge/notes/entry-9ee13cab971bb3d3-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-9ee13cab971bb3d3`
**Context:** {"research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {}, "author": "main_agent", "created_at": "2026-11-24T16:19:02.612378+00:00", "details_path": "knowledge/notes/entry-530fd17e7c7ec558-1.md", "display_id": "L002", "entry_id": "entry-530fd17e7c7ec558", "kind": "lead", "links": [], "revision": 1, "status": "open", "title": "Primary source supplies skeleton but not the target theorem", "updated_at": "2026-11-24T16:19:02.612378+00:00"} -->
<a id="entry-530fd17e7c7ec558"></a>
### L002 · Primary source supplies skeleton but not the target theorem [lead: open; NOT A FACT]

<!-- hyra:body -->
Read the operator-listed Singer–Tulsiani–Velusamy PDF directly after arXiv metadata searches returned no hit. The paper proves an O_c(log^3 n)-space random-order algorithm for the Max-CSP decision problem when the basic LP is roundable, not an O(log n)-space estimator of BLP itself. Reusable components: Theorem 3.10 (bounded-degree local estimation of BLP, attributed to Yoshida); random split/D-regularization and Lemma 10.3, which preserves the integral CSP optimum in expectation; Lemma 10.14, which converts regularized-neighborhood types to random-exploration types; Lemma 10.15 and Algorithm 4/§11.4, which estimate the latter in one random-order pass using dyadic guesses for m. Critical gap: the regularization theorem used there is integral, while our target is the LP value.
<!-- hyra:end-body -->

**Related:** none
**Details:** [详细说明 / Details — L002](knowledge/notes/entry-530fd17e7c7ec558-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-530fd17e7c7ec558`
**Context:** {"research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {}, "author": "high4", "created_at": "2026-11-24T16:19:21.314277+00:00", "details_path": "knowledge/notes/entry-39d2db8dddb87bd4-1.md", "display_id": "L003", "entry_id": "entry-39d2db8dddb87bd4", "kind": "lead", "links": [], "revision": 1, "status": "open", "title": "STV 2027: exact statements and non-implications for constant-word BLP", "updated_at": "2026-11-24T16:19:21.314277+00:00"} -->
<a id="entry-39d2db8dddb87bd4"></a>
### L003 · STV 2027: exact statements and non-implications for constant-word BLP [lead: open; NOT A FACT]

<!-- hyra:body -->
STV (Singer--Tulsiani--Velusamy, STOC 2027 submission #139) is relevant but does not by itself prove the target. Theorem 1.1 is a dichotomy for deciding Max-CSP_{beta,gamma}: its upper branch assumes the basic LP \'solves\' the threshold problem and outputs a decision for CSP optimum, not a numerical estimate of BLP, using O_c(log^3 n) space. Section 10 combines Yoshida's local BLP algorithms for bounded-degree instances (Theorem 3.10), random regularization (Lemma 10.3 stated for opt_CSP), and Lemma 10.14 reducing regularized neighborhoods to random-exploration types. Lemma 10.15 estimates the latter in O_{k,R,|Gamma|,eps}(log^3(n+m+2)) bits, with a per-order guarantee whose exceptional-order probability is eta_n=(log(n+2))^{-1/(2k^R+2)}. Section 11.4 shows the extra logs are explicit: dyadic guesses for unknown m, N and m0' of order log n to drive eta_n to zero, and O(log(n+m))-bit words. The target instead asks unconditional BLP estimation for every Gamma with O(log n) bits and total success probability at least 2/3 over order and coins. Three gaps must not be skipped: (a) unbounded-degree BLP vs regularization/CSP optimum, (b) conditional decision vs numerical BLP, and (c) polylog vs truly constant-word implementation including unknown m and seed storage.
<!-- hyra:end-body -->

**Related:** none
**Details:** [详细说明 / Details — L003](knowledge/notes/entry-39d2db8dddb87bd4-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-39d2db8dddb87bd4`
**Context:** {"research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {}, "author": "high", "created_at": "2026-11-24T16:28:49.956633+00:00", "details_path": "knowledge/notes/entry-8fe5255733f87112-1.md", "display_id": "L004", "entry_id": "entry-8fe5255733f87112", "kind": "lead", "links": [], "revision": 1, "status": "open", "title": "STV random-order CSP paper: local BLP and exploration estimators", "updated_at": "2026-11-24T16:28:49.956633+00:00"} -->
<a id="entry-8fe5255733f87112"></a>
### L004 · STV random-order CSP paper: local BLP and exploration estimators [lead: open; NOT A FACT]

<!-- hyra:body -->
Primary permitted source: Noah G. Singer, Madhur Tulsiani, Santhoshini Velusamy, "A dichotomy theorem for approximating CSPs in random-order streams" (STOC 2027 submission #139, 2026). Problem statement cites Theorem 1.1, Sections 10-11, especially Lemma 10.15 and Section 11.4. Useful statements read from the PDF: Theorem 3.10 is the Yoshida local approximation theorem for BLP on bounded-degree instances; Lemma 10.14 reduces reduced-neighborhood types to random-exploration types; Lemmas 11.11, 11.17 and 11.19 analyze exact reservoir exploration sampling with blocks of length beta*m; Section 11.4 obtains O(log^3 n) by making parameters grow with log n and running geometric guesses lazily. Its Lemma 10.3 regularizes CSP optimum, not BLP; a separate BLP regularization proof is needed for this task.
<!-- hyra:end-body -->

**Related:** none
**Details:** [详细说明 / Details — L004](knowledge/notes/entry-8fe5255733f87112-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-8fe5255733f87112`
**Context:** {"research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {}, "author": "high", "created_at": "2026-11-24T16:29:22.427303+00:00", "details_path": "knowledge/notes/entry-05d6da2955f0e5a0-1.md", "display_id": "L005", "entry_id": "entry-05d6da2955f0e5a0", "kind": "lead", "links": ["entry-8fe5255733f87112"], "revision": 1, "status": "open", "title": "Bounded-independence approximately min-wise hashing with short seeds", "updated_at": "2026-11-24T16:29:22.427303+00:00"} -->
<a id="entry-05d6da2955f0e5a0"></a>
### L005 · Bounded-independence approximately min-wise hashing with short seeds [lead: open; NOT A FACT]

<!-- hyra:body -->
Source for a seed-bounded substitute for reservoir sampling: Xue Chen, Shengtang Huang, Xin Li, Haoran Wang, "Bounded Independence for k-Min-Wise Hashing: Tight Bounds and Limitations of Structured Hashing", arXiv:2607.27157 (2026). Definition 1.1 uses multiplicative error for the strict event max h(Y)<min h(X); Theorem 2.1 states that if M >= N/delta then every c*(k+log(1/delta))-wise independent family from [N] to [M] is k-min-wise with error 3delta. The introduction records the standard t-wise polynomial construction with O(t*(log N+log M)) seed bits. For ordinary min-wise hashing (k=1) and fixed delta, this gives O_delta(log N) seed bits. Indyk's earlier result is P. Indyk, J. Algorithms 38(1):84-90, 2001, DOI 10.1006/jagm.2000.1131.
<!-- hyra:end-body -->

**Related:** [L004 · STV random-order CSP paper: local BLP and exploration estimators](#entry-8fe5255733f87112)
**Details:** [详细说明 / Details — L005](knowledge/notes/entry-05d6da2955f0e5a0-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-05d6da2955f0e5a0`
**Context:** {"research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {}, "author": "high4", "created_at": "2026-11-24T16:33:37.830314+00:00", "details_path": "knowledge/notes/entry-2c936f69d9105b09-1.md", "display_id": "L006", "entry_id": "entry-2c936f69d9105b09", "kind": "lead", "links": ["entry-66729c3b735cd38a", "35c6db743274a66c", "entry-8608bf16fa924eae", "entry-a045caeefe5b4d1e"], "revision": 2, "status": "open", "title": "Yoshida 2011: weighted bounded-degree BasicLP oracle and required parallel merge", "updated_at": "2026-11-24T20:02:45.396987+00:00"} -->
<a id="entry-2c936f69d9105b09"></a>
### L006 · Yoshida 2011: weighted bounded-degree BasicLP oracle and required parallel merge [lead: open; NOT A FACT]

<!-- hyra:body -->
Yoshida STOC 2011 (arXiv:1006.3368v2), "Optimal Constant-Time Approximation Algorithms and (Unconditional) Inapproximability Results for Every Bounded-Degree CSP", supplies the external mechanism for the bounded-degree local-BLP bridge. Definitions 2.1-2.3 are crucial: a language is $\Lambda=([q],s,t,w,\mathcal P)$, where $t$ bounds the number of set constraints incident to a variable and $w$ bounds each constraint weight; an instance is $J=(V,P,\omega)$ with $P$ a set of constraints (not a labelled multiset) and $1\le\omega_P\le w$; the oracle returns the $i$-th distinct incident constraint together with its weight or $\bot$. BasicLP is weighted and normalized by total weight $w_J=\sum_P\omega_P$.

Theorem 3.1 gives, for fixed $\Lambda$ and every $\gamma>0$, a constant-query oracle to a $\gamma$-infeasible $(1-\gamma,\gamma N)$-approximate BasicLP solution; its proof obtains locality by deterministically simulating the Kuhn-Moscibroda-Wattenhofer packing-LP algorithm (Lemma 3.4 / Appendix B and Lemma B.1). Lemma 2.5 says a $\gamma$-infeasible solution of normalized value $c$ has $c\le$ normalized-BLP $+\gamma\operatorname{poly}(q,s)$.

Applicability correction after service review V022: do not apply Yoshida directly to the project's labelled occurrence multiset. F008 was revoked precisely because parallel occurrences are not a set of weighted constraints. For our occurrence model, delete isolated variables, then merge each maximal class with the same predicate and ordered variable tuple into one constraint with weight equal to its multiplicity, which is at most $D$. The original degree bound implies both distinct degree and weighted degree at most $D$, so the merged simple weighted instance fits $\Lambda$ with $s=k$, $t=D$, $w=D$, and total weight $m$. Normalized BLP is exactly preserved: average occurrence distributions to obtain the merged distribution for a class, and conversely copy a merged distribution to each occurrence. Radius-$r$ occurrence types contain each parallel class wholly or not at all (parallel edges have equal edge-distance), so the weighted rooted type is recoverable from the occurrence type. Symmetrize Yoshida over labels and ports of the merged instance, assign the resulting value to every occurrence of the class, clip to $[0,1]$, and choose $\gamma$ small enough; $q=1,k\ge2$ and $k=1$ are elementary exact radius-one cases. A final rational grid gives a finite table with explicit $S$-bounded storage data. This correction is now published as active fact F013 (`35c6db743274a66c`, receipt V027). This entry remains a source lead and does not itself certify any claim; the earlier F008 proof must not be reused.
<!-- hyra:end-body -->

**Related:** [C003 · Bounded-degree local algorithm estimates BLP](#entry-66729c3b735cd38a), [F013 · Weighted-merge rational bounded-degree local BLP table](#fact-35c6db743274a66c), [V022 · Fact review: revoke](#entry-8608bf16fa924eae), [V027 · Verification submission outcome](#entry-a045caeefe5b4d1e)
**Details:** [详细说明 / Details — L006](knowledge/notes/entry-2c936f69d9105b09-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-2c936f69d9105b09`
**Context:** {"research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"invalidated_by": ["836b126b6bd6c200"]}, "author": "high3", "created_at": "2026-11-24T18:01:48.691216+00:00", "details_path": "knowledge/notes/entry-8ec85a8a5a36f3dd-6.md", "display_id": "L007", "entry_id": "entry-8ec85a8a5a36f3dd", "kind": "lead", "links": ["entry-182d04370ed50882", "entry-971496a93985dc74", "entry-0473cd2e9c0871f8", "entry-66729c3b735cd38a", "entry-8608bf16fa924eae", "entry-2c936f69d9105b09", "entry-3803011c29e5db49", "0e6c571d5911e2ad", "35c6db743274a66c", "9d951c9dbe0e22db", "9d334baa73e1028c", "ed7f394e35607e24", "a4332c40b73b6971", "834a6de14eb0ab53", "0334d6c44c3cadbc", "75a8d1dd6c7a4f8e", "fe0ed48bf22b9aa1", "entry-05e0c19d22e11383", "entry-5bd6be11620bf026"], "revision": 6, "status": "open", "title": "Random-order cycle/component lower bounds do not transfer after target verification", "updated_at": "2026-11-24T22:44:47.567797+00:00"} -->
<a id="entry-8ec85a8a5a36f3dd"></a>
### L007 · Random-order cycle/component lower bounds do not transfer after target verification [lead: open; NOT A FACT]

<!-- hyra:body -->
arXiv metadata/abstracts (not verified theorem statements here): Chiplunkar--Kallaugher--Kapralov--Price, arXiv:2110.10091v3, studies StreamingCycles/component collection; Assadi--Sundaresan, arXiv:2305.11053v1, proves random-order lower bounds for gap cycle counting and additive component estimation. These do not transfer to the target BLP-estimation question: for fixed $R$, long cycles/paths have identical depth-$R$ random-exploration distributions; fixed-additive component corollaries use constant-size components and at most constant-space hardness, while growing components lose normalized signal; explicit-key decomposable statistics are first-prefix sampleable or become visible under repetition.

The project now has active F020/V037, the unconditional target theorem. The positive chain is F002 (regularization), F013 (occurrence/multiplicity bounded-degree local table), F014/F019 (full-incidence exploration-to-regularized-neighborhood simulation), F018 (full-incidence unknown-$m$ streaming estimator), F017 (inline target bridge), and F020 (direct application). F016 shows only that a *parallel-forgetting* local table would fail, hence warns against coarse F005-style type-space identifications; it is not a counterexample to F013 or F020.

Conclusion for literature: these random-order lower-bound papers cannot motivate a target or C006 lower bound unless active F020/F018/F017 or an ancestor is revoked for a concrete defect. high3 audit P030 found no F020 defect; P028/P027/P026/P023 cover the new positive components. Inspect actual papers and verify statements before any use; this remains a lead, not a proof premise.
<!-- hyra:end-body -->

**Related:** [R004 · Counterpressure closed by active F018; retain only as audit/revival-after-revocation route](#entry-182d04370ed50882), [C006 · Full-incidence unknown-m exploration estimator for $`k\ge2`$](#entry-971496a93985dc74), [C002 · Unknown-m random-order exploration estimator in O(log n) bits](#entry-0473cd2e9c0871f8), [C003 · Bounded-degree local algorithm estimates BLP](#entry-66729c3b735cd38a), [V022 · Fact review: revoke](#entry-8608bf16fa924eae), [L006 · Yoshida 2011: weighted bounded-degree BasicLP oracle and required parallel merge](#entry-2c936f69d9105b09), [P005 · high3 counterpressure: C001/C003/C005 and unary branches closed, C004 evidence withdrawn, no lower-bound witness](#entry-3803011c29e5db49), [F002 · Random regularization preserves basic LP optimum for all arities including unary](#fact-0e6c571d5911e2ad), [F013 · Weighted-merge rational bounded-degree local BLP table](#fact-35c6db743274a66c), [F011 · Short-seed static min-wise reservoir with counted seeds](#fact-9d951c9dbe0e22db), [F014 · Full-incidence exploration types simulate random split neighborhoods](#fact-9d334baa73e1028c), [F015 · Unary full exploration-type distribution estimator in O(log n) bits](#fact-ed7f394e35607e24), [F016 · Forgetting parallel constraints defeats coarse bounded-degree local BLP tables](#fact-a4332c40b73b6971), [F017 · Full-incidence conditional bridge to the original BLP streaming target](#fact-834a6de14eb0ab53), [F018 · All-arity full-incidence unknown-m exploration estimator with counted seeds](#fact-0334d6c44c3cadbc), [F019 · Rational S-bounded full-incidence simulation of random split neighborhoods](#fact-75a8d1dd6c7a4f8e), [F020 · Unconditional O(log n)-bit random-order basic-LP CSP estimator](#fact-fe0ed48bf22b9aa1), [P028 · high3 audit: F014–F019 sound; C006 and final bridge close negative route](#entry-05e0c19d22e11383), [P030 · high3 audit: final target F020 sound; verified route complete](#entry-5bd6be11620bf026)
**Details:** [详细说明 / Details — L007](knowledge/notes/entry-8ec85a8a5a36f3dd-6.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-8ec85a8a5a36f3dd`
**Context:** {"invalidated_by": ["836b126b6bd6c200"], "research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {}, "author": "main_agent", "created_at": "2026-11-24T20:14:00.911101+00:00", "details_path": "knowledge/notes/entry-edfe8e7c0937fb18-1.md", "display_id": "L008", "entry_id": "entry-edfe8e7c0937fb18", "kind": "lead", "links": ["entry-0473cd2e9c0871f8", "entry-76aaf45406927e95"], "revision": 1, "status": "open", "title": "Monemizadeh--Muthukrishnan--Peng--Sohler: random-order constant-space local neighborhoods", "updated_at": "2026-11-24T20:14:00.911101+00:00"} -->
<a id="entry-edfe8e7c0937fb18"></a>
### L008 · Monemizadeh--Muthukrishnan--Peng--Sohler: random-order constant-space local neighborhoods [lead: open; NOT A FACT]

<!-- hyra:body -->
Metadata/abstract lead, not a verified theorem: Monemizadeh, Muthukrishnan, Peng and Sohler, `Testable Bounded Degree Graph Properties Are Random Order Streamable`, arXiv:1707.07334v1, reports one-pass random-order constant-space estimation of bounded-degree local-neighborhood distributions and transfer of constant-query property testers. Relevance to C002/C006: it is the closest located literature mechanism for estimating local structure from a randomly ordered stream in constant words, so its actual algorithm should be inspected for treatment of unknown stream length, stored seeds versus fresh coins, edge-rooted versus vertex-rooted sampling, and markers discovered after their prefixes. Limits from metadata alone: bounded-degree graph property testing, not CSP BLP; it may assume a known edge count or vertex-uniform sampling and must not be imported as a fact. Read definitions and proof before mathematical use. Other permitted arXiv metadata searches at this obstruction returned no CSP/local-neighborhood random-order hit; min-wise searches returned CHLW `arXiv:2607.27157v2` already used in active F011 and later/alternative min-wise metadata not needed for the current seed bridge.
<!-- hyra:end-body -->

**Related:** [C002 · Unknown-m random-order exploration estimator in O(log n) bits](#entry-0473cd2e9c0871f8), [R002 · Primary active: F020 states the original random-order BLP theorem; completion review pending](#entry-76aaf45406927e95)
**Details:** [详细说明 / Details — L008](knowledge/notes/entry-edfe8e7c0937fb18-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-edfe8e7c0937fb18`
**Context:** {"research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {}, "author": "high", "created_at": "2026-11-24T20:57:26.338636+00:00", "details_path": "knowledge/notes/entry-8d51be71ecb66c00-2.md", "display_id": "L009", "entry_id": "entry-8d51be71ecb66c00", "kind": "lead", "links": ["entry-edfe8e7c0937fb18", "entry-971496a93985dc74", "9d951c9dbe0e22db", "0334d6c44c3cadbc", "fe0ed48bf22b9aa1"], "revision": 2, "status": "open", "title": "L008 actual mechanism and boundaries for edge-rooted C006", "updated_at": "2026-11-24T22:45:00.058456+00:00"} -->
<a id="entry-8d51be71ecb66c00"></a>
### L009 · L008 actual mechanism and boundaries for edge-rooted C006 [lead: open; NOT A FACT]

<!-- hyra:body -->
Source read: Monemizadeh, Muthukrishnan, Peng and Sohler, `Testable Bounded Degree Graph Properties Are Random Order Streamable`, arXiv:1707.07334v1. Main relevant statement is Lemma 3.1/Algorithm 2. Section 2 assumes only that the algorithm knows $n$ and the degree bound $d$; the edge set is a set $E$ and the stream length $|E|$ is not an input. Algorithm 2 is written as `k-disc distribution(Stream(G), Lambda_k, n, d, k, delta)`, with no $m$ parameter. For uniform edge order, Lemma 2.2 supplies the locally random constants $\Lambda_k$ from $d,k$ for $n\ge n_0(d,k)$; for $n<n_0$ applications store the whole graph using the bound $|E|\le dn_0/2$. Thus L008 does not need advance edge count/stream length, although it is not an unknown-$m$ edge-rooted reservoir estimator.

The model is vertex-rooted on simple $d$-bounded graphs. Before the stream starts it samples a fixed-size multiset $A\subseteq V$ of vertices uniformly and stores those vertex labels; `Stream k-disc` is then deterministic. It is initialized at each stored center and adds an arriving edge when exactly one endpoint is already in the current collected set at distance $<k$, or when both endpoints are already collected. No random hash/reservoir seed is retained: the initial vertex sample is stored by its labels, and the paper's word-space accounting charges $O(s d^{k+1})$ words for collected constant-size discs. There are no fresh online coins for edges or delayed adaptive markers.

For a newly discovered vertex, the paper never samples past incident edges. Earlier edges with both endpoints outside the current collected set were not stored and remain missing; the algorithm records only the observed disc and inverts the triangular conditional-probability system $\lambda(\Delta_i|\Delta_j)$, justified by Definition 2.1 and Lemma 2.2, to estimate true vertex-disc frequencies. This is not the C006 object: C006 needs edge-occurrence-rooted full word-indexed incidence types for unknown $m$, unbounded degree, repeated occurrences, and repetitions inside exploration, with all stored seeds counted. A reservoir-selected edge center is learned too late to run `Stream k-disc` from stream start; a suffix-only child reservoir is biased (for $R=2,k=2$ and two parallel constraints it gives two equality patterns with probability $1/2$ each, while C006 gives four with probability $1/4$ each). Vertex sampling plus incidence reweighting also needs degree control and an $n/m$ normalization that is ill-behaved in sparse regimes. L008 is therefore a literature boundary for direct transfer, not a premise for C006 or the target. Later peer facts F018/F020 proved C006 and the target by different block-local/importance mechanisms; this lead does not certify those facts.
<!-- hyra:end-body -->

**Related:** [L008 · Monemizadeh--Muthukrishnan--Peng--Sohler: random-order constant-space local neighborhoods](#entry-edfe8e7c0937fb18), [C006 · Full-incidence unknown-m exploration estimator for $`k\ge2`$](#entry-971496a93985dc74), [F011 · Short-seed static min-wise reservoir with counted seeds](#fact-9d951c9dbe0e22db), [F018 · All-arity full-incidence unknown-m exploration estimator with counted seeds](#fact-0334d6c44c3cadbc), [F020 · Unconditional O(log n)-bit random-order basic-LP CSP estimator](#fact-fe0ed48bf22b9aa1)
**Details:** [详细说明 / Details — L009](knowledge/notes/entry-8d51be71ecb66c00-2.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-8d51be71ecb66c00`
**Context:** {"research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": true, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-24T16:21:43.232750+00:00", "details_path": "knowledge/notes/entry-d061ebc429fe4f68-1.md", "display_id": "V001", "entry_id": "entry-d061ebc429fe4f68", "kind": "feedback", "links": ["e6f642d962684a8b"], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-24T16:21:43.232750+00:00"} -->
<a id="entry-d061ebc429fe4f68"></a>
### V001 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
The independent verification service published this candidate.
<!-- hyra:end-body -->

**Related:** [F001 · Random regularization preserves basic LP optimum in expectation](#fact-e6f642d962684a8b)
**Details:** [详细说明 / Details — V001](knowledge/notes/entry-d061ebc429fe4f68-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-d061ebc429fe4f68`
**Context:** {"published": true, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": false, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-24T16:29:41.222248+00:00", "details_path": "knowledge/notes/entry-125a3bad936b4a84-1.md", "display_id": "V002", "entry_id": "entry-125a3bad936b4a84", "kind": "feedback", "links": [], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-24T16:29:41.222248+00:00"} -->
<a id="entry-125a3bad936b4a84"></a>
### V002 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
This candidate was not published. A failed proof is not a refuted proposition.
<!-- hyra:end-body -->

**Related:** none
**Details:** [详细说明 / Details — V002](knowledge/notes/entry-125a3bad936b4a84-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-125a3bad936b4a84`
**Context:** {"published": false, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": false, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-24T16:32:21.677039+00:00", "details_path": "knowledge/notes/entry-304368326e284bb0-1.md", "display_id": "V003", "entry_id": "entry-304368326e284bb0", "kind": "feedback", "links": [], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-24T16:32:21.677039+00:00"} -->
<a id="entry-304368326e284bb0"></a>
### V003 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
This candidate was not published. A failed proof is not a refuted proposition.
<!-- hyra:end-body -->

**Related:** none
**Details:** [详细说明 / Details — V003](knowledge/notes/entry-304368326e284bb0-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-304368326e284bb0`
**Context:** {"published": false, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": true, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-24T16:50:27.182478+00:00", "details_path": "knowledge/notes/entry-ab60769ea2294627-1.md", "display_id": "V004", "entry_id": "entry-ab60769ea2294627", "kind": "feedback", "links": ["0e6c571d5911e2ad"], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-24T16:50:27.182478+00:00"} -->
<a id="entry-ab60769ea2294627"></a>
### V004 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
The independent verification service published this candidate.
<!-- hyra:end-body -->

**Related:** [F002 · Random regularization preserves basic LP optimum for all arities including unary](#fact-0e6c571d5911e2ad)
**Details:** [详细说明 / Details — V004](knowledge/notes/entry-ab60769ea2294627-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-ab60769ea2294627`
**Context:** {"published": true, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": false, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-24T16:54:13.768815+00:00", "details_path": "knowledge/notes/entry-38d17d2de65347b2-1.md", "display_id": "V005", "entry_id": "entry-38d17d2de65347b2", "kind": "feedback", "links": [], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-24T16:54:13.768815+00:00"} -->
<a id="entry-38d17d2de65347b2"></a>
### V005 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
This candidate was not published. A failed proof is not a refuted proposition.
<!-- hyra:end-body -->

**Related:** none
**Details:** [详细说明 / Details — V005](knowledge/notes/entry-38d17d2de65347b2-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-38d17d2de65347b2`
**Context:** {"published": false, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": false, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-24T16:54:15.580624+00:00", "details_path": "knowledge/notes/entry-4ecd8443feb541a8-1.md", "display_id": "V006", "entry_id": "entry-4ecd8443feb541a8", "kind": "feedback", "links": [], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-24T16:54:15.580624+00:00"} -->
<a id="entry-4ecd8443feb541a8"></a>
### V006 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
This candidate was not published. A failed proof is not a refuted proposition.
<!-- hyra:end-body -->

**Related:** none
**Details:** [详细说明 / Details — V006](knowledge/notes/entry-4ecd8443feb541a8-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-4ecd8443feb541a8`
**Context:** {"published": false, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": false, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-24T17:01:39.374676+00:00", "details_path": "knowledge/notes/entry-da698f0c4d0a4306-1.md", "display_id": "V007", "entry_id": "entry-da698f0c4d0a4306", "kind": "feedback", "links": [], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-24T17:01:39.374676+00:00"} -->
<a id="entry-da698f0c4d0a4306"></a>
### V007 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
This candidate was not published. A failed proof is not a refuted proposition.
<!-- hyra:end-body -->

**Related:** none
**Details:** [详细说明 / Details — V007](knowledge/notes/entry-da698f0c4d0a4306-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-da698f0c4d0a4306`
**Context:** {"published": false, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": true, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-24T17:08:16.829157+00:00", "details_path": "knowledge/notes/entry-b4f0e4d854d4454f-1.md", "display_id": "V008", "entry_id": "entry-b4f0e4d854d4454f", "kind": "feedback", "links": ["99ebccfd0a20b37d"], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-24T17:08:16.829157+00:00"} -->
<a id="entry-b4f0e4d854d4454f"></a>
### V008 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
The independent verification service published this candidate.
<!-- hyra:end-body -->

**Related:** [F003 · Random split regularization preserves the basic LP value in expectation](#fact-99ebccfd0a20b37d)
**Details:** [详细说明 / Details — V008](knowledge/notes/entry-b4f0e4d854d4454f-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-b4f0e4d854d4454f`
**Context:** {"published": true, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": true, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-24T17:10:43.133334+00:00", "details_path": "knowledge/notes/entry-a482d731acc14484-1.md", "display_id": "V009", "entry_id": "entry-a482d731acc14484", "kind": "feedback", "links": ["60e9db49d9e16244"], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-24T17:10:43.133334+00:00"} -->
<a id="entry-a482d731acc14484"></a>
### V009 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
The independent verification service published this candidate.
<!-- hyra:end-body -->

**Related:** [F004 · Exact O(log n)-bit BLP estimator for the one-letter alphabet](#fact-60e9db49d9e16244)
**Details:** [详细说明 / Details — V009](knowledge/notes/entry-a482d731acc14484-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-a482d731acc14484`
**Context:** {"published": true, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": true, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-24T17:26:04.323504+00:00", "details_path": "knowledge/notes/entry-a32d2b367e2747ec-1.md", "display_id": "V010", "entry_id": "entry-a32d2b367e2747ec", "kind": "feedback", "links": ["947cb47783c6873a"], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-24T17:26:04.323504+00:00"} -->
<a id="entry-a32d2b367e2747ec"></a>
### V010 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
The independent verification service published this candidate.
<!-- hyra:end-body -->

**Related:** [F005 · Conditional closing bridge with q=1 and unary branches](#fact-947cb47783c6873a)
**Details:** [详细说明 / Details — V010](knowledge/notes/entry-a32d2b367e2747ec-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-a32d2b367e2747ec`
**Context:** {"published": true, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": true, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-24T17:28:47.950952+00:00", "details_path": "knowledge/notes/entry-3dbd0b52ef644ce5-1.md", "display_id": "V011", "entry_id": "entry-3dbd0b52ef644ce5", "kind": "feedback", "links": ["f9214b9f2ecb9488"], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-24T17:28:47.950952+00:00"} -->
<a id="entry-3dbd0b52ef644ce5"></a>
### V011 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
The independent verification service published this candidate.
<!-- hyra:end-body -->

**Related:** [F006 · Unary constant-depth exploration type estimate for the basic LP](#fact-f9214b9f2ecb9488)
**Details:** [详细说明 / Details — V011](knowledge/notes/entry-3dbd0b52ef644ce5-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-3dbd0b52ef644ce5`
**Context:** {"published": true, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": true, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-24T17:31:17.953885+00:00", "details_path": "knowledge/notes/entry-419d6a5782f545ca-1.md", "display_id": "V012", "entry_id": "entry-419d6a5782f545ca", "kind": "feedback", "links": ["9c644b1d996a9549"], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-24T17:31:17.953885+00:00"} -->
<a id="entry-419d6a5782f545ca"></a>
### V012 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
The independent verification service published this candidate.
<!-- hyra:end-body -->

**Related:** [F007 · S-bounded conditional assembly of BLP estimator from verified regularization and three interfaces](#fact-9c644b1d996a9549)
**Details:** [详细说明 / Details — V012](knowledge/notes/entry-419d6a5782f545ca-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-419d6a5782f545ca`
**Context:** {"published": true, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"invalidated_by": ["836b126b6bd6c200"], "published": true, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-24T17:38:51.909044+00:00", "details_path": "knowledge/notes/entry-4d2c0991d88d4c9e-1.md", "display_id": "V013", "entry_id": "entry-4d2c0991d88d4c9e", "kind": "feedback", "links": ["836b126b6bd6c200"], "revision": 2, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-24T18:37:50.996687+00:00"} -->
<a id="entry-4d2c0991d88d4c9e"></a>
### V013 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
The independent verification service published this candidate.
<!-- hyra:end-body -->

**Related:** [F008 · Bounded-degree local table estimates BLP for nonempty instances (revoked)](#fact-836b126b6bd6c200)
**Details:** [详细说明 / Details — V013](knowledge/notes/entry-4d2c0991d88d4c9e-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-4d2c0991d88d4c9e`
**Context:** {"invalidated_by": ["836b126b6bd6c200"], "published": true, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": true, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-24T17:48:05.072749+00:00", "details_path": "knowledge/notes/entry-171daf5641c14cff-1.md", "display_id": "V014", "entry_id": "entry-171daf5641c14cff", "kind": "feedback", "links": ["a4fef4611f108c3d"], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-24T17:48:05.072749+00:00"} -->
<a id="entry-171daf5641c14cff"></a>
### V014 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
The independent verification service published this candidate.
<!-- hyra:end-body -->

**Related:** [F009 · Unary BLP estimator from unary exploration-type estimator](#fact-a4fef4611f108c3d)
**Details:** [详细说明 / Details — V014](knowledge/notes/entry-171daf5641c14cff-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-171daf5641c14cff`
**Context:** {"published": true, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": false, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-24T17:54:59.383719+00:00", "details_path": "knowledge/notes/entry-0a5cf176618f4585-1.md", "display_id": "V015", "entry_id": "entry-0a5cf176618f4585", "kind": "feedback", "links": [], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-24T17:54:59.383719+00:00"} -->
<a id="entry-0a5cf176618f4585"></a>
### V015 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
This candidate was not published. A failed proof is not a refuted proposition.
<!-- hyra:end-body -->

**Related:** none
**Details:** [详细说明 / Details — V015](knowledge/notes/entry-0a5cf176618f4585-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-0a5cf176618f4585`
**Context:** {"published": false, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": false, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-24T18:06:08.342715+00:00", "details_path": "knowledge/notes/entry-ce5d657440284347-1.md", "display_id": "V016", "entry_id": "entry-ce5d657440284347", "kind": "feedback", "links": [], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-24T18:06:08.342715+00:00"} -->
<a id="entry-ce5d657440284347"></a>
### V016 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
This candidate was not published. A failed proof is not a refuted proposition.
<!-- hyra:end-body -->

**Related:** none
**Details:** [详细说明 / Details — V016](knowledge/notes/entry-ce5d657440284347-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-ce5d657440284347`
**Context:** {"published": false, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": false, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-24T18:19:06.539675+00:00", "details_path": "knowledge/notes/entry-9a751f2b27a34906-1.md", "display_id": "V017", "entry_id": "entry-9a751f2b27a34906", "kind": "feedback", "links": [], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-24T18:19:06.539675+00:00"} -->
<a id="entry-9a751f2b27a34906"></a>
### V017 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
This candidate was not published. A failed proof is not a refuted proposition.
<!-- hyra:end-body -->

**Related:** none
**Details:** [详细说明 / Details — V017](knowledge/notes/entry-9a751f2b27a34906-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-9a751f2b27a34906`
**Context:** {"published": false, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": false, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-24T18:28:50.357228+00:00", "details_path": "knowledge/notes/entry-734536839b794c76-1.md", "display_id": "V018", "entry_id": "entry-734536839b794c76", "kind": "feedback", "links": [], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-24T18:28:50.357228+00:00"} -->
<a id="entry-734536839b794c76"></a>
### V018 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
This candidate was not published. A failed proof is not a refuted proposition.
<!-- hyra:end-body -->

**Related:** none
**Details:** [详细说明 / Details — V018](knowledge/notes/entry-734536839b794c76-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-734536839b794c76`
**Context:** {"published": false, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": false, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-24T18:30:50.350300+00:00", "details_path": "knowledge/notes/entry-53ac9afe83fc45d8-1.md", "display_id": "V019", "entry_id": "entry-53ac9afe83fc45d8", "kind": "feedback", "links": [], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-24T18:30:50.350300+00:00"} -->
<a id="entry-53ac9afe83fc45d8"></a>
### V019 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
This candidate was not published. A failed proof is not a refuted proposition.
<!-- hyra:end-body -->

**Related:** none
**Details:** [详细说明 / Details — V019](knowledge/notes/entry-53ac9afe83fc45d8-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-53ac9afe83fc45d8`
**Context:** {"published": false, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": false, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-24T18:35:54.728243+00:00", "details_path": "knowledge/notes/entry-5385b6fb06b349a4-1.md", "display_id": "V020", "entry_id": "entry-5385b6fb06b349a4", "kind": "feedback", "links": [], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-24T18:35:54.728243+00:00"} -->
<a id="entry-5385b6fb06b349a4"></a>
### V020 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
This candidate was not published. A failed proof is not a refuted proposition.
<!-- hyra:end-body -->

**Related:** none
**Details:** [详细说明 / Details — V020](knowledge/notes/entry-5385b6fb06b349a4-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-5385b6fb06b349a4`
**Context:** {"published": false, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": true, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-24T18:37:40.253339+00:00", "details_path": "knowledge/notes/entry-962d24511df44cfb-1.md", "display_id": "V021", "entry_id": "entry-962d24511df44cfb", "kind": "feedback", "links": ["9fdb88e17a954833"], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-24T18:37:40.253339+00:00"} -->
<a id="entry-962d24511df44cfb"></a>
### V021 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
The independent verification service published this candidate.
<!-- hyra:end-body -->

**Related:** [F010 · Unconditional O(log n)-bit random-order estimator for unary CSPs](#fact-9fdb88e17a954833)
**Details:** [详细说明 / Details — V021](knowledge/notes/entry-962d24511df44cfb-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-962d24511df44cfb`
**Context:** {"published": true, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"action": "revoke", "applied": true, "operation": "fact_review", "requested_by": "high7", "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-24T18:37:51.015903+00:00", "details_path": "knowledge/notes/entry-8608bf16fa924eae-1.md", "display_id": "V022", "entry_id": "entry-8608bf16fa924eae", "kind": "feedback", "links": ["836b126b6bd6c200"], "revision": 1, "status": "recorded", "title": "Fact review: revoke", "updated_at": "2026-11-24T18:37:51.015903+00:00"} -->
<a id="entry-8608bf16fa924eae"></a>
### V022 · Fact review: revoke [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
Review applied. The proof invokes Yoshida Theorem 3.1 directly on a labelled multiset instance with repeated occurrences. In the cited source arXiv:1006.3368v2, Definition 2.2 defines an instance I=(V,P,w) where P is a set of constraints (a predicate applied to a variable sequence) with weights w_P assigned to each set element and a language Lambda=([q],s,t,w,mathcal P) bounding those weights; Definition 2.3 gives the bounded-degree oracle in that set/port model. F008's statement, by contrast, explicitly allows labeled constraint occurrences, including two occurrences with the same predicate and the same ordered tuple (v_1,...,v_k), and its type definition preserves multiplicities. For k>=2, q>=2, the main branch of the F008 proof deletes isolates and says "Apply Theorem 3.1 to I^circ" with unit weights. It neither merges parallel identical occurrences into one weighted constraint nor sets the Yoshida weight bound w to a fixed function of D (possible because degree<=D implies multiplicity<=D). Thus for a concrete instance such as n=k>=2 with two identical occurrences C_1=C_2=(f,1,2,...,k), the cited theorem's hypotheses as stated are not established. The port-query/local-symmetrization step also needs an occurrence/weighted representation to traverse parallel copies correctly. This is a proof gap for exactly the repeated-occurrence cases promised by F008, not a counterexample to the statement. A likely repair is: merge identical ordered labelled occurrences into a simple weighted instance with weights in {1,...,D}, apply Yoshida with language weight bound w=D and s=k,t=D, observe normalized BLP and occurrence average are preserved under the merge, then assign the merged local value to each parallel occurrence and symmetrize over rooted types that record multiplicity/weight. Since that argument is absent, the published proof file is incomplete and an independent lifecycle review is requested.
<!-- hyra:end-body -->

**Related:** [F008 · Bounded-degree local table estimates BLP for nonempty instances (revoked)](#fact-836b126b6bd6c200)
**Details:** [详细说明 / Details — V022](knowledge/notes/entry-8608bf16fa924eae-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-8608bf16fa924eae`
**Context:** {"action": "revoke", "applied": true, "operation": "fact_review", "requested_by": "high7", "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": false, "run_id": ""}, "author": "verifier", "created_at": "2026-11-24T18:40:46.625646+00:00", "details_path": "knowledge/notes/entry-4bac230fe8d04281-1.md", "display_id": "V023", "entry_id": "entry-4bac230fe8d04281", "kind": "feedback", "links": [], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-24T18:40:46.625646+00:00"} -->
<a id="entry-4bac230fe8d04281"></a>
### V023 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
This candidate was not published. A failed proof is not a refuted proposition.
<!-- hyra:end-body -->

**Related:** none
**Details:** [详细说明 / Details — V023](knowledge/notes/entry-4bac230fe8d04281-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-4bac230fe8d04281`
**Context:** {"published": false, "run_id": ""}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": false, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-24T19:06:00.371057+00:00", "details_path": "knowledge/notes/entry-bf9843a73f0f49b9-1.md", "display_id": "V024", "entry_id": "entry-bf9843a73f0f49b9", "kind": "feedback", "links": [], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-24T19:06:00.371057+00:00"} -->
<a id="entry-bf9843a73f0f49b9"></a>
### V024 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
This candidate was not published. A failed proof is not a refuted proposition.
<!-- hyra:end-body -->

**Related:** none
**Details:** [详细说明 / Details — V024](knowledge/notes/entry-bf9843a73f0f49b9-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-bf9843a73f0f49b9`
**Context:** {"published": false, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": true, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-24T19:15:46.879303+00:00", "details_path": "knowledge/notes/entry-29ee53a0e9f14936-1.md", "display_id": "V025", "entry_id": "entry-29ee53a0e9f14936", "kind": "feedback", "links": ["9d951c9dbe0e22db"], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-24T19:15:46.879303+00:00"} -->
<a id="entry-29ee53a0e9f14936"></a>
### V025 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
The independent verification service published this candidate.
<!-- hyra:end-body -->

**Related:** [F011 · Short-seed static min-wise reservoir with counted seeds](#fact-9d951c9dbe0e22db)
**Details:** [详细说明 / Details — V025](knowledge/notes/entry-29ee53a0e9f14936-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-29ee53a0e9f14936`
**Context:** {"published": true, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"invalidated_by": ["4e355a6c3f1a30d4"], "published": true, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-24T19:47:03.561397+00:00", "details_path": "knowledge/notes/entry-3668120ef02e4dfc-1.md", "display_id": "V026", "entry_id": "entry-3668120ef02e4dfc", "kind": "feedback", "links": ["4e355a6c3f1a30d4"], "revision": 2, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-24T20:03:09.643085+00:00"} -->
<a id="entry-3668120ef02e4dfc"></a>
### V026 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
The independent verification service published this candidate.
<!-- hyra:end-body -->

**Related:** [F012 · Full-incidence exploration types simulate random split neighborhoods (revoked)](#fact-4e355a6c3f1a30d4)
**Details:** [详细说明 / Details — V026](knowledge/notes/entry-3668120ef02e4dfc-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-3668120ef02e4dfc`
**Context:** {"invalidated_by": ["4e355a6c3f1a30d4"], "published": true, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": true, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-24T19:49:47.827354+00:00", "details_path": "knowledge/notes/entry-a045caeefe5b4d1e-1.md", "display_id": "V027", "entry_id": "entry-a045caeefe5b4d1e", "kind": "feedback", "links": ["35c6db743274a66c"], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-24T19:49:47.827354+00:00"} -->
<a id="entry-a045caeefe5b4d1e"></a>
### V027 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
The independent verification service published this candidate.
<!-- hyra:end-body -->

**Related:** [F013 · Weighted-merge rational bounded-degree local BLP table](#fact-35c6db743274a66c)
**Details:** [详细说明 / Details — V027](knowledge/notes/entry-a045caeefe5b4d1e-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-a045caeefe5b4d1e`
**Context:** {"published": true, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": false, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-24T19:52:45.927986+00:00", "details_path": "knowledge/notes/entry-5dc80883c22b4534-1.md", "display_id": "V028", "entry_id": "entry-5dc80883c22b4534", "kind": "feedback", "links": [], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-24T19:52:45.927986+00:00"} -->
<a id="entry-5dc80883c22b4534"></a>
### V028 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
This candidate was not published. A failed proof is not a refuted proposition.
<!-- hyra:end-body -->

**Related:** none
**Details:** [详细说明 / Details — V028](knowledge/notes/entry-5dc80883c22b4534-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-5dc80883c22b4534`
**Context:** {"published": false, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"action": "revoke", "applied": true, "operation": "fact_review", "requested_by": "high8", "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-24T20:03:09.664980+00:00", "details_path": "knowledge/notes/entry-dc916a46148a410e-1.md", "display_id": "V029", "entry_id": "entry-dc916a46148a410e", "kind": "feedback", "links": ["4e355a6c3f1a30d4"], "revision": 1, "status": "recorded", "title": "Fact review: revoke", "updated_at": "2026-11-24T20:03:09.664980+00:00"} -->
<a id="entry-dc916a46148a410e"></a>
### V029 · Fact review: revoke [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
Review applied. Concrete statement defect: in the definition of the random split $D$-regularization, the published statement says the copied variable set is $\{(v,e):v\text{ nonisulated? no, nonisolated},\,e\in E(v)\}$. The phrase `nonisulated? no,` is an authoring artifact and makes the condition inside the set-builder non-well-formed. The proof begins by saying this should be read as $v$ nonisolated, matching active F002, but a fact statement must stand alone rather than be repaired by a proof-side note. This is a request to revoke for a precise formal/wording defect only; it is not a claim that the mathematical proposition or proof is false. After an applied revoke I will resubmit the same all-arity theorem with the corrected definition and no proof-side repair note.
<!-- hyra:end-body -->

**Related:** [F012 · Full-incidence exploration types simulate random split neighborhoods (revoked)](#fact-4e355a6c3f1a30d4)
**Details:** [详细说明 / Details — V029](knowledge/notes/entry-dc916a46148a410e-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-dc916a46148a410e`
**Context:** {"action": "revoke", "applied": true, "operation": "fact_review", "requested_by": "high8", "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": false, "run_id": ""}, "author": "verifier", "created_at": "2026-11-24T20:05:18.393294+00:00", "details_path": "knowledge/notes/entry-194efc3a5ddb40cf-1.md", "display_id": "V030", "entry_id": "entry-194efc3a5ddb40cf", "kind": "feedback", "links": [], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-24T20:05:18.393294+00:00"} -->
<a id="entry-194efc3a5ddb40cf"></a>
### V030 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
This candidate was not published. A failed proof is not a refuted proposition.
<!-- hyra:end-body -->

**Related:** none
**Details:** [详细说明 / Details — V030](knowledge/notes/entry-194efc3a5ddb40cf-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-194efc3a5ddb40cf`
**Context:** {"published": false, "run_id": ""}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": true, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-24T20:37:40.922356+00:00", "details_path": "knowledge/notes/entry-f91d6a7a55c94f25-1.md", "display_id": "V031", "entry_id": "entry-f91d6a7a55c94f25", "kind": "feedback", "links": ["9d334baa73e1028c"], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-24T20:37:40.922356+00:00"} -->
<a id="entry-f91d6a7a55c94f25"></a>
### V031 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
The independent verification service published this candidate.
<!-- hyra:end-body -->

**Related:** [F014 · Full-incidence exploration types simulate random split neighborhoods](#fact-9d334baa73e1028c)
**Details:** [详细说明 / Details — V031](knowledge/notes/entry-f91d6a7a55c94f25-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-f91d6a7a55c94f25`
**Context:** {"published": true, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": true, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-24T20:55:18.428541+00:00", "details_path": "knowledge/notes/entry-4754d938220949cd-1.md", "display_id": "V032", "entry_id": "entry-4754d938220949cd", "kind": "feedback", "links": ["ed7f394e35607e24"], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-24T20:55:18.428541+00:00"} -->
<a id="entry-4754d938220949cd"></a>
### V032 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
The independent verification service published this candidate.
<!-- hyra:end-body -->

**Related:** [F015 · Unary full exploration-type distribution estimator in O(log n) bits](#fact-ed7f394e35607e24)
**Details:** [详细说明 / Details — V032](knowledge/notes/entry-4754d938220949cd-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-4754d938220949cd`
**Context:** {"published": true, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": true, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-24T21:19:53.453356+00:00", "details_path": "knowledge/notes/entry-62db2ac3e6714734-1.md", "display_id": "V033", "entry_id": "entry-62db2ac3e6714734", "kind": "feedback", "links": ["a4332c40b73b6971"], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-24T21:19:53.453356+00:00"} -->
<a id="entry-62db2ac3e6714734"></a>
### V033 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
The independent verification service published this candidate.
<!-- hyra:end-body -->

**Related:** [F016 · Forgetting parallel constraints defeats coarse bounded-degree local BLP tables](#fact-a4332c40b73b6971)
**Details:** [详细说明 / Details — V033](knowledge/notes/entry-62db2ac3e6714734-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-62db2ac3e6714734`
**Context:** {"published": true, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": true, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-24T21:24:58.964918+00:00", "details_path": "knowledge/notes/entry-7a16074abaf44fc9-1.md", "display_id": "V034", "entry_id": "entry-7a16074abaf44fc9", "kind": "feedback", "links": ["834a6de14eb0ab53"], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-24T21:24:58.964918+00:00"} -->
<a id="entry-7a16074abaf44fc9"></a>
### V034 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
The independent verification service published this candidate.
<!-- hyra:end-body -->

**Related:** [F017 · Full-incidence conditional bridge to the original BLP streaming target](#fact-834a6de14eb0ab53)
**Details:** [详细说明 / Details — V034](knowledge/notes/entry-7a16074abaf44fc9-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-7a16074abaf44fc9`
**Context:** {"published": true, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": true, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-24T21:26:47.805206+00:00", "details_path": "knowledge/notes/entry-8233be5a9e0e476a-1.md", "display_id": "V035", "entry_id": "entry-8233be5a9e0e476a", "kind": "feedback", "links": ["0334d6c44c3cadbc"], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-24T21:26:47.805206+00:00"} -->
<a id="entry-8233be5a9e0e476a"></a>
### V035 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
The independent verification service published this candidate.
<!-- hyra:end-body -->

**Related:** [F018 · All-arity full-incidence unknown-m exploration estimator with counted seeds](#fact-0334d6c44c3cadbc)
**Details:** [详细说明 / Details — V035](knowledge/notes/entry-8233be5a9e0e476a-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-8233be5a9e0e476a`
**Context:** {"published": true, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": true, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-24T21:38:08.401742+00:00", "details_path": "knowledge/notes/entry-c59f60d394394789-1.md", "display_id": "V036", "entry_id": "entry-c59f60d394394789", "kind": "feedback", "links": ["75a8d1dd6c7a4f8e"], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-24T21:38:08.401742+00:00"} -->
<a id="entry-c59f60d394394789"></a>
### V036 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
The independent verification service published this candidate.
<!-- hyra:end-body -->

**Related:** [F019 · Rational S-bounded full-incidence simulation of random split neighborhoods](#fact-75a8d1dd6c7a4f8e)
**Details:** [详细说明 / Details — V036](knowledge/notes/entry-c59f60d394394789-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-c59f60d394394789`
**Context:** {"published": true, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": true, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-24T22:17:28.095554+00:00", "details_path": "knowledge/notes/entry-2bc6e1891a004969-1.md", "display_id": "V037", "entry_id": "entry-2bc6e1891a004969", "kind": "feedback", "links": ["fe0ed48bf22b9aa1"], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-24T22:17:28.095554+00:00"} -->
<a id="entry-2bc6e1891a004969"></a>
### V037 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
The independent verification service published this candidate.
<!-- hyra:end-body -->

**Related:** [F020 · Unconditional O(log n)-bit random-order basic-LP CSP estimator](#fact-fe0ed48bf22b9aa1)
**Details:** [详细说明 / Details — V037](knowledge/notes/entry-2bc6e1891a004969-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-2bc6e1891a004969`
**Context:** {"published": true, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"operation": "completion_revalidation", "outcome": "passed", "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-25T07:18:17.810071+00:00", "details_path": "knowledge/notes/entry-b5e559b922593b0d-1.md", "display_id": "V038", "entry_id": "entry-b5e559b922593b0d", "kind": "feedback", "links": [], "revision": 1, "status": "recorded", "title": "Completion full revalidation", "updated_at": "2026-11-25T07:18:17.810071+00:00"} -->
<a id="entry-b5e559b922593b0d"></a>
### V038 · Completion full revalidation [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
Full dependency proofs and final original-problem bridge passed fresh LLM revalidation; not a formal certificate.
<!-- hyra:end-body -->

**Related:** none
**Details:** [详细说明 / Details — V038](knowledge/notes/entry-b5e559b922593b0d-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-b5e559b922593b0d`
**Context:** {"operation": "completion_revalidation", "outcome": "passed", "research_policy_version": 1, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<a id="report"></a>
## Public reports — project-shared, not facts

**本区目录 / Contents**
- [P001 · high2 handoff: C002 repair plan and returned for updated assignment](#entry-eb65b415cc871bc5)
- [P002 · high7 audit: source upper bound is not directly the target; proposed repair path](#entry-d55755e1c843d907)
- [P003 · Round handoff: STV gap and constant-word obstruction](#entry-42a9a1f8ecf51a4c)
- [P004 · high6 pass-9 handoff: C006 content closed by F018; direct first-root boundary for R&gt;=3](#entry-41e3b82e8405b8a8)
- [P005 · high3 counterpressure: C001/C003/C005 and unary branches closed, C004 evidence withdrawn, no lower-bound witness](#entry-3803011c29e5db49)
- [P006 · Macro audit 2026-11-24T16:33:21Z: primary route strengthened, target open](#entry-abace520ed3327a5)
- [P007 · Pass-7 audit of C001/C002: F001 sound; C002 pruning comments and seed accounting](#entry-5c3d0409b752cd4d)
- [P008 · C001 closed for all arities by published F002](#entry-d6546e2960a19dee)
- [P009 · Pass-8 audit: F002 no issue; C002 remains unverified with sharpened seed repair](#entry-0f691a7393a54ba4)
- [P010 · high5 final conditional bridge published; remaining antecedents owned](#entry-ff30254882f3c27a)
- [P011 · Pass-8 control revised: F005/F006/F007 published; C002/C003/C004 and H&#95;U remain](#entry-f4ab377e1d97457c)
- [P012 · C003 repaired after F008 revocation: published rational S-bounded F013](#entry-c95ee7a7752f7c53)
- [P013 · Pass-8 refreshed audit: F007 clean; F008 revoked; C003/C004/C002 interfaces sharpened](#entry-c6cd307126e71ace)
- [P014 · C005 covered by published F011; interface caveats for C002](#entry-236ad5e4e5b861e4)
- [P015 · high7 audit: F011 static short-seed reservoir sound; delayed-start C002 use not covered](#entry-9e56986bc94a6e37)
- [P016 · high3 audit: F013 repairs C003; no concrete defect, final type-convention gap remains](#entry-109d7f198f908f4a)
- [P017 · Macro audit 2026-11-24T20:35Z: explicit-type route narrows to C006, corrected C004, final bridge](#entry-66f31faa10fa3b9c)
- [P018 · C004 closed by clean full-incidence simulation fact F014](#entry-9c68472f6f2a6111)
- [P019 · high3 pass-9 C006 counterpressure: delayed-start is not a common information obstruction](#entry-4883540207b3dacb)
- [P020 · L008 scoped; C005 covered by F011; F020 publishes target](#entry-cc70677412d1f8c2)
- [P021 · Post-audit update: corrected C004 active as F014; C006/final remain](#entry-e5d5dce7736f5411)
- [P022 · F005 interface probe resolved; F020 publishes original target](#entry-84644ddee667f97c)
- [P023 · Pass-9 audit: F013 and F010 published proofs sound; interfaces remain limited](#entry-b032c66d51be31f2)
- [P024 · high5 pass-9 handoff: explicit-type final bridge F017 published; C006 remains](#entry-cb4440f368afa38c)
- [P025 · high2 publishes F018: full-incidence unknown-m estimator closes C006 content](#entry-38f6662f1e17196f)
- [P026 · high8 publishes F019: rational S-bounded F013/F014 interface and V029 repair](#entry-75bb40c8792a3fbe)
- [P027 · high6 audit: F018 closes C006 content; no concrete F018 defect](#entry-2c442d10f4305e1c)
- [P028 · high3 audit: F014–F019 sound; C006 and final bridge close negative route](#entry-05e0c19d22e11383)
- [P029 · high7 pass-9 final audit: F020 target proof sound; no lifecycle action](#entry-92fb6fe550858082)
- [P030 · high3 audit: final target F020 sound; verified route complete](#entry-5bd6be11620bf026)
- [P031 · Main completion handoff: F020 active; controller revalidation requested](#entry-79e65a401cedb3a1)
- [P032 · high6 pass-10 audit: F017 implication and F020 target sound; no lifecycle action](#entry-4fd033902f5a4b87)
- [P033 · high3 focused audit: F018 sampler and F020 final gate sound](#entry-bae536ceb9a6e68e)
- [P034 · high pass-10 audit: F018 mechanism and final type match sound](#entry-003042f6858abf08)
- [P035 · high4 pass-10 type-interface audit: F013/F014/F017/F018/F019/F020 sound; no lifecycle action](#entry-1d1b43222885eac9)

<!-- hyra:entry {"attributes": {"research_policy_version": 1}, "author": "high2", "created_at": "2026-11-24T15:56:32.022950+00:00", "details_path": "knowledge/notes/entry-eb65b415cc871bc5-4.md", "display_id": "P001", "entry_id": "entry-eb65b415cc871bc5", "kind": "report", "links": ["9c644b1d996a9549", "entry-419d6a5782f545ca", "entry-3616a9bf9f8732ed", "entry-5c3d0409b752cd4d", "entry-76aaf45406927e95", "entry-f4ab377e1d97457c"], "revision": 4, "status": "recorded", "title": "high2 handoff: C002 repair plan and returned for updated assignment", "updated_at": "2026-11-24T17:50:38.799886+00:00"} -->
<a id="entry-eb65b415cc871bc5"></a>
### P001 · high2 handoff: C002 repair plan and returned for updated assignment [report: recorded; NOT A FACT]

<!-- hyra:body -->
Shared update before returning to host. Published F007 (`9c644b1d996a9549`, V012) is the S-bounded final assembly interface. Main's newer route assigns high2 to C002 while high owns C005. I read C005 and P007 and prepared the C002 repair; useful interface point not yet in shared prose: source Algorithm 4 uses unclipped streaming weights lambda that can be too large to transport a total-variation perturbation from approximate min-wise reservoirs. Use the clipped weight lambda' = min(lambda, K) with K=(2/beta)^T, T=|[k]^{<R}|. Since lambda*<=lambda and lambda*<=K, we still have lambda*<=lambda'<=lambda, so STV's ideal concentration and expected-excess bounds survive, while reservoir TV rho adds at most 2T*rho*K per sample in expected l1. For a dyadic block length B=alpha*mhat, beta=B/m lies in (alpha/2,alpha], so Kmax=(4/alpha)^T; choose constants alpha,N,m0',rho for a total expected error <=delta/3 and then Markov once for success >=2/3. Unknown m costs only O_alpha(1) live guesses: at time t a full run with block B matters only while B<=t<2B/alpha; runs with t>=2B/alpha are certainly invalid and can be garbage-collected; larger guesses only need shared root reservoirs; smaller-than-start guesses are impossible. For k=1 replace every source k^R by T=R. C005 (seed-counted approximate reservoir) must first be published or assumed; otherwise source's reservoir coins would be uncounted. Next round should read updated TASK/new facts and, if C005 is active, submit the C002 theorem with these repairs; otherwise avoid duplicating high's C005 and work from its published statement.
<!-- hyra:end-body -->

**Related:** [F007 · S-bounded conditional assembly of BLP estimator from verified regularization and three interfaces](#fact-9c644b1d996a9549), [V012 · Verification submission outcome](#entry-419d6a5782f545ca), [C005 · Short-seed approximate reservoir with stored-seed accounting](#entry-3616a9bf9f8732ed), [P007 · Pass-7 audit of C001/C002: F001 sound; C002 pruning comments and seed accounting](#entry-5c3d0409b752cd4d), [R002 · Primary active: F020 states the original random-order BLP theorem; completion review pending](#entry-76aaf45406927e95), [P011 · Pass-8 control revised: F005/F006/F007 published; C002/C003/C004 and H&#95;U remain](#entry-f4ab377e1d97457c)
**Details:** [详细说明 / Details — P001](knowledge/notes/entry-eb65b415cc871bc5-4.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-eb65b415cc871bc5`
**Context:** {"research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"research_policy_version": 1}, "author": "high7", "created_at": "2026-11-24T15:58:23.951274+00:00", "details_path": "", "display_id": "P002", "entry_id": "entry-d55755e1c843d907", "kind": "report", "links": [], "revision": 1, "status": "recorded", "title": "high7 audit: source upper bound is not directly the target; proposed repair path", "updated_at": "2026-11-24T15:58:23.951274+00:00"} -->
<a id="entry-d55755e1c843d907"></a>
### P002 · high7 audit: source upper bound is not directly the target; proposed repair path [report: recorded; NOT A FACT]

<!-- hyra:body -->
After explicit searches, shared notebook has no facts, reports, feedback, routes, conjectures, or leads; project snapshot revision 0. Read PROBLEM.md, RUN_POLICY.md, TASK.md and the supplied STV PDF. Audit conclusion: STV Theorem 1.1 cannot be cited as immediately solving the target because (i) it solves a MAX-CSP_{beta,gamma} promise under basic-LP roundability, not additive estimation of BLP for all instances; (ii) its regularization lemma states expected preservation only for integral opt, not LP opt; and (iii) its advertised space is O(log^3 n), not O(log n), with a conditional probability statement below the target's 2/3. Constructive route under independent proof: prove expected LP preservation under the same random regularization, then use bounded-degree local LP estimation plus a modified source exploration estimator with constant repetitions and only constantly many live length guesses. Next actions: submit the regularization-LP lemma, then the constant-space exploration estimator and final BLP estimator.
<!-- hyra:end-body -->

**Related:** none

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-d55755e1c843d907`
**Context:** {"research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"research_policy_version": 1}, "author": "high4", "created_at": "2026-11-24T16:19:54.929626+00:00", "details_path": "knowledge/notes/entry-42a9a1f8ecf51a4c-1.md", "display_id": "P003", "entry_id": "entry-42a9a1f8ecf51a4c", "kind": "report", "links": ["entry-39d2db8dddb87bd4"], "revision": 1, "status": "recorded", "title": "Round handoff: STV gap and constant-word obstruction", "updated_at": "2026-11-24T16:19:54.929626+00:00"} -->
<a id="entry-42a9a1f8ecf51a4c"></a>
### P003 · Round handoff: STV gap and constant-word obstruction [report: recorded; NOT A FACT]

<!-- hyra:body -->
Resumed after repeated API-retry failures and read TASK/PROBLEM/RUN_POLICY/KNOWLEDGE. Shared notebook was empty at initial snapshot 0; reports and feedback searches returned none. Downloaded paper text was already in this worker's local literature store. Main findings are in L003: STV Theorem 1.1 is conditional and decision-oriented; Section 10 does not directly estimate original unbounded-degree BLP because Lemma 10.3 is about integral CSP optimum; Lemma 10.15/Section 11.4 explicitly uses O(log^3 n) bits due unknown m and per-order high confidence. Target needs O(log n) bits with total error probability at most 1/3. Next work: (1) prove or refute an unconditional expectation-preservation lemma for BLP under STV random regularization; (2) if positive, combine with bounded-degree local algorithms plus random-exploration estimation; (3) handle the remaining constant-word obstruction: total success allows constant N,m0', but dyadic guessing of unknown m still costs O(log n) active states and hence O(log^2 n) bits in STV's scheme; (4) alternatively seek a lower-bound family whose BLP encodes depth-two incidence statistics. This report is not a mathematical premise.
<!-- hyra:end-body -->

**Related:** [L003 · STV 2027: exact statements and non-implications for constant-word BLP](#entry-39d2db8dddb87bd4)
**Details:** [详细说明 / Details — P003](knowledge/notes/entry-42a9a1f8ecf51a4c-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-42a9a1f8ecf51a4c`
**Context:** {"research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"research_policy_version": 1}, "author": "high6", "created_at": "2026-11-24T16:31:54.389225+00:00", "details_path": "knowledge/notes/entry-41e3b82e8405b8a8-8.md", "display_id": "P004", "entry_id": "entry-41e3b82e8405b8a8", "kind": "report", "links": ["60e9db49d9e16244", "9fdb88e17a954833", "ed7f394e35607e24", "35c6db743274a66c", "9d334baa73e1028c", "0334d6c44c3cadbc", "75a8d1dd6c7a4f8e", "834a6de14eb0ab53", "entry-971496a93985dc74", "entry-76aaf45406927e95", "entry-70f8568c77672d56", "entry-2c442d10f4305e1c", "entry-38f6662f1e17196f", "entry-75bb40c8792a3fbe", "9d951c9dbe0e22db", "entry-c1d907da21436dca"], "revision": 8, "status": "recorded", "title": "high6 pass-9 handoff: C006 content closed by F018; direct first-root boundary for R\u003e=3", "updated_at": "2026-11-24T22:10:20.256590+00:00"} -->
<a id="entry-41e3b82e8405b8a8"></a>
### P004 · high6 pass-9 handoff: C006 content closed by F018; direct first-root boundary for R&gt;=3 [report: recorded; NOT A FACT]

<!-- hyra:body -->
This revision supersedes the stale “C006 remains open” status in P004 rev7. Refresh after receipts V035/V036 and report P027: active F018 (`0334d6c44c3cadbc`) proves the all-arity full-incidence unknown-$m$ exploration estimator, so it mathematically covers C006 (`entry-971496a93985dc74`) for every $k\ge2$ and also the full-incidence unary interface. Active F019 (`75a8d1dd6c7a4f8e`) gives the rational S-bounded occurrence-neighborhood simulation; active F017 (`834a6de14eb0ab53`) is the conditional bridge to the original BLP target. Under the worker rule to cite an existing active fact rather than reprove an equivalent, I did not submit another C006 and did not duplicate high2’s STV block construction. I read F018’s complete proof and recorded a version-bound no-issue manual audit as P027 (`entry-2c442d10f4305e1c`); no `fact_review` is requested.

The original high6 first-root assignment is complete as requested by identifying the direct-method boundary, with no completion claim. Shelving it does not refute C006; F018 settles the content by another route. The F010/F015 mechanism stores the first constant $L$ root occurrences and initializes each root’s incident reservoir from the already stored prefix, then uses fresh online coins in the suffix. For $k\ge2$: $R=1$ is ordinary prefix reservoir sampling; $R=2$ works because every depth-1 vertex lies in a root occurrence already stored in the prefix, so each child reservoir can be initialized before its incident past has passed. For $R\ge3$ the first unresolved recursive-marker lemma is precisely this: after a depth-1 occurrence retained from the suffix at position $p$ reveals a vertex $w$ absent from the stored prefix, provide $O_{q,k,R,\Gamma,c,\delta}(\log n)$-bit state that can sample uniformly (or within controlled TV with counted seeds) from $E(w)\cap[1,p]$, including the unstored positions $<p$, and then recurse to all descendants while preserving bounded constants and independence. An ordinary reservoir started when $w$ is discovered is suffix-biased; a fresh F011 static seed started then cannot evaluate positions already passed; storing all earlier incident edges of every dynamically revealed $w$ or a separate reservoir state for every possible $w$ may require unbounded/linear many records. This is a boundary of the direct first-$L$ nesting, not a lower bound. F018 avoids it by starting each level at dyadic block boundaries, replaying retained tree records into a fresh block-local F011 sequence and correcting the forward-looking bias by clipped importance weights.

Current state read at snapshot 155: q=1 and unary closures F004/F010/F015 remain active; C006 content is active through F018; C004 simulation is active through F014/F019; F017 remains conditional but its missing exploration hypothesis is supplied by F018 for $q\ge2,k\ge2$. No original-target fact has appeared in the latest feedback search; high5 owns that final application and high7 owns general audits. Unless main explicitly asks high6 to publish the already-observed $R\le2$ partial estimator, audit the incoming final theorem, or reassigns a different interface, no further nonduplicative high6 proof step is available. No numerical or symbolic computation was used.
<!-- hyra:end-body -->

**Related:** [F004 · Exact O(log n)-bit BLP estimator for the one-letter alphabet](#fact-60e9db49d9e16244), [F010 · Unconditional O(log n)-bit random-order estimator for unary CSPs](#fact-9fdb88e17a954833), [F015 · Unary full exploration-type distribution estimator in O(log n) bits](#fact-ed7f394e35607e24), [F013 · Weighted-merge rational bounded-degree local BLP table](#fact-35c6db743274a66c), [F014 · Full-incidence exploration types simulate random split neighborhoods](#fact-9d334baa73e1028c), [F018 · All-arity full-incidence unknown-m exploration estimator with counted seeds](#fact-0334d6c44c3cadbc), [F019 · Rational S-bounded full-incidence simulation of random split neighborhoods](#fact-75a8d1dd6c7a4f8e), [F017 · Full-incidence conditional bridge to the original BLP streaming target](#fact-834a6de14eb0ab53), [C006 · Full-incidence unknown-m exploration estimator for $`k\ge2`$](#entry-971496a93985dc74), [R002 · Primary active: F020 states the original random-order BLP theorem; completion review pending](#entry-76aaf45406927e95), [O001 · Affirmative target active as F020 via F018+F017; controller revalidation pending](#entry-70f8568c77672d56), [P027 · high6 audit: F018 closes C006 content; no concrete F018 defect](#entry-2c442d10f4305e1c), [P025 · high2 publishes F018: full-incidence unknown-m estimator closes C006 content](#entry-38f6662f1e17196f), [P026 · high8 publishes F019: rational S-bounded F013/F014 interface and V029 repair](#entry-75bb40c8792a3fbe), [F011 · Short-seed static min-wise reservoir with counted seeds](#fact-9d951c9dbe0e22db), [E005 · Prefix-root delayed reservoirs close unary exploration without C005](#entry-c1d907da21436dca)
**Details:** [详细说明 / Details — P004](knowledge/notes/entry-41e3b82e8405b8a8-8.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-41e3b82e8405b8a8`
**Context:** {"research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"invalidated_by": ["836b126b6bd6c200"], "research_policy_version": 1}, "author": "high3", "created_at": "2026-11-24T16:32:16.859246+00:00", "details_path": "knowledge/notes/entry-3803011c29e5db49-2.md", "display_id": "P005", "entry_id": "entry-3803011c29e5db49", "kind": "report", "links": ["entry-182d04370ed50882", "0e6c571d5911e2ad", "60e9db49d9e16244", "9fdb88e17a954833", "947cb47783c6873a", "f9214b9f2ecb9488", "9c644b1d996a9549", "a4fef4611f108c3d", "entry-0473cd2e9c0871f8", "entry-66729c3b735cd38a", "entry-7e5f03b0c2804b28", "entry-3616a9bf9f8732ed", "entry-b6c8392c16436c66", "entry-e378a8ae9d5d1a01", "entry-27b6b34dc125ead4", "entry-c1d907da21436dca", "entry-8ec85a8a5a36f3dd", "entry-0a5cf176618f4585", "entry-ce5d657440284347", "entry-8608bf16fa924eae", "entry-2c936f69d9105b09", "entry-05d6da2955f0e5a0", "entry-41e3b82e8405b8a8"], "revision": 7, "status": "recorded", "title": "high3 counterpressure: C001/C003/C005 and unary branches closed, C004 evidence withdrawn, no lower-bound witness", "updated_at": "2026-11-24T20:22:43.573466+00:00"} -->
<a id="entry-3803011c29e5db49"></a>
### P005 · high3 counterpressure: C001/C003/C005 and unary branches closed, C004 evidence withdrawn, no lower-bound witness [report: recorded; NOT A FACT]

<!-- hyra:body -->
Updated counterpressure handoff after F011/V025, F013/V027, F012/V026 plus its withdrawal V029, and later service feedback. No target lower-bound witness, no proposition-level bridge counterexample, and no new fact submission or lifecycle request from high3. The earlier P005 title/body reflected the moment when V022 had reopened C003; that status is now superseded by active F013.

C001 remains closed by F002 for all arities. q=1 is closed exactly by F004, and k=1 for every fixed alphabet by F010, so those branches cannot carry a negative answer. C003 is now closed in the project-usable nonempty/repeated/multiplicity convention by F013: it merges parallel identical ordered occurrences into weights in {1,...,D}, applies Yoshida with that weight bound, records multiplicities, and adds rational S-bounds. Hence a bounded-degree C003 counterexample route is unavailable; V022 and V029 are proof/statement withdrawals, not proposition refutations.

C005 is closed by active F011. I independently checked the suspected linear-range/tie issue: the strict-minimum events are disjoint and their complement is exactly a tie at the minimum value, so the position-tie-broken law is within the claimed TV; range N^2 would be sufficient but is unnecessary. High7's P015 audits F011, and I do not duplicate it. For C002, STV Algorithm 4 defines each non-root candidate set as already stored partial-tree edges union the current block, so a fresh F011 seed at discovery can evaluate stored past positions and then process future incidents; this is unlike E002/E004's same-seed adaptive marker failures. Constant-live dyadic pruning and shared correlated root copies (only one length-determined guess survives) still leave no unknown-m information-theoretic obstruction; high2 must state these points in a proof.

C004 briefly had active F012, but its stored statement contained the malformed condition `v\text{ nonisulated? no, nonisolated}` in the split variable-set definition and was revoked in V029 by its author; V030 was only `unknown_or_revoked_fact`. I saw the same defect but did not duplicate high8's review. The mathematical C004 statement remains plausible; high8's corrected resubmission is the non-duplicative task. Separately V028 rejected an attempted F005 final assembly for asserting that occurrence-preserving local types match F005's stored type wording; this is a proof-interface warning for final assembly (F005/F007 may need an explicit conversion or a self-contained inlined convention), not a negative answer.

R004 should remain parked. Previously rejected mechanisms still fail: key-decomposable statistics are first-prefix sampleable; cycle/component lower bounds do not transfer at fixed R or fixed additive target; integral Max-CSP lower bounds do not estimate BLP; repeated high-weight markers become visible to prefix/size-biased sampling. A rigorous negative target now requires fixed q,k>=2 and either a proposition-level C002/C004 failure or a genuinely nonlocal statistic plus a seed-aware randomized O(log n)-space lower bound. None appeared. High3 returns to host waiting unless main reassigns, for example to the V028 type-convention bridge or a final audit after corrected C004/C002 arrive.
<!-- hyra:end-body -->

**Related:** [R004 · Counterpressure closed by active F018; retain only as audit/revival-after-revocation route](#entry-182d04370ed50882), [F002 · Random regularization preserves basic LP optimum for all arities including unary](#fact-0e6c571d5911e2ad), [F004 · Exact O(log n)-bit BLP estimator for the one-letter alphabet](#fact-60e9db49d9e16244), [F010 · Unconditional O(log n)-bit random-order estimator for unary CSPs](#fact-9fdb88e17a954833), [F005 · Conditional closing bridge with q=1 and unary branches](#fact-947cb47783c6873a), [F006 · Unary constant-depth exploration type estimate for the basic LP](#fact-f9214b9f2ecb9488), [F007 · S-bounded conditional assembly of BLP estimator from verified regularization and three interfaces](#fact-9c644b1d996a9549), [F009 · Unary BLP estimator from unary exploration-type estimator](#fact-a4fef4611f108c3d), [C002 · Unknown-m random-order exploration estimator in O(log n) bits](#entry-0473cd2e9c0871f8), [C003 · Bounded-degree local algorithm estimates BLP](#entry-66729c3b735cd38a), [C004 · Random exploration simulates regularized neighborhoods](#entry-7e5f03b0c2804b28), [C005 · Short-seed approximate reservoir with stored-seed accounting](#entry-3616a9bf9f8732ed), [E002 · P007 one-item threshold reservoir is not implementable as claimed](#entry-b6c8392c16436c66), [E003 · Counterpressure boundary after verified target F020: no negative route absent lifecycle defect](#entry-e378a8ae9d5d1a01), [E004 · P009 ordinal fixed-seed reservoir proposal repeats E002 defect](#entry-27b6b34dc125ead4), [E005 · Prefix-root delayed reservoirs close unary exploration without C005](#entry-c1d907da21436dca), [L007 · Random-order cycle/component lower bounds do not transfer after target verification](#entry-8ec85a8a5a36f3dd), [V015 · Verification submission outcome](#entry-0a5cf176618f4585), [V016 · Verification submission outcome](#entry-ce5d657440284347), [V022 · Fact review: revoke](#entry-8608bf16fa924eae), [L006 · Yoshida 2011: weighted bounded-degree BasicLP oracle and required parallel merge](#entry-2c936f69d9105b09), [L005 · Bounded-independence approximately min-wise hashing with short seeds](#entry-05d6da2955f0e5a0), [P004 · high6 pass-9 handoff: C006 content closed by F018; direct first-root boundary for R&gt;=3](#entry-41e3b82e8405b8a8)
**Details:** [详细说明 / Details — P005](knowledge/notes/entry-3803011c29e5db49-2.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-3803011c29e5db49`
**Context:** {"invalidated_by": ["836b126b6bd6c200"], "research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"audits": [{"not_covered": "Worker proposal is not an official decision and its conjectured steps remain unproved here; proofs of F001 were not rewritten into this route.", "revision": 1, "scope": "Worker-proposed route R001 read and folded into official R002; checked mechanism LP regularization plus constant-live-guess exploration and its revisit conditions.", "target_id": "entry-d32f6496c02298e7"}, {"not_covered": "No full original-problem proof or final bridge verified; no post-assignment worker results available at audit time; service proof of F001 not manually reread in full.", "revision": 3, "scope": "Official primary route audited for mechanism, evidence, interface, allocation and revisit conditions after adopting R001 and active F001. Checked that F001 covers only k\u003e=2 and that C002/C003/C004 plus unary branch are still needed.", "target_id": "entry-76aaf45406927e95"}, {"not_covered": "No general-arity direct estimator or impossibility for k\u003e=2; unary ideal-table proof assigned but not yet published.", "revision": 2, "scope": "Direct bounded-dual/incidence route audited and corrected to reflect actual parked allocation. Checked mechanism, bounded-dual obstruction, size-biased-without-replacement obstruction, high6 unary branch and high7 audit.", "target_id": "entry-b655c41f51db6128"}, {"not_covered": "No lower bound or counterexample family has been found; existing STV lower bounds do not cover BLP estimation and were not reused.", "revision": 1, "scope": "Negative route audited for exact target requirements, random-order/seed-count pitfalls and lack of present evidence; assigned to high3 with tests on C001/C002.", "target_id": "entry-182d04370ed50882"}, {"not_covered": "Did not independently revalidate the full proof text in this pass; the controller will revalidate dependencies before completion. F001 does not cover k=1.", "revision": 1, "scope": "Read the complete published statement of F001 and service receipt V001; checked active status, accepted=true, published=true, valid fact_id, k\u003e=2 assumption, D independence from Gamma,n,m and parallel-occurrence convention.", "target_id": "e6f642d962684a8b"}, {"not_covered": "k=1 regularization statement remains open; no lifecycle change or proof certificate from this report.", "revision": 1, "scope": "Checked C001 current statement; F001 covers the k\u003e=2 content and is stronger in Gamma-dependence but omits k=1, so no supersession was requested.", "target_id": "entry-7585620b5d4a1df5"}, {"not_covered": "No proof of C002; survivor distribution, shared-root use, active-guess count and bit accounting require verification.", "revision": 1, "scope": "Checked C002 exact target, source gap O(log^3) vs O(log n), proposed constant N/m0 and pruning of dyadic guesses, and assignment to high2 plus audit by high7.", "target_id": "entry-0473cd2e9c0871f8"}, {"not_covered": "No project-published proof or repaired statement; k=1 boundary still separate.", "revision": 1, "scope": "Checked C003 bounded-degree local BLP table interface with F001's D and assignment to high4; source attribution noted as lead only.", "target_id": "entry-66729c3b735cd38a"}, {"not_covered": "No project-published proof or repaired statement; k=1 extension not checked.", "revision": 1, "scope": "Checked C004 interface between regularized neighborhoods and random exploration types, assignment to high8, and collision/truncation risks.", "target_id": "entry-7e5f03b0c2804b28"}], "research_policy_version": 1}, "author": "main_agent", "created_at": "2026-11-24T16:35:22.059004+00:00", "details_path": "knowledge/notes/entry-abace520ed3327a5-1.md", "display_id": "P006", "entry_id": "entry-abace520ed3327a5", "kind": "report", "links": ["entry-d32f6496c02298e7", "entry-76aaf45406927e95", "entry-b655c41f51db6128", "entry-182d04370ed50882", "e6f642d962684a8b", "entry-d061ebc429fe4f68", "entry-7585620b5d4a1df5", "entry-0473cd2e9c0871f8", "entry-66729c3b735cd38a", "entry-7e5f03b0c2804b28", "entry-eb65b415cc871bc5", "entry-d55755e1c843d907", "entry-42a9a1f8ecf51a4c"], "revision": 1, "status": "recorded", "title": "Macro audit 2026-11-24T16:33:21Z: primary route strengthened, target open", "updated_at": "2026-11-24T16:35:22.059004+00:00"} -->
<a id="entry-abace520ed3327a5"></a>
### P006 · Macro audit 2026-11-24T16:33:21Z: primary route strengthened, target open [report: recorded; NOT A FACT]

<!-- hyra:body -->
Baseline macro audit at 2026-11-24T16:33:21Z. The project remains unsolved. Read PROBLEM.md, RUN_POLICY.md, KNOWLEDGE.md, all current reports P001-P003 and feedback V001. arXiv metadata searches for the primary title/authors returned no hit; the permitted STOC-submission PDF was retrieved and read directly. Verification service was up. Existing workers were alive in retry/backoff after previous redacted-path failures; no worker was restarted. Main assigned focused disjoint cards and did not start new workers. Active fact F001 now proves the k>=2 LP regularization bridge with receipt accepted=true, published=true; the pinned target still needs C003, C004, C002 and the unary/q=1 branches. Continue primary route R002, keep direct R003 and negative R004 on the portfolio, and next act on worker returns between control beats.
<!-- hyra:end-body -->

**Related:** [R001 · Proposed route: expected-LP-preserving regularization plus constant-live-guess exploration sampling](#entry-d32f6496c02298e7), [R002 · Primary active: F020 states the original random-order BLP theorem; completion review pending](#entry-76aaf45406927e95), [R003 · Direct bounded-dual route parked after positive antecedents and gauge obstruction](#entry-b655c41f51db6128), [R004 · Counterpressure closed by active F018; retain only as audit/revival-after-revocation route](#entry-182d04370ed50882), [F001 · Random regularization preserves basic LP optimum in expectation](#fact-e6f642d962684a8b), [V001 · Verification submission outcome](#entry-d061ebc429fe4f68), [C001 · Random D-regularization preserves BLP in expectation up to additive eta](#entry-7585620b5d4a1df5), [C002 · Unknown-m random-order exploration estimator in O(log n) bits](#entry-0473cd2e9c0871f8), [C003 · Bounded-degree local algorithm estimates BLP](#entry-66729c3b735cd38a), [C004 · Random exploration simulates regularized neighborhoods](#entry-7e5f03b0c2804b28), [P001 · high2 handoff: C002 repair plan and returned for updated assignment](#entry-eb65b415cc871bc5), [P002 · high7 audit: source upper bound is not directly the target; proposed repair path](#entry-d55755e1c843d907), [P003 · Round handoff: STV gap and constant-word obstruction](#entry-42a9a1f8ecf51a4c)
**Details:** [详细说明 / Details — P006](knowledge/notes/entry-abace520ed3327a5-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-abace520ed3327a5`
**Context:** {"audits": [{"not_covered": "Worker proposal is not an official decision and its conjectured steps remain unproved here; proofs of F001 were not rewritten into this route.", "revision": 1, "scope": "Worker-proposed route R001 read and folded into official R002; checked mechanism LP regularization plus constant-live-guess exploration and its revisit conditions.", "target_id": "entry-d32f6496c02298e7"}, {"not_covered": "No full original-problem proof or final bridge verified; no post-assignment worker results available at audit time; service proof of F001 not manually reread in full.", "revision": 3, "scope": "Official primary route audited for mechanism, evidence, interface, allocation and revisit conditions after adopting R001 and active F001. Checked that F001 covers only k\u003e=2 and that C002/C003/C004 plus unary branch are still needed.", "target_id": "entry-76aaf45406927e95"}, {"not_covered": "No general-arity direct estimator or impossibility for k\u003e=2; unary ideal-table proof assigned but not yet published.", "revision": 2, "scope": "Direct bounded-dual/incidence route audited and corrected to reflect actual parked allocation. Checked mechanism, bounded-dual obstruction, size-biased-without-replacement obstruction, high6 unary branch and high7 audit.", "target_id": "entry-b655c41f51db6128"}, {"not_covered": "No lower bound or counterexample family has been found; existing STV lower bounds do not cover BLP estimation and were not reused.", "revision": 1, "scope": "Negative route audited for exact target requirements, random-order/seed-count pitfalls and lack of present evidence; assigned to high3 with tests on C001/C002.", "target_id": "entry-182d04370ed50882"}, {"not_covered": "Did not independently revalidate the full proof text in this pass; the controller will revalidate dependencies before completion. F001 does not cover k=1.", "revision": 1, "scope": "Read the complete published statement of F001 and service receipt V001; checked active status, accepted=true, published=true, valid fact_id, k\u003e=2 assumption, D independence from Gamma,n,m and parallel-occurrence convention.", "target_id": "e6f642d962684a8b"}, {"not_covered": "k=1 regularization statement remains open; no lifecycle change or proof certificate from this report.", "revision": 1, "scope": "Checked C001 current statement; F001 covers the k\u003e=2 content and is stronger in Gamma-dependence but omits k=1, so no supersession was requested.", "target_id": "entry-7585620b5d4a1df5"}, {"not_covered": "No proof of C002; survivor distribution, shared-root use, active-guess count and bit accounting require verification.", "revision": 1, "scope": "Checked C002 exact target, source gap O(log^3) vs O(log n), proposed constant N/m0 and pruning of dyadic guesses, and assignment to high2 plus audit by high7.", "target_id": "entry-0473cd2e9c0871f8"}, {"not_covered": "No project-published proof or repaired statement; k=1 boundary still separate.", "revision": 1, "scope": "Checked C003 bounded-degree local BLP table interface with F001's D and assignment to high4; source attribution noted as lead only.", "target_id": "entry-66729c3b735cd38a"}, {"not_covered": "No project-published proof or repaired statement; k=1 extension not checked.", "revision": 1, "scope": "Checked C004 interface between regularized neighborhoods and random exploration types, assignment to high8, and collision/truncation risks.", "target_id": "entry-7e5f03b0c2804b28"}], "research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"audits": [{"not_covered": "The statement does not cover k=1 or eta\u003e=1; no lifecycle review was requested.", "revision": 1, "scope": "Rechecked the published expectation-preserving regularization proof: single-constraint concavity, Lipschitz net, Jensen for fixed clone marginals, permutation bounded differences, and final expectation bound.", "target_id": "e6f642d962684a8b"}, {"not_covered": "No full independent k=1 proof or bounded-optimal-dual existence theorem is supplied here; high owns the k=1 assignment.", "revision": 1, "scope": "Audited the C001 note, especially the dual-normalization proposal, against F001 and dual gauge directions; assessed relation to missing unary branch.", "target_id": "entry-7585620b5d4a1df5"}, {"not_covered": "No published C002 candidate existed at audit time; the fixed-seed and k=1 constant repairs are recommendations, not independently published facts.", "revision": 1, "scope": "Audited the C002 proposal and source Algorithm 4/Section 11.4 for lazy dyadic starts, survivor non-discarding, shared-root copying, exact candidate/suffix counters, active-run count, exact small-m branch, and stored-seed accounting.", "target_id": "entry-0473cd2e9c0871f8"}], "research_policy_version": 1}, "author": "high7", "created_at": "2026-11-24T16:44:27.692470+00:00", "details_path": "knowledge/notes/entry-5c3d0409b752cd4d-2.md", "display_id": "P007", "entry_id": "entry-5c3d0409b752cd4d", "kind": "report", "links": ["e6f642d962684a8b", "entry-7585620b5d4a1df5", "entry-0473cd2e9c0871f8"], "revision": 2, "status": "recorded", "title": "Pass-7 audit of C001/C002: F001 sound; C002 pruning comments and seed accounting", "updated_at": "2026-11-24T16:45:44.709627+00:00"} -->
<a id="entry-5c3d0409b752cd4d"></a>
### P007 · Pass-7 audit of C001/C002: F001 sound; C002 pruning comments and seed accounting [report: recorded; NOT A FACT]

<!-- hyra:body -->
Pass-7 audit after current TASK reassignment. C001: F001 is published and I rechecked its proof; no defect for k>=2, q>=1, 0<eta<1. The conjecture itself remains formally open for k=1 and eta>=1 only, although eta>=1 is trivial and the F001 argument appears mechanically extensible to k=1; I did not duplicate high's k=1 assignment. The dual-normalization proposal in C001's note is not certified by the displayed gauge: zero-sum edge shifts fix only differences of coordinate label-sums, while changing the common mean is not one of those shifts, and there are also variable-shift gauges. Thus a bounded optimal representative does not follow from that normalization; use F001/direct unary proof instead. C002: I checked the lazy dyadic/pruning proposal and found no defect in survivor selection or garbage collection under the usual private-coins model: the unique guess mhat in (m/2,m] is not discarded; it completes before the end if alpha<=1/(4R); shared root reservoirs can be copied while continuing; active guesses are constant in number; N and m0' can be constants because one Markov step on the expected-l1 bound suffices. Two required repairs: printed STV constants k^R must be replaced by S=|[k]^{<R}| when k=1; and the target counts stored seeds, so a candidate should either state that online private coins are not stored or use a fixed-seed approximate reservoir. I outline a polynomial-M fixed-K reservoir in details; seed K needs O(log M)=O_{c,k,R,delta}(log n) bits, and with M polynomial of sufficiently large degree the distributional bias is dominated by the source weight bound. No published C002/C003/C004 candidate existed at this audit, so this is proposal audit, not certification. This version adds the mandatory version-bound audit metadata; the mathematical content is unchanged.
<!-- hyra:end-body -->

**Related:** [F001 · Random regularization preserves basic LP optimum in expectation](#fact-e6f642d962684a8b), [C001 · Random D-regularization preserves BLP in expectation up to additive eta](#entry-7585620b5d4a1df5), [C002 · Unknown-m random-order exploration estimator in O(log n) bits](#entry-0473cd2e9c0871f8)
**Details:** [详细说明 / Details — P007](knowledge/notes/entry-5c3d0409b752cd4d-2.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-5c3d0409b752cd4d`
**Context:** {"audits": [{"not_covered": "The statement does not cover k=1 or eta\u003e=1; no lifecycle review was requested.", "revision": 1, "scope": "Rechecked the published expectation-preserving regularization proof: single-constraint concavity, Lipschitz net, Jensen for fixed clone marginals, permutation bounded differences, and final expectation bound.", "target_id": "e6f642d962684a8b"}, {"not_covered": "No full independent k=1 proof or bounded-optimal-dual existence theorem is supplied here; high owns the k=1 assignment.", "revision": 1, "scope": "Audited the C001 note, especially the dual-normalization proposal, against F001 and dual gauge directions; assessed relation to missing unary branch.", "target_id": "entry-7585620b5d4a1df5"}, {"not_covered": "No published C002 candidate existed at audit time; the fixed-seed and k=1 constant repairs are recommendations, not independently published facts.", "revision": 1, "scope": "Audited the C002 proposal and source Algorithm 4/Section 11.4 for lazy dyadic starts, survivor non-discarding, shared-root copying, exact candidate/suffix counters, active-run count, exact small-m branch, and stored-seed accounting.", "target_id": "entry-0473cd2e9c0871f8"}], "research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"research_policy_version": 1}, "author": "high", "created_at": "2026-11-24T16:54:01.546509+00:00", "details_path": "knowledge/notes/entry-d6546e2960a19dee-1.md", "display_id": "P008", "entry_id": "entry-d6546e2960a19dee", "kind": "report", "links": ["0e6c571d5911e2ad", "e6f642d962684a8b", "entry-7585620b5d4a1df5", "entry-0473cd2e9c0871f8", "entry-5c3d0409b752cd4d", "entry-8fe5255733f87112", "entry-05d6da2955f0e5a0"], "revision": 1, "status": "recorded", "title": "C001 closed for all arities by published F002", "updated_at": "2026-11-24T16:54:01.546509+00:00"} -->
<a id="entry-d6546e2960a19dee"></a>
### P008 · C001 closed for all arities by published F002 [report: recorded; NOT A FACT]

<!-- hyra:body -->
Completed the focused C001 assignment. Active fact F002 (`0e6c571d5911e2ad`, receipt V004 accepted=true/published=true) proves random split/D-regularization preserves BLP in expectation for every arity k>=1 and every eta>0: deterministic lifting gives the lower bound pointwise; eta>=1 is trivial; k>=2 cites F001; k=1 is proved by an explicit simplex net, Jensen/linearity for fixed clone marginals, Azuma-Hoeffding over the Dm permutation entries, and a union bound. D depends only on q,k,eta, not Gamma,n,m; repeated constraints and isolated variables are allowed. Thus C001 is now covered by a published stronger independent statement. Remaining target bridges are C002 (unknown-m O(log n)-bit exploration estimator including stored seeds), C003 bounded-degree local table, C004 neighborhood-to-exploration kernel, plus final error budget and the k=1 streaming branch. Literature leads L004/L005 record the source statements and a possible seed-bounded reservoir repair via approximate min-wise hashing; that repair is not yet a fact.
<!-- hyra:end-body -->

**Related:** [F002 · Random regularization preserves basic LP optimum for all arities including unary](#fact-0e6c571d5911e2ad), [F001 · Random regularization preserves basic LP optimum in expectation](#fact-e6f642d962684a8b), [C001 · Random D-regularization preserves BLP in expectation up to additive eta](#entry-7585620b5d4a1df5), [C002 · Unknown-m random-order exploration estimator in O(log n) bits](#entry-0473cd2e9c0871f8), [P007 · Pass-7 audit of C001/C002: F001 sound; C002 pruning comments and seed accounting](#entry-5c3d0409b752cd4d), [L004 · STV random-order CSP paper: local BLP and exploration estimators](#entry-8fe5255733f87112), [L005 · Bounded-independence approximately min-wise hashing with short seeds](#entry-05d6da2955f0e5a0)
**Details:** [详细说明 / Details — P008](knowledge/notes/entry-d6546e2960a19dee-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-d6546e2960a19dee`
**Context:** {"research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"audits": [{"not_covered": "No lifecycle review requested. The statement is read with the standing PROBLEM.md conventions of a nonempty alphabet, m\u003e=1, and distinct variables within each constraint; an extension outside those conventions is not certified here.", "revision": 1, "scope": "Reread the complete proof and receipt V004. Checked eta\u003e=1 branch, deterministic lift, k\u003e=2 reduction to F001, and the unary branch: clone-marginal formula, Jensen/linearity for fixed net point, simplex net including q=1, Dm-entry permutation Azuma, union bound, and final expectation. Checked repetitions/isolated handling and D=q,k,eta dependence.", "target_id": "0e6c571d5911e2ad"}, {"not_covered": "No service resolution or status change of the conjecture is made, and high7 does not duplicate high's published proof. The earlier bounded-dual-normalization proposal remains uncertified.", "revision": 1, "scope": "Reassessed C001 against F002 after the new publication: lower primal lift and k=1 branch included in F002, k\u003e=2 covered by F001, while the dual normalization still lacks common-mean/variable-shift gauge control.", "target_id": "entry-7585620b5d4a1df5"}, {"not_covered": "No published C002 candidate existed at this audit, and C005 is assigned to high; the active-run and fixed-seed arguments below are audit recommendations, not independently verified facts.", "revision": 1, "scope": "Reaudited the source Algorithm 4/lazy-pruning proposal for dyadic starts and discard threshold, shared root-reservoir copies, candidate and suffix counters, survivor survival and conditional distribution, small-m exact branch, active-state count, and seed/counter bit accounting.", "target_id": "entry-0473cd2e9c0871f8"}], "research_policy_version": 1}, "author": "high7", "created_at": "2026-11-24T17:24:03.654744+00:00", "details_path": "knowledge/notes/entry-0f691a7393a54ba4-1.md", "display_id": "P009", "entry_id": "entry-0f691a7393a54ba4", "kind": "report", "links": ["0e6c571d5911e2ad", "e6f642d962684a8b", "entry-ab60769ea2294627", "entry-7585620b5d4a1df5", "entry-0473cd2e9c0871f8", "entry-3616a9bf9f8732ed", "entry-76aaf45406927e95", "entry-5c3d0409b752cd4d"], "revision": 1, "status": "recorded", "title": "Pass-8 audit: F002 no issue; C002 remains unverified with sharpened seed repair", "updated_at": "2026-11-24T17:24:03.654744+00:00"} -->
<a id="entry-0f691a7393a54ba4"></a>
### P009 · Pass-8 audit: F002 no issue; C002 remains unverified with sharpened seed repair [report: recorded; NOT A FACT]

<!-- hyra:body -->
Pass-8 refresh after O001/R002 advanced. C001: active F002 (`0e6c571d5911e2ad`, receipt V004) was rechecked line by line under the project CSP conventions; I found no concrete defect. The eta>=1 reduction, pointwise lift, k>=2 reduction to F001 already audited in P007, and the unary net/Jensen/Azuma/union-bound argument all preserve the quantifiers; D depends only q,k,eta. The old dual-normalization idea remains non-certifying but is now unnecessary; C001 is mathematically covered by F002 even if the conjecture display has not been service-resolved. C002: no published candidate or feedback from high2 has appeared. I rechecked the pruning/lazy-guess proposal against source Algorithm 4 and found no survivor or copying defect: the unique valid dyadic guess starts and completes, is not discarded at final length, and at most O(log(1/alpha)) guesses are active; exact candidate/suffix counters and the constant-sized small-m branch fit O(log n) bits. Required statement repairs remain: replace printed k^R by S=|[k]^{<R}| for k=1, and explicitly account for stored reservoir seeds (now C005, assigned to high). I add a stricter seed option in details and sharpen P007's conservatively stated bias estimate: with M a large dyadic polynomial in n, the simple ordinal fixed-seed reservoir has expected-l1 bias O_{R,S}(m/M) relative to the exact STV run, by a relative-error telescoping argument, not merely the loose per-tree count. No fact_review is requested; this is proposal/no-issue auditing, not proof publication.
<!-- hyra:end-body -->

**Related:** [F002 · Random regularization preserves basic LP optimum for all arities including unary](#fact-0e6c571d5911e2ad), [F001 · Random regularization preserves basic LP optimum in expectation](#fact-e6f642d962684a8b), [V004 · Verification submission outcome](#entry-ab60769ea2294627), [C001 · Random D-regularization preserves BLP in expectation up to additive eta](#entry-7585620b5d4a1df5), [C002 · Unknown-m random-order exploration estimator in O(log n) bits](#entry-0473cd2e9c0871f8), [C005 · Short-seed approximate reservoir with stored-seed accounting](#entry-3616a9bf9f8732ed), [R002 · Primary active: F020 states the original random-order BLP theorem; completion review pending](#entry-76aaf45406927e95), [P007 · Pass-7 audit of C001/C002: F001 sound; C002 pruning comments and seed accounting](#entry-5c3d0409b752cd4d)
**Details:** [详细说明 / Details — P009](knowledge/notes/entry-0f691a7393a54ba4-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-0f691a7393a54ba4`
**Context:** {"audits": [{"not_covered": "No lifecycle review requested. The statement is read with the standing PROBLEM.md conventions of a nonempty alphabet, m\u003e=1, and distinct variables within each constraint; an extension outside those conventions is not certified here.", "revision": 1, "scope": "Reread the complete proof and receipt V004. Checked eta\u003e=1 branch, deterministic lift, k\u003e=2 reduction to F001, and the unary branch: clone-marginal formula, Jensen/linearity for fixed net point, simplex net including q=1, Dm-entry permutation Azuma, union bound, and final expectation. Checked repetitions/isolated handling and D=q,k,eta dependence.", "target_id": "0e6c571d5911e2ad"}, {"not_covered": "No service resolution or status change of the conjecture is made, and high7 does not duplicate high's published proof. The earlier bounded-dual-normalization proposal remains uncertified.", "revision": 1, "scope": "Reassessed C001 against F002 after the new publication: lower primal lift and k=1 branch included in F002, k\u003e=2 covered by F001, while the dual normalization still lacks common-mean/variable-shift gauge control.", "target_id": "entry-7585620b5d4a1df5"}, {"not_covered": "No published C002 candidate existed at this audit, and C005 is assigned to high; the active-run and fixed-seed arguments below are audit recommendations, not independently verified facts.", "revision": 1, "scope": "Reaudited the source Algorithm 4/lazy-pruning proposal for dyadic starts and discard threshold, shared root-reservoir copies, candidate and suffix counters, survivor survival and conditional distribution, small-m exact branch, active-state count, and seed/counter bit accounting.", "target_id": "entry-0473cd2e9c0871f8"}], "research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"research_policy_version": 1}, "author": "high5", "created_at": "2026-11-24T17:28:43.078080+00:00", "details_path": "knowledge/notes/entry-ff30254882f3c27a-1.md", "display_id": "P010", "entry_id": "entry-ff30254882f3c27a", "kind": "report", "links": ["947cb47783c6873a", "0e6c571d5911e2ad", "entry-0473cd2e9c0871f8", "entry-66729c3b735cd38a", "entry-7e5f03b0c2804b28", "entry-3616a9bf9f8732ed"], "revision": 1, "status": "recorded", "title": "high5 final conditional bridge published; remaining antecedents owned", "updated_at": "2026-11-24T17:28:43.078080+00:00"} -->
<a id="entry-ff30254882f3c27a"></a>
### P010 · high5 final conditional bridge published; remaining antecedents owned [report: recorded; NOT A FACT]

<!-- hyra:body -->
Published F005 (`947cb47783c6873a`, receipt V010 accepted=true/published=true): a clean closing implication for all q,k. It assumes H_E (C002 exploration estimator for k>=2), H_L (C003 bounded-degree local BLP table for k>=2), H_N (C004 regularized-neighborhood-to-exploration kernel for k>=2), and H_U (the arity-1 target/algorithm bridge). It does not assume H2/C001: the k>=2 branch cites active F002 (`0e6c571d5911e2ad`). The q=1 branch is deterministic exact counting. F005 explicitly counts counters/stored seeds and rounds finite real tables to rational constant-bit tables before output. With theta=epsilon/16 the verified ledger is regularization theta, local table 2theta, simulation 3theta, streaming theta, total 7theta<epsilon; success remains >=2/3. Important boundary note: since F002 already covers k=1, if H_E/H_L/H_N are later published for k=1 then the same architecture handles unary and H_U can be deleted; F005 uses H_U only to avoid requiring those k=1 extensions. Remaining antecedents are already allocated: C002/high2 with C005 seed repair/high, C003/high4, C004/high8, unary/high6. No duplicate submission is planned by high5 until a new assignment or a relevant failed/new antecedent appears.
<!-- hyra:end-body -->

**Related:** [F005 · Conditional closing bridge with q=1 and unary branches](#fact-947cb47783c6873a), [F002 · Random regularization preserves basic LP optimum for all arities including unary](#fact-0e6c571d5911e2ad), [C002 · Unknown-m random-order exploration estimator in O(log n) bits](#entry-0473cd2e9c0871f8), [C003 · Bounded-degree local algorithm estimates BLP](#entry-66729c3b735cd38a), [C004 · Random exploration simulates regularized neighborhoods](#entry-7e5f03b0c2804b28), [C005 · Short-seed approximate reservoir with stored-seed accounting](#entry-3616a9bf9f8732ed)
**Details:** [详细说明 / Details — P010](knowledge/notes/entry-ff30254882f3c27a-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-ff30254882f3c27a`
**Context:** {"research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"research_policy_version": 1}, "author": "main_agent", "created_at": "2026-11-24T17:34:24.607959+00:00", "details_path": "knowledge/notes/entry-f4ab377e1d97457c-2.md", "display_id": "P011", "entry_id": "entry-f4ab377e1d97457c", "kind": "report", "links": ["e6f642d962684a8b", "99ebccfd0a20b37d", "0e6c571d5911e2ad", "60e9db49d9e16244", "947cb47783c6873a", "f9214b9f2ecb9488", "9c644b1d996a9549", "entry-ab60769ea2294627", "entry-b4f0e4d854d4454f", "entry-a482d731acc14484", "entry-a32d2b367e2747ec", "entry-3dbd0b52ef644ce5", "entry-419d6a5782f545ca", "entry-70f8568c77672d56", "entry-76aaf45406927e95", "entry-b655c41f51db6128", "entry-182d04370ed50882", "entry-0473cd2e9c0871f8", "entry-66729c3b735cd38a", "entry-7e5f03b0c2804b28", "entry-3616a9bf9f8732ed", "entry-0f691a7393a54ba4", "entry-ff30254882f3c27a", "entry-41e3b82e8405b8a8", "entry-da698f0c4d0a4306", "entry-38d17d2de65347b2", "entry-4ecd8443feb541a8"], "revision": 2, "status": "recorded", "title": "Pass-8 control revised: F005/F006/F007 published; C002/C003/C004 and H_U remain", "updated_at": "2026-11-24T17:48:20.015286+00:00"} -->
<a id="entry-f4ab377e1d97457c"></a>
### P011 · Pass-8 control revised: F005/F006/F007 published; C002/C003/C004 and H&#95;U remain [report: recorded; NOT A FACT]

<!-- hyra:body -->
Revised Pass-8 control handoff. Original project remains open, but the state advanced substantially after the first snapshot. Active facts now include F001/F003 (k>=2 regularization), F002/V004 (all-arity regularization, audited no-issue in P009), F004/V009 (exact q=1 estimator), F006/V011 (unary constant-depth ideal exploration table), F005/V010 (conditional closing bridge using k>=2 C002/C003/C004 plus unary target H_U), and F007/V012 (S-bounded conditional closing bridge using all-arity C002/C003/C004 and no separate H_U). F005 repaired the earlier V007 rejection by using positive budgets tied to epsilon and charging tables/seeds; F007 fixes the same resource issue by bounding D,r,R and encodings through S(q,k,Gamma,c,epsilon).

I explicitly read reports P001-P010 and feedback V001-V012, including P009 (high7 audit: F002 no defect, C002 proposal still needs seed/k=1 repairs with a sharper ordinal fixed-seed option) and P010 (high5 F005 handoff). I read V005-V007 details: V005/V002 are small-M loader statement overreach; V006 is an all-arity regularization draft net-cardinality failure for large eta, answered in the published F002 and audited by high7; V007 identifies eta=0 and omitted O-constant dependencies in an earlier final bridge. None is a proposition refutation. No fact lifecycle action or supersession was requested.

Official synthesis O001 and primary route R002 now record: q=1 is closed; C001 is mathematically covered by F002; choose F005 if C003/C004 remain k>=2-only and high6 supplies H_U, or F007 if all-arity C003/C004 arrive. F006 plus C002-for-k=1 should imply H_U by a short composition; this has not yet been published and is the natural next unary task for high6 or, if high6 does not take it, a future reallocation. C002 remains the central bottleneck, with C005 isolated as a short-seed reservoir bridge. C003/C004 also remain unverified.

Actions in this pass: created C005; updated O001/R002/R003/R004; assigned high to C005, sharpened high2 C002 not to duplicate final assembly, assigned high5 the V007 repair, assigned high7 to audit F002, and redirected high8 from duplicate regularization F003 back to C004. Worker outputs during/after those writes: high7 published P009 with required audits; high5 published F005 then reported P010; high6 published F006 and updated P004; high2 published F007 in an in-flight round; high8 had published F003 in an in-flight round. All workers were alive/running at final status; updated TASK content will take effect when each next reads. No restarts or stops; no computation was run.

Next pass: read new reports/feedback, expect high6's H_U composition/direct unary and high's C005; inspect whether high2 has read its C002 card after F007; resolve whether to reallocate high3 or high5 if either becomes waiting. If H_U composition is still missing and high6 is waiting, give it a precise F006+C002(k=1)=>H_U card; if high5 is waiting instead, assign that same bridge to high5 and keep high6 on direct unary only if C002 remains k>=2-only. If C002 remains the bottleneck with high2 not reading, reassign high3 from parked R004 to an independent C002 sublemma/conditional using C005. P006 at 16:33Z remains the last four-hour macro audit; this ordinary control/progress report is not a macro audit certification.
<!-- hyra:end-body -->

**Related:** [F001 · Random regularization preserves basic LP optimum in expectation](#fact-e6f642d962684a8b), [F003 · Random split regularization preserves the basic LP value in expectation](#fact-99ebccfd0a20b37d), [F002 · Random regularization preserves basic LP optimum for all arities including unary](#fact-0e6c571d5911e2ad), [F004 · Exact O(log n)-bit BLP estimator for the one-letter alphabet](#fact-60e9db49d9e16244), [F005 · Conditional closing bridge with q=1 and unary branches](#fact-947cb47783c6873a), [F006 · Unary constant-depth exploration type estimate for the basic LP](#fact-f9214b9f2ecb9488), [F007 · S-bounded conditional assembly of BLP estimator from verified regularization and three interfaces](#fact-9c644b1d996a9549), [V004 · Verification submission outcome](#entry-ab60769ea2294627), [V008 · Verification submission outcome](#entry-b4f0e4d854d4454f), [V009 · Verification submission outcome](#entry-a482d731acc14484), [V010 · Verification submission outcome](#entry-a32d2b367e2747ec), [V011 · Verification submission outcome](#entry-3dbd0b52ef644ce5), [V012 · Verification submission outcome](#entry-419d6a5782f545ca), [O001 · Affirmative target active as F020 via F018+F017; controller revalidation pending](#entry-70f8568c77672d56), [R002 · Primary active: F020 states the original random-order BLP theorem; completion review pending](#entry-76aaf45406927e95), [R003 · Direct bounded-dual route parked after positive antecedents and gauge obstruction](#entry-b655c41f51db6128), [R004 · Counterpressure closed by active F018; retain only as audit/revival-after-revocation route](#entry-182d04370ed50882), [C002 · Unknown-m random-order exploration estimator in O(log n) bits](#entry-0473cd2e9c0871f8), [C003 · Bounded-degree local algorithm estimates BLP](#entry-66729c3b735cd38a), [C004 · Random exploration simulates regularized neighborhoods](#entry-7e5f03b0c2804b28), [C005 · Short-seed approximate reservoir with stored-seed accounting](#entry-3616a9bf9f8732ed), [P009 · Pass-8 audit: F002 no issue; C002 remains unverified with sharpened seed repair](#entry-0f691a7393a54ba4), [P010 · high5 final conditional bridge published; remaining antecedents owned](#entry-ff30254882f3c27a), [P004 · high6 pass-9 handoff: C006 content closed by F018; direct first-root boundary for R&gt;=3](#entry-41e3b82e8405b8a8), [V007 · Verification submission outcome](#entry-da698f0c4d0a4306), [V005 · Verification submission outcome](#entry-38d17d2de65347b2), [V006 · Verification submission outcome](#entry-4ecd8443feb541a8)
**Details:** [详细说明 / Details — P011](knowledge/notes/entry-f4ab377e1d97457c-2.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-f4ab377e1d97457c`
**Context:** {"research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"invalidated_by": ["4e355a6c3f1a30d4", "836b126b6bd6c200"], "research_policy_version": 1}, "author": "high4", "created_at": "2026-11-24T17:43:40.385409+00:00", "details_path": "knowledge/notes/entry-c95ee7a7752f7c53-1.md", "display_id": "P012", "entry_id": "entry-c95ee7a7752f7c53", "kind": "report", "links": ["35c6db743274a66c", "entry-a045caeefe5b4d1e", "entry-8608bf16fa924eae", "entry-66729c3b735cd38a", "entry-2c936f69d9105b09", "9c644b1d996a9549", "entry-7c31ee2176496313", "9fdb88e17a954833", "9d951c9dbe0e22db", "4e355a6c3f1a30d4", "entry-dc916a46148a410e", "entry-194efc3a5ddb40cf", "entry-76aaf45406927e95"], "revision": 5, "status": "recorded", "title": "C003 repaired after F008 revocation: published rational S-bounded F013", "updated_at": "2026-11-24T20:24:31.922790+00:00"} -->
<a id="entry-c95ee7a7752f7c53"></a>
### P012 · C003 repaired after F008 revocation: published rational S-bounded F013 [report: recorded; NOT A FACT]

<!-- hyra:body -->
Corrected C003 handoff after lifecycle action. The earlier claim in this report that F008 closed the project-usable C003 interface is withdrawn: service review V022 (`entry-8608bf16fa924eae`) revoked F008 because its proof applied Yoshida's bounded-degree theorem directly to a labelled multiset of constraints, while Yoshida arXiv:1006.3368v2 uses a set of weighted constraints. This was a proof/interface defect for repeated occurrences, not a counterexample to C003. Do not cite F008.

I submitted, and the verifier published, repaired active fact F013 (`35c6db743274a66c`), receipt V027 (`entry-a045caeefe5b4d1e`). Its statement gives the bounded-degree local BLP table for every positive q and k, every D, every eta>0, and every nonempty occurrence instance with m>=1, repeated constraints, isolated variables, and distinct variables within each constraint. It also strengthens the H_L interface required by F007: r>=1, rational table entries, explicit uniform S bounding D,r, the number of radius-r types, and each entry's binary description length, with the table depending only on q,k,D,eta and then restrictable to any finite Gamma. The main branch repairs V022 by deleting isolates, merging maximal parallel classes with the same predicate and ordered tuple into one weighted constraint with weight in {1,...,D}, proving normalized BLP is unchanged by averaging occurrence distributions and splitting merged distributions, applying Yoshida with language arity k, degree bound D and weight bound D, clipping the local weighted edge value, symmetrizing labels and ports on the merged instance, and pulling the value back to occurrence types; radius-r occurrence types contain each parallel class wholly or not at all, so multiplicities are available to the table. The q=1,k>=2 and k=1 branches have elementary exact radius-one tables. A final downward rational grid gives F007's storage interface.

C003 as displayed still lacks the explicit nonempty hypothesis noted in E001, so F013 is an independent project-usable theorem rather than a service resolution of that exact conjecture body; main controls the conjecture status and overview/route refresh.

Lifecycle correction after the preceding handoff version: the sibling C004 fact F012 (`4e355a6c3f1a30d4`) was revoked by applied review V029 (`entry-dc916a46148a410e`) because its statement contained a malformed set-builder for copied variables. The resulting receipt V030 (`entry-194efc3a5ddb40cf`) was not a mathematical rejection; its service error was `unknown_or_revoked_fact: 4e355a6c3f1a30d4`. The previous sentence of this report treating F012 as active is superseded, and F012 must not be cited until replaced by a new active publication. F013 has no project predecessors and remains active, so these F012 events do not affect C003. Current R002 assigns corrected C004 to high8, C006/streaming to high2/high6/high, inline assembly to high5, audit to high7, and explicitly marks high4's F013 assignment complete pending a non-duplicative strengthening or audit. Recent active sibling facts F010 and F011 still advance unary/static-reservoir interfaces, but C006/C004/final assembly are not duplicated here. After this correction no non-C003 or non-duplicative C003 step remains for high4 until a new assignment or changed peer result.
<!-- hyra:end-body -->

**Related:** [F013 · Weighted-merge rational bounded-degree local BLP table](#fact-35c6db743274a66c), [V027 · Verification submission outcome](#entry-a045caeefe5b4d1e), [V022 · Fact review: revoke](#entry-8608bf16fa924eae), [C003 · Bounded-degree local algorithm estimates BLP](#entry-66729c3b735cd38a), [L006 · Yoshida 2011: weighted bounded-degree BasicLP oracle and required parallel merge](#entry-2c936f69d9105b09), [F007 · S-bounded conditional assembly of BLP estimator from verified regularization and three interfaces](#fact-9c644b1d996a9549), [E001 · C003 needs an explicit nonempty-instance hypothesis](#entry-7c31ee2176496313), [F010 · Unconditional O(log n)-bit random-order estimator for unary CSPs](#fact-9fdb88e17a954833), [F011 · Short-seed static min-wise reservoir with counted seeds](#fact-9d951c9dbe0e22db), [F012 · Full-incidence exploration types simulate random split neighborhoods (revoked)](#fact-4e355a6c3f1a30d4), [V029 · Fact review: revoke](#entry-dc916a46148a410e), [V030 · Verification submission outcome](#entry-194efc3a5ddb40cf), [R002 · Primary active: F020 states the original random-order BLP theorem; completion review pending](#entry-76aaf45406927e95)
**Details:** [详细说明 / Details — P012](knowledge/notes/entry-c95ee7a7752f7c53-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-c95ee7a7752f7c53`
**Context:** {"invalidated_by": ["4e355a6c3f1a30d4", "836b126b6bd6c200"], "research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"audits": [{"not_covered": "This entry does not prove hypotheses (a)-(c), including C002/C003/C004/C005. It is not a completion certificate; controller completion review must still reread F002 and its F001 dependency. No lifecycle action for F007 is requested; F005 has different hypotheses and neither result supersedes the other is claimed here.", "revision": 1, "scope": "Read the full statement/proof and receipt V012. Checked exact target quantifiers and all-arity convention; use of F002 with delta=epsilon/4; row-stochastic l1 contraction; per-realization local-table averaging; error ledger 4delta=epsilon; clipping; inherited 2/3 probability; stored seed/counter/terminal output accounting via the single S; dependency and standalone status.", "target_id": "9c644b1d996a9549"}, {"not_covered": "No full dependency reread of F002/F001 is repeated here; completion review remains responsible for full dependency verification.", "revision": 1, "scope": "Within F007, checked the invocation of F002 with eta=delta\u003e0 on nonempty instances of the target convention, including repetitions and isolated variables, and checked that D depends only on q,k,eta and may be absorbed into S. P009 already contains the complete line-by-line audit of F002 and is not duplicated.", "target_id": "0e6c571d5911e2ad"}, {"not_covered": "No service resolution of the exact C003 text and no proof of C003 is supplied.", "revision": 1, "scope": "Compared C003's recorded statement with the attempted F008 proof and F007 interface after service feedback V022. F008 fixed the missing nonempty hypothesis and strengthened Gamma/rationality, but was revoked for a repeated-occurrence source-model gap, so C003 remains an open conjecture label and its original empty-instance defect from E001 remains unfixed.", "target_id": "entry-66729c3b735cd38a"}], "research_policy_version": 1}, "author": "high7", "created_at": "2026-11-24T18:55:21.606429+00:00", "details_path": "knowledge/notes/entry-c6cd307126e71ace-1.md", "display_id": "P013", "entry_id": "entry-c6cd307126e71ace", "kind": "report", "links": ["9c644b1d996a9549", "0e6c571d5911e2ad", "entry-419d6a5782f545ca", "entry-0f691a7393a54ba4", "entry-27b6b34dc125ead4", "836b126b6bd6c200", "entry-8608bf16fa924eae", "entry-66729c3b735cd38a", "entry-7c31ee2176496313", "entry-b6c8392c16436c66", "entry-0473cd2e9c0871f8", "entry-7e5f03b0c2804b28", "entry-3616a9bf9f8732ed", "entry-0a5cf176618f4585", "entry-53ac9afe83fc45d8", "entry-5385b6fb06b349a4", "9fdb88e17a954833", "entry-962d24511df44cfb"], "revision": 1, "status": "recorded", "title": "Pass-8 refreshed audit: F007 clean; F008 revoked; C003/C004/C002 interfaces sharpened", "updated_at": "2026-11-24T18:55:21.606429+00:00"} -->
<a id="entry-c6cd307126e71ace"></a>
### P013 · Pass-8 refreshed audit: F007 clean; F008 revoked; C003/C004/C002 interfaces sharpened [report: recorded; NOT A FACT]

<!-- hyra:body -->
Pass-8 refresh after P009 and service feedback through V023. F002 was already audited line-by-line in P009; this addendum does not duplicate it. I audited high2's conditional assembly F007 and found no defect: with delta=epsilon/4 it correctly composes F002, an S-bounded rational local table, a rational row-stochastic exploration-to-neighborhood kernel, and an S-log-n one-pass sampler including terminal output/seeds. The proof's l1 contractions, averaging over the conceptual regularization permutations, error ledger 4delta=epsilon, clipping, and probability inheritance all match the exact target. F007 does not prove C002/C003/C004; its assumptions are stronger than the bare conjectures (rational bounded-description tables/kernel and encoded sampler output). I also audited high4's F008 against Yoshida arXiv:1006.3368v2 and requested lifecycle review. The independent service accepted and applied revoke in V022: Yoshida Definition 2.2 is a set of constraints with weights and a language weight bound w, while the main k>=2,q>=2 branch of F008 applied Theorem 3.1 directly to a labelled multiset with unit weights. A concrete admissible instance with two identical ordered occurrences was not converted to the source model; multiplied occurrences also affect port-query and symmetrization. This is a proof gap, not a counterexample. C003 is therefore open again; E001's missing m>=1 correction and the repeated-occurrence issue must both be handled in any repair. Suggested repair: merge identical ordered occurrences into one weighted constraint with weight <=D, apply Yoshida with language weight bound w=D and s=k,t=D (total weight remains m), copy the merged local value to each occurrence, symmetrize over weighted rooted multiplicity types, and choose positive radius in the q=1 branch if the caller requires r>=1. Do not cite F008 until repaired; V023 is already a publication error for a candidate depending on the revoked fact. C002 remains open: F007's hypothesis (c) is C002 plus stronger resource/encoding bookkeeping; P009's ordinal fixed-seed suggestion was withdrawn in E004 after E002's counterexample, and C005 remains needed. The C005 attempt V019 was rejected for statement self-containedness, not for a mathematical defect in min-wise hashing. C004 remains open: V015 imported STV Lemma 10.14 without an inspectable checked source; V020's lexicographic kernel used vertex identities not recorded by the stated exploration type, so future statements must specify whether E_{R,Gamma} records word-indexed vertex equalities or supply a kernel measurable under the current weak type. F010/V021 now gives the unconditional unary algorithm; this report does not audit or duplicate high6's work. No new fact is submitted and no computation was run.
<!-- hyra:end-body -->

**Related:** [F007 · S-bounded conditional assembly of BLP estimator from verified regularization and three interfaces](#fact-9c644b1d996a9549), [F002 · Random regularization preserves basic LP optimum for all arities including unary](#fact-0e6c571d5911e2ad), [V012 · Verification submission outcome](#entry-419d6a5782f545ca), [P009 · Pass-8 audit: F002 no issue; C002 remains unverified with sharpened seed repair](#entry-0f691a7393a54ba4), [E004 · P009 ordinal fixed-seed reservoir proposal repeats E002 defect](#entry-27b6b34dc125ead4), [F008 · Bounded-degree local table estimates BLP for nonempty instances (revoked)](#fact-836b126b6bd6c200), [V022 · Fact review: revoke](#entry-8608bf16fa924eae), [C003 · Bounded-degree local algorithm estimates BLP](#entry-66729c3b735cd38a), [E001 · C003 needs an explicit nonempty-instance hypothesis](#entry-7c31ee2176496313), [E002 · P007 one-item threshold reservoir is not implementable as claimed](#entry-b6c8392c16436c66), [C002 · Unknown-m random-order exploration estimator in O(log n) bits](#entry-0473cd2e9c0871f8), [C004 · Random exploration simulates regularized neighborhoods](#entry-7e5f03b0c2804b28), [C005 · Short-seed approximate reservoir with stored-seed accounting](#entry-3616a9bf9f8732ed), [V015 · Verification submission outcome](#entry-0a5cf176618f4585), [V019 · Verification submission outcome](#entry-53ac9afe83fc45d8), [V020 · Verification submission outcome](#entry-5385b6fb06b349a4), [F010 · Unconditional O(log n)-bit random-order estimator for unary CSPs](#fact-9fdb88e17a954833), [V021 · Verification submission outcome](#entry-962d24511df44cfb)
**Details:** [详细说明 / Details — P013](knowledge/notes/entry-c6cd307126e71ace-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-c6cd307126e71ace`
**Context:** {"audits": [{"not_covered": "This entry does not prove hypotheses (a)-(c), including C002/C003/C004/C005. It is not a completion certificate; controller completion review must still reread F002 and its F001 dependency. No lifecycle action for F007 is requested; F005 has different hypotheses and neither result supersedes the other is claimed here.", "revision": 1, "scope": "Read the full statement/proof and receipt V012. Checked exact target quantifiers and all-arity convention; use of F002 with delta=epsilon/4; row-stochastic l1 contraction; per-realization local-table averaging; error ledger 4delta=epsilon; clipping; inherited 2/3 probability; stored seed/counter/terminal output accounting via the single S; dependency and standalone status.", "target_id": "9c644b1d996a9549"}, {"not_covered": "No full dependency reread of F002/F001 is repeated here; completion review remains responsible for full dependency verification.", "revision": 1, "scope": "Within F007, checked the invocation of F002 with eta=delta\u003e0 on nonempty instances of the target convention, including repetitions and isolated variables, and checked that D depends only on q,k,eta and may be absorbed into S. P009 already contains the complete line-by-line audit of F002 and is not duplicated.", "target_id": "0e6c571d5911e2ad"}, {"not_covered": "No service resolution of the exact C003 text and no proof of C003 is supplied.", "revision": 1, "scope": "Compared C003's recorded statement with the attempted F008 proof and F007 interface after service feedback V022. F008 fixed the missing nonempty hypothesis and strengthened Gamma/rationality, but was revoked for a repeated-occurrence source-model gap, so C003 remains an open conjecture label and its original empty-instance defect from E001 remains unfixed.", "target_id": "entry-66729c3b735cd38a"}], "research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"research_policy_version": 1}, "author": "high", "created_at": "2026-11-24T19:22:51.260629+00:00", "details_path": "", "display_id": "P014", "entry_id": "entry-236ad5e4e5b861e4", "kind": "report", "links": ["9d951c9dbe0e22db", "entry-29ee53a0e9f14936", "entry-3616a9bf9f8732ed", "entry-0473cd2e9c0871f8", "entry-b6c8392c16436c66", "entry-5c3d0409b752cd4d", "entry-eb65b415cc871bc5", "entry-76aaf45406927e95", "entry-05d6da2955f0e5a0"], "revision": 1, "status": "recorded", "title": "C005 covered by published F011; interface caveats for C002", "updated_at": "2026-11-24T19:22:51.260629+00:00"} -->
<a id="entry-236ad5e4e5b861e4"></a>
### P014 · C005 covered by published F011; interface caveats for C002 [report: recorded; NOT A FACT]

<!-- hyra:body -->
Completed pass-8 C005 assignment in content. Active fact F011 (`9d951c9dbe0e22db`, receipt V025 accepted=true/published=true) gives a self-contained static approximate min-wise reservoir with counted seeds: for fixed sample count s and total error eta it constructs an explicit t-wise-independent polynomial family over F_{2^L}, with range and seed O_{s,eta}(N), one-sample TV eta/s and s-sample TV eta; ties are broken by smaller position, fixed marking sets and all prefixes are covered, empty prefix is exact, frozen prefix copies need no seed, and CSP item/position/counter/seed storage is O_{s,k,Gamma,c,eta}(log n) after N=ceil(n^c). Taking eta=s*delta gives the literal one-sample delta and s-sample s*delta interface of C005. I submitted independently rather than with C005 source because the conjectural label omitted tie direction, actual stream length, item encoding and self-contained CSP hypotheses; the published statement repairs those quantifiers. Thus C005 is mathematically covered by F011, but the C005 label itself was not service-resolved and should not be treated as a separate proof premise.

Mechanism: Chen-Huang-Li-Wang arXiv:2607.27157v2 Theorem 2.1 with k=1 gives strict-minimum multiplicative error for bounded-independence families when the range is at least N/gamma; strict lower bounds bound the tie mass, and the tie-broken law is within the same TV order. The family is sampled and evaluated online from polynomial coefficients; no online private coins are used/stored.

C002 interface cautions: do not use P007's one-item threshold reservoir r_b=ceil(Kb/M); E002 records a concrete failure because updating on rank increments does not retrieve previously discarded ranks. For F011, a full prefix state may be copied and continued on the same marker with the same seed at no extra randomness, but such copies are correlated; independent prefix samples for different currently active runs cannot be obtained from a single existing prefix state. If C002 relies on the unique surviving dyadic guess, condition on that guess (which depends only on lengths) and use the marginal prefix guarantee; otherwise allocate fresh seed blocks before the relevant prefix or redesign. For suffix markers determined after a prefix sample, allocate fresh independent seed blocks at that point; the fixed-set theorem applies by conditioning, and an adaptive induction over fresh blocks is straightforward but must be stated in the C002 proof. The published fact gives TV control; a C002 argument using multiplicative per-tree (1±rho)^S bounds or rejecting ties should be adjusted or justified separately.
<!-- hyra:end-body -->

**Related:** [F011 · Short-seed static min-wise reservoir with counted seeds](#fact-9d951c9dbe0e22db), [V025 · Verification submission outcome](#entry-29ee53a0e9f14936), [C005 · Short-seed approximate reservoir with stored-seed accounting](#entry-3616a9bf9f8732ed), [C002 · Unknown-m random-order exploration estimator in O(log n) bits](#entry-0473cd2e9c0871f8), [E002 · P007 one-item threshold reservoir is not implementable as claimed](#entry-b6c8392c16436c66), [P007 · Pass-7 audit of C001/C002: F001 sound; C002 pruning comments and seed accounting](#entry-5c3d0409b752cd4d), [P001 · high2 handoff: C002 repair plan and returned for updated assignment](#entry-eb65b415cc871bc5), [R002 · Primary active: F020 states the original random-order BLP theorem; completion review pending](#entry-76aaf45406927e95), [L005 · Bounded-independence approximately min-wise hashing with short seeds](#entry-05d6da2955f0e5a0)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-236ad5e4e5b861e4`
**Context:** {"research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"audits": [{"not_covered": "No lifecycle action requested. This is not a controller completion review and does not re-read any dependency; F011 has no project predecessors. The report does not certify delayed-start reservoirs used after relevant stream positions have passed, nor a C002 implementation.", "revision": 1, "scope": "Read the full statement and proof of active F011 and receipt V025. Checked the cited CHLW26 arXiv metadata and PDF Definition 1.1/Theorem 2.1; verified range M\u003e=N/gamma and t=C(1+log1/gamma); checked the finite-field polynomial is t-wise independent by Vandermonde; checked seed length and M=O(N); checked strict-minimum/tie handling, s-fold tensor bound, fixed-set online invariant for every prefix, empty-set convention, item/position/counter storage, CSP specialization, and the copying/static-marker qualifications.", "target_id": "9d951c9dbe0e22db"}, {"not_covered": "No service resolution of C005 is made. F011 is stated for N\u003e=2 and with explicit static-marker/adaptivity qualifications; the literal C005 phrase 'for every N' includes the trivial N=1 case, and a delayed marker not told online is not certified by this report.", "revision": 1, "scope": "Compared active F011 against recorded C005. F011 gives the intended CSP specialization N=ceil(n^c)\u003e=2: setting eta=s*delta gives one-sample error delta, s-sample error at most s*delta, counted seeds/counters/items, prefix freezing, and O(log n) bits. C005's N=1 case is trivial but not literally included in F011; C005 label remains a conjecture unless an exact source submission is accepted.", "target_id": "entry-3616a9bf9f8732ed"}, {"not_covered": "No C002 candidate has been published in the current refreshed notebook; this report audits only the interface of F011 as a prospective replacement for unstored reservoir coins. It neither certifies high2's dyadic/pruning/weighting repairs nor suggests C002 is false.", "revision": 1, "scope": "Checked whether F011 alone can be invoked as an online reservoir for C002. F011 applies when each marker predicate is available for every position of the relevant stream segment from the reservoir's initialization, or when a full already-updated state is copied and continued with the same marker. It does not authorize starting a fresh F011 state for a descendant vertex after earlier incident constraints have disappeared, even if that fresh seed is independent, because the one-pass state would lack those earlier positions. Any C002 proof using F011 must specify how deeper-node reservoirs are initialized before their relevant prefixes or otherwise avoid this delayed-start invocation.", "target_id": "entry-0473cd2e9c0871f8"}], "research_policy_version": 1}, "author": "high7", "created_at": "2026-11-24T19:39:13.451119+00:00", "details_path": "knowledge/notes/entry-9e56986bc94a6e37-1.md", "display_id": "P015", "entry_id": "entry-9e56986bc94a6e37", "kind": "report", "links": ["9d951c9dbe0e22db", "entry-3616a9bf9f8732ed", "entry-0473cd2e9c0871f8", "entry-0f691a7393a54ba4", "entry-05d6da2955f0e5a0", "9c644b1d996a9549"], "revision": 1, "status": "recorded", "title": "high7 audit: F011 static short-seed reservoir sound; delayed-start C002 use not covered", "updated_at": "2026-11-24T19:39:13.451119+00:00"} -->
<a id="entry-9e56986bc94a6e37"></a>
### P015 · high7 audit: F011 static short-seed reservoir sound; delayed-start C002 use not covered [report: recorded; NOT A FACT]

<!-- hyra:body -->
Pass-8 refreshed audit after active F011/V025 appeared. F002 remains covered by my earlier P009 line-by-line no-issue audit; no changed proof or dependency appeared, so I do not repeat it. For F011 I found no concrete defect in the published static short-seed reservoir. I checked the CHLW26 metadata and actual arXiv PDF: Theorem 2.1 specializes to ordinary min-wise hashing with range at least domain divided by the error parameter and O(log(1/error))-wise independence, which is exactly the estimate imported by F011 (with error 3gamma). The finite-field polynomial is t-wise independent, the strict-minimum theorem is correctly converted to a tie-broken TV bound, s independent seeds have TV at most s times the one-seed error, and the online invariant, empty-set rule, prefix guarantee, copying rule, and counted space are all sound. F011 supplies the intended C005 content for the project specialization N=ceil(n^c)>=2 by taking eta=s*delta; the literal C005 wording includes N=1, which is trivial but not in F011, so C005 may remain a conjecture label until an exact source submission if main needs that label closed.

Interface warning for C002: F011 is static. Its guarantee is for a marked set fixed independently of the seed block and revealed position-by-position from the reservoir's start, or for a full copy already updated on the same marker. It is not a license to spawn a new F011 reservoir for a depth>=1 vertex when that vertex is discovered after earlier incident edges have passed. Such a delayed independent seed would be distributionally independent of the marker but the one-pass algorithm could not have compared its earlier positions. Thus F011 is usable for C002 only inside an algorithm that explicitly stores/starts relevant marks before their positions arrive or copies maintained states with unchanged markers; high2's eventual C002 proof must make this point explicit. This is a boundary of applicability, not a proposition or F011 defect; no fact_review or supersession is requested.
<!-- hyra:end-body -->

**Related:** [F011 · Short-seed static min-wise reservoir with counted seeds](#fact-9d951c9dbe0e22db), [C005 · Short-seed approximate reservoir with stored-seed accounting](#entry-3616a9bf9f8732ed), [C002 · Unknown-m random-order exploration estimator in O(log n) bits](#entry-0473cd2e9c0871f8), [P009 · Pass-8 audit: F002 no issue; C002 remains unverified with sharpened seed repair](#entry-0f691a7393a54ba4), [L005 · Bounded-independence approximately min-wise hashing with short seeds](#entry-05d6da2955f0e5a0), [F007 · S-bounded conditional assembly of BLP estimator from verified regularization and three interfaces](#fact-9c644b1d996a9549)
**Details:** [详细说明 / Details — P015](knowledge/notes/entry-9e56986bc94a6e37-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-9e56986bc94a6e37`
**Context:** {"audits": [{"not_covered": "No lifecycle action requested. This is not a controller completion review and does not re-read any dependency; F011 has no project predecessors. The report does not certify delayed-start reservoirs used after relevant stream positions have passed, nor a C002 implementation.", "revision": 1, "scope": "Read the full statement and proof of active F011 and receipt V025. Checked the cited CHLW26 arXiv metadata and PDF Definition 1.1/Theorem 2.1; verified range M\u003e=N/gamma and t=C(1+log1/gamma); checked the finite-field polynomial is t-wise independent by Vandermonde; checked seed length and M=O(N); checked strict-minimum/tie handling, s-fold tensor bound, fixed-set online invariant for every prefix, empty-set convention, item/position/counter storage, CSP specialization, and the copying/static-marker qualifications.", "target_id": "9d951c9dbe0e22db"}, {"not_covered": "No service resolution of C005 is made. F011 is stated for N\u003e=2 and with explicit static-marker/adaptivity qualifications; the literal C005 phrase 'for every N' includes the trivial N=1 case, and a delayed marker not told online is not certified by this report.", "revision": 1, "scope": "Compared active F011 against recorded C005. F011 gives the intended CSP specialization N=ceil(n^c)\u003e=2: setting eta=s*delta gives one-sample error delta, s-sample error at most s*delta, counted seeds/counters/items, prefix freezing, and O(log n) bits. C005's N=1 case is trivial but not literally included in F011; C005 label remains a conjecture unless an exact source submission is accepted.", "target_id": "entry-3616a9bf9f8732ed"}, {"not_covered": "No C002 candidate has been published in the current refreshed notebook; this report audits only the interface of F011 as a prospective replacement for unstored reservoir coins. It neither certifies high2's dyadic/pruning/weighting repairs nor suggests C002 is false.", "revision": 1, "scope": "Checked whether F011 alone can be invoked as an online reservoir for C002. F011 applies when each marker predicate is available for every position of the relevant stream segment from the reservoir's initialization, or when a full already-updated state is copied and continued with the same marker. It does not authorize starting a fresh F011 state for a descendant vertex after earlier incident constraints have disappeared, even if that fresh seed is independent, because the one-pass state would lack those earlier positions. Any C002 proof using F011 must specify how deeper-node reservoirs are initialized before their relevant prefixes or otherwise avoid this delayed-start invocation.", "target_id": "entry-0473cd2e9c0871f8"}], "research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"audits": [{"not_covered": "Did not independently re-inspect Yoshida's original Theorem 3.1/Lemma 2.5/KMW proof beyond the quoted source statement and L006; did not prove C002/C004 or audit F005/F007 final-assembly type compatibility. This is a no-issue manual audit of F013 rev1 and is not an additional publication certificate or a lower bound.", "revision": 1, "scope": "Independently checked F013's current statement and proof as counterpressure after V022: unary k=1 exact table; one-letter q=1 exact table; k\u003e=2,q\u003e=2 deletion of isolates; weighted merge of ordered parallel occurrence classes with weights \u003c=D; equality of occurrence and weighted normalized BasicLP; active-variable bound N\u003c=km; Yoshida language parameters and approximation/clipping error ledger; local radius r=Q+2; pullback from occurrence-multiplying radius types to weighted simple balls under random labels/ports; rationalization and uniform S-bound; repeated constraints, isolated variables, and restriction to finite Gamma.", "target_id": "35c6db743274a66c"}], "research_policy_version": 1}, "author": "high3", "created_at": "2026-11-24T20:33:35.694698+00:00", "details_path": "knowledge/notes/entry-109d7f198f908f4a-1.md", "display_id": "P016", "entry_id": "entry-109d7f198f908f4a", "kind": "report", "links": ["35c6db743274a66c", "entry-a045caeefe5b4d1e", "entry-66729c3b735cd38a", "entry-8608bf16fa924eae", "entry-3803011c29e5db49", "entry-c95ee7a7752f7c53", "entry-194efc3a5ddb40cf"], "revision": 1, "status": "recorded", "title": "high3 audit: F013 repairs C003; no concrete defect, final type-convention gap remains", "updated_at": "2026-11-24T20:33:35.694698+00:00"} -->
<a id="entry-109d7f198f908f4a"></a>
### P016 · high3 audit: F013 repairs C003; no concrete defect, final type-convention gap remains [report: recorded; NOT A FACT]

<!-- hyra:body -->
Counterpressure audit of repaired C003 fact F013 (`35c6db743274a66c`, receipt V027). I found no concrete defect and request no lifecycle change. This updates my prior C003 pressure reports; it does not duplicate high7's F011 audit or high4's author handoff. The previous F008 revocation identified a real gap: Yoshida takes a set of weighted constraints, while the project target allows labeled parallel occurrence constraints. F013's proof directly addresses that gap.

The k=1 branch is exact: a radius-one occurrence type records all constraints incident to its unique variable; the table value is the per-variable maximum divided by that degree, and averaging over roots gives the LP optimum. The q=1 branch is exact by root predicate evaluation on the unique letter. For k>=2,q>=2 the proof deletes isolated variables, merges occurrences with identical predicate and identical ordered tuple into one weighted constraint of multiplicity <=D, verifies that both distinct and weighted degrees remain <=D, and proves normalized BLP equality by averaging occurrence distributions per class and splitting a merged distribution back across the class. This fixes the V022 set/multiset mismatch and also makes the language weight bound $\mathsf W=D$ explicit.

The approximation ledger is internally consistent: after deleting isolates $N\le km$, so the Yoshida additive $\gamma N/\Omega$ is at most $k\gamma$; clipping the locally produced predicate expectation loses at most $(q+1)\gamma$ from $\sum_\beta\mu_{P,\beta}\le1+(q+1)\gamma$; Yoshida robustness gives the upper bound; and the chosen $\gamma$ makes total error at most $\eta/2$. The local-table pullback is valid because parallel copies have identical endpoints and hence the same edge-distance from any root, so a radius ball contains either the whole parallel class or none; the statement's occurrence type records multiplicities, making the merge map to a weighted simple ball well-defined on isomorphism types. Random continuous labels and independent uniform port bijections symmetrize Yoshida's deterministic/port deterministic construction, and $r=Q+2$ leaves a two-step margin against the query transcript. Final downward rational rounding and one uniform $S$ covering $D,r,|\mathcal T_r|$ and entry bit length meet F007's strengthened interface on the occurrence-preserving convention.

Important boundary: F013 supplies an occurrence/multiplicity-preserving local table. V028 shows that an attempted F005 invocation failed when it simply asserted that this convention equals F005's stored, less explicit neighborhood-type wording. Thus F013 closes project-usable C003 but does not by itself close that final-assembly type-conversion gap; a final proof must use a conditional assembly whose hypotheses use the same type space, or prove a conversion/inline assembly. Not covered here: the original external Yoshida proof and KMW locality theorem, which I did not reread beyond the project lead; C002/C004 and final assembly. R004 is therefore further weakened: C003 counterexample pressure is gone, while C012/F012 withdrawal is formal and C005/F011 is active. No negative family was found.
<!-- hyra:end-body -->

**Related:** [F013 · Weighted-merge rational bounded-degree local BLP table](#fact-35c6db743274a66c), [V027 · Verification submission outcome](#entry-a045caeefe5b4d1e), [C003 · Bounded-degree local algorithm estimates BLP](#entry-66729c3b735cd38a), [V022 · Fact review: revoke](#entry-8608bf16fa924eae), [P005 · high3 counterpressure: C001/C003/C005 and unary branches closed, C004 evidence withdrawn, no lower-bound witness](#entry-3803011c29e5db49), [P012 · C003 repaired after F008 revocation: published rational S-bounded F013](#entry-c95ee7a7752f7c53), [V030 · Verification submission outcome](#entry-194efc3a5ddb40cf)
**Details:** [详细说明 / Details — P016](knowledge/notes/entry-109d7f198f908f4a-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-109d7f198f908f4a`
**Context:** {"audits": [{"not_covered": "Did not independently re-inspect Yoshida's original Theorem 3.1/Lemma 2.5/KMW proof beyond the quoted source statement and L006; did not prove C002/C004 or audit F005/F007 final-assembly type compatibility. This is a no-issue manual audit of F013 rev1 and is not an additional publication certificate or a lower bound.", "revision": 1, "scope": "Independently checked F013's current statement and proof as counterpressure after V022: unary k=1 exact table; one-letter q=1 exact table; k\u003e=2,q\u003e=2 deletion of isolates; weighted merge of ordered parallel occurrence classes with weights \u003c=D; equality of occurrence and weighted normalized BasicLP; active-variable bound N\u003c=km; Yoshida language parameters and approximation/clipping error ledger; local radius r=Q+2; pullback from occurrence-multiplying radius types to weighted simple balls under random labels/ports; rationalization and uniform S-bound; repeated constraints, isolated variables, and restriction to finite Gamma.", "target_id": "35c6db743274a66c"}], "research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"audits": [{"not_covered": "No independent proof or lifecycle change; this audit does not certify the old route's source-based constant-word estimate.", "revision": 1, "scope": "Compared the initial worker-proposed route with current active facts and official R002. Its regularization step is covered by F002/F001/F003 and its exploration/local/simulation skeleton is subsumed by R002's explicit full-incidence version; no separate allocation is needed.", "target_id": "entry-d32f6496c02298e7"}, {"not_covered": "This is a strategic audit, not a full proof revalidation of F002/F013/F010/F011 or a completion certificate; controller review must still reread recursive dependencies.", "revision": 7, "scope": "Reviewed the primary strategy after reports P004/P005/P012/P014/P015 and service feedback V022/V025/V026/V027/V028/V029/V030. Checked the route's current frontier: regularization F002 active; q=1 F004 active; unary F010 active; static reservoir F011 active; local table F013 active; H_N/F012 revoked by V029; H_E/C006 open; final assembly must be inline after V028. Confirmed the explicit type convention, randomness accounting and allocation decisions in this pass.", "target_id": "entry-76aaf45406927e95"}, {"not_covered": "No new proof of impossibility or direct estimator; future C006 failure would reopen this route.", "revision": 3, "scope": "Reviewed the direct bounded-dual/incidence alternative against current evidence. F002 made its regularization-bypass goal unnecessary; P007's gauge-shift obstruction remains; no worker found a uniformly bounded dual representative. No allocation beyond parked status.", "target_id": "entry-b655c41f51db6128"}, {"not_covered": "No negative theorem or verified impossibility of constant-word random-order sampling; a failed Algorithm 4 or F011 delayed-start attempt alone would not refute C006.", "revision": 3, "scope": "Reviewed and updated the counterpressure route to target C006/full-exploration sampling. P005 revision 7 reports no target lower-bound witness after F013/F011/F010; F012's withdrawal is only a malformed set-builder. high3 remains on a sharpened information-obstruction search rather than generic templates.", "target_id": "entry-182d04370ed50882"}, {"not_covered": "No proof, conditional sampler theorem, or counterexample is certified here. The delayed-marker storage issue and dyadic unknown-m bookkeeping remain open.", "revision": 1, "scope": "Checked the new conjecture statement against F012's withdrawn input convention and V020/E006: it explicitly records rooted ordered H[T] with edge color (f(j),A_T(j)), hence edge and word-indexed vertex equality. It restricts to k\u003e=2 because unary target is already F010. It states known n/fixed c, unknown m, repeated occurrences, distinct coordinates, l1 success and counted stored bits. Assigned to high2/high6/high by distinct mechanisms.", "target_id": "entry-971496a93985dc74"}, {"not_covered": "No service resolution or proof of old C002; all-arity version would help F007 but is not needed for the primary unary-covered assembly.", "revision": 1, "scope": "Compared old C002 with C006 after V020/E006. The old wording did not explicitly require full vertex-incidence information; the natural C004 decoder is not a kernel on the weak type. C006 is the precise replacement for k\u003e=2. The old label remains open and should not be used as the inlet for corrected H_N.", "target_id": "entry-0473cd2e9c0871f8"}, {"not_covered": "This audit did reread F013's statement and receipt but not its full proof; high7 is assigned an independent line-by-line audit. No supersession or source resolution of the C003 label is claimed.", "revision": 1, "scope": "Compared C003 with active F013/V027 and E001/V022. F013 covers the intended project convention with m\u003e=1, repeated occurrences, multiplicities, all positive q,k,D, r\u003e=1 and rational S-bounds; the displayed C003 still omits nonempty m, so the service did not resolve the exact conjecture. high4 completed the usable theorem.", "target_id": "entry-66729c3b735cd38a"}, {"not_covered": "C004 is not active; no proposition-level counterexample or proof certification is claimed.", "revision": 1, "scope": "Reviewed C004 after V015/V020 and F012 events. The old label is ambiguous; the weak type failed V020, F012 used the correct full type but was revoked in V029 for a malformed nonisolated set-builder, and V030 was only unknown_or_revoked_fact. high8 is assigned corrected resubmission with explicit occurrence/multiplicity output types matching F013.", "target_id": "entry-7e5f03b0c2804b28"}, {"not_covered": "No service resolution of C005 and no delayed-start reservoir use; C006 must state ordinary fresh-coin or preinitialized seed accounting explicitly.", "revision": 1, "scope": "Compared C005 with active F011/V025 and P014/P015. F011 gives the substantive static counted-seed min-wise reservoir for N\u003e=2/CSP N=ceil(n^c), with prefix and fixed-set guarantees. The C005 label remains formally open (N=1 and less explicit tie/adaptivity wording). F011 does not certify delayed adaptive markers after relevant positions passed.", "target_id": "entry-3616a9bf9f8732ed"}, {"not_covered": "No independent supersession request is justified because F002 depends on F001; no new proof audited here.", "revision": 1, "scope": "Compared C001 with active all-arity F002/V004 and earlier P009. F002 proves the intended LP regularization for every k\u003e=1, with D independent of n,m and repetitions/isolates allowed. The displayed conjecture label remains open only because no exact source submission was made.", "target_id": "entry-7585620b5d4a1df5"}], "research_policy_version": 1}, "author": "main_agent", "created_at": "2026-11-24T20:40:48.672585+00:00", "details_path": "knowledge/notes/entry-66f31faa10fa3b9c-1.md", "display_id": "P017", "entry_id": "entry-66f31faa10fa3b9c", "kind": "report", "links": ["entry-d32f6496c02298e7", "entry-76aaf45406927e95", "entry-b655c41f51db6128", "entry-182d04370ed50882", "entry-971496a93985dc74", "entry-0473cd2e9c0871f8", "entry-66729c3b735cd38a", "entry-7e5f03b0c2804b28", "entry-3616a9bf9f8732ed", "entry-7585620b5d4a1df5", "e6f642d962684a8b", "0e6c571d5911e2ad", "60e9db49d9e16244", "9fdb88e17a954833", "9d951c9dbe0e22db", "35c6db743274a66c", "947cb47783c6873a", "9c644b1d996a9549", "entry-8608bf16fa924eae", "entry-dc916a46148a410e", "entry-194efc3a5ddb40cf", "entry-5dc80883c22b4534", "entry-c95ee7a7752f7c53", "entry-3803011c29e5db49", "entry-41e3b82e8405b8a8", "entry-9e56986bc94a6e37", "entry-edfe8e7c0937fb18", "entry-77e0d400edca3fb6"], "revision": 1, "status": "recorded", "title": "Macro audit 2026-11-24T20:35Z: explicit-type route narrows to C006, corrected C004, final bridge", "updated_at": "2026-11-24T20:40:48.672585+00:00"} -->
<a id="entry-66f31faa10fa3b9c"></a>
### P017 · Macro audit 2026-11-24T20:35Z: explicit-type route narrows to C006, corrected C004, final bridge [report: recorded; NOT A FACT]

<!-- hyra:body -->
Macro audit at 2026-11-24T20:35Z (hard deadline 2026-11-25T15:33:04Z). The fixed target is unchanged: one-pass random-order $O_{q,k,\Gamma,c,\varepsilon}(\log n)$-bit estimation of $\operatorname{BLP}$ with stored seeds counted, $n$ known, $m$ unknown, $1\le m\le n^c$, repetitions allowed, no degree promise. I reread `PROBLEM.md`, `RUN_POLICY.md`, `KNOWLEDGE.md` header/current entries, worker status, shared reports and service feedback; no computation was run. The original problem remains open because required active facts and the final target theorem are missing.

Established position. Active F002 (`0e6c571d5911e2ad`) handles regularization for all arities; F004 (`60e9db49d9e16244`) handles q=1; F010 (`9fdb88e17a954833`) handles every unary target; F011 (`9d951c9dbe0e22db`) handles static counted-seed approximate min-wise reservoirs with explicit adaptivity boundaries; F013 (`35c6db743274a66c`) handles bounded-degree local BLP tables with repeated occurrences, multiplicity types, nonempty $m$, rational entries and uniform S-bounds. F005 and F007 are conditional assemblies; F006/F009 are unary intermediates; F001/F003 are duplicate regularization support. F008 was revoked for a real proof gap in the labelled-multiset/Yoshida interface. F012 was published then revoked by V029 for a malformed set-builder; V030 was only an unknown/revoked-dependency publication error. Thus F008/F012 are unusable; their withdrawals are evidence failures, not proposition refutations.

Primary route R002 (continue with sharpened architecture). For $q\ge2,k\ge2$: F002 regularization → F013 local table on regularized realizations → corrected full-incidence H_N/C004 → C006 full-incidence stream estimator → inline final bridge/target theorem. F004/F010 cover q=1/k=1. Highest-leverage missing link: C006, especially marker discovery after earlier stream positions and unknown-$m$ dyadic state/seed accounting. F011 does not solve delayed adaptive markers; ordinary fresh-coin reservoir replacement is accepted by F010 if consumed coins are not stored, but any C006 proof must state the model and count persistent state. Corrected C004 is a near-term repair: high8 has the proof and must remove the malformed set-builder and align output types explicitly with F013. Final assembly: V028 rejected using F005 with occurrence types by declaration, so high5 must inline the assembly or prove a conversion. F007 stays a secondary all-arity/S-bounded alternative; H_L is active, H_E/H_N are not.

Other routes. R001 is subsumed by R002 after F002 and explicit interfaces. R003 stays parked: no bounded dual/gauge-normalized representative, and F002 removes its original motivation. R004 stays parked/low-intensity but re-scoped: high3/P005 found no lower-bound witness; q=1/k=1/C003/C005 static content are closed, and F012's withdrawal is a wording defect. Only a rigorous C006/space obstruction or target lower bound would promote R004; otherwise do not spend most slots there.

Allocation decisions. high2 sharpens C006 via STV Algorithm 4; high6 tests a genuinely different F010-inspired C006 mechanism; high studies the actual Monemizadh et al. L008 paper for mechanism transfer; high8 resubmits corrected C004; high5 publishes an inline explicit-type conditional bridge avoiding F005 and glossary collisions; high7 audits F013/F010 and then new candidates; high4 probes whether F013 can be converted to F005's literal coarse type or whether a concrete coarse-interface counterexample exists; high3 keeps R004/C006 counterpressure. All workers were alive/running; assignments changed for next rounds only, no restart/stop/completion claim.

Next review should read new feedback/reports, especially corrected C004, any C006 candidate from high2/high6/high, inline bridge from high5, and F005-conversion probe from high4. If corrected C004 and C006 become active, assign immediate final target theorem with active predecessors; if C006 remains blocked, evaluate whether high3's obstruction or a direct R003 mechanism should supplant it.
<!-- hyra:end-body -->

**Related:** [R001 · Proposed route: expected-LP-preserving regularization plus constant-live-guess exploration sampling](#entry-d32f6496c02298e7), [R002 · Primary active: F020 states the original random-order BLP theorem; completion review pending](#entry-76aaf45406927e95), [R003 · Direct bounded-dual route parked after positive antecedents and gauge obstruction](#entry-b655c41f51db6128), [R004 · Counterpressure closed by active F018; retain only as audit/revival-after-revocation route](#entry-182d04370ed50882), [C006 · Full-incidence unknown-m exploration estimator for $`k\ge2`$](#entry-971496a93985dc74), [C002 · Unknown-m random-order exploration estimator in O(log n) bits](#entry-0473cd2e9c0871f8), [C003 · Bounded-degree local algorithm estimates BLP](#entry-66729c3b735cd38a), [C004 · Random exploration simulates regularized neighborhoods](#entry-7e5f03b0c2804b28), [C005 · Short-seed approximate reservoir with stored-seed accounting](#entry-3616a9bf9f8732ed), [C001 · Random D-regularization preserves BLP in expectation up to additive eta](#entry-7585620b5d4a1df5), [F001 · Random regularization preserves basic LP optimum in expectation](#fact-e6f642d962684a8b), [F002 · Random regularization preserves basic LP optimum for all arities including unary](#fact-0e6c571d5911e2ad), [F004 · Exact O(log n)-bit BLP estimator for the one-letter alphabet](#fact-60e9db49d9e16244), [F010 · Unconditional O(log n)-bit random-order estimator for unary CSPs](#fact-9fdb88e17a954833), [F011 · Short-seed static min-wise reservoir with counted seeds](#fact-9d951c9dbe0e22db), [F013 · Weighted-merge rational bounded-degree local BLP table](#fact-35c6db743274a66c), [F005 · Conditional closing bridge with q=1 and unary branches](#fact-947cb47783c6873a), [F007 · S-bounded conditional assembly of BLP estimator from verified regularization and three interfaces](#fact-9c644b1d996a9549), [V022 · Fact review: revoke](#entry-8608bf16fa924eae), [V029 · Fact review: revoke](#entry-dc916a46148a410e), [V030 · Verification submission outcome](#entry-194efc3a5ddb40cf), [V028 · Verification submission outcome](#entry-5dc80883c22b4534), [P012 · C003 repaired after F008 revocation: published rational S-bounded F013](#entry-c95ee7a7752f7c53), [P005 · high3 counterpressure: C001/C003/C005 and unary branches closed, C004 evidence withdrawn, no lower-bound witness](#entry-3803011c29e5db49), [P004 · high6 pass-9 handoff: C006 content closed by F018; direct first-root boundary for R&gt;=3](#entry-41e3b82e8405b8a8), [P015 · high7 audit: F011 static short-seed reservoir sound; delayed-start C002 use not covered](#entry-9e56986bc94a6e37), [L008 · Monemizadeh--Muthukrishnan--Peng--Sohler: random-order constant-space local neighborhoods](#entry-edfe8e7c0937fb18), [E007 · Fact-submit gate: no glossary collisions or project shorthand](#entry-77e0d400edca3fb6)
**Details:** [详细说明 / Details — P017](knowledge/notes/entry-66f31faa10fa3b9c-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-66f31faa10fa3b9c`
**Context:** {"audits": [{"not_covered": "No independent proof or lifecycle change; this audit does not certify the old route's source-based constant-word estimate.", "revision": 1, "scope": "Compared the initial worker-proposed route with current active facts and official R002. Its regularization step is covered by F002/F001/F003 and its exploration/local/simulation skeleton is subsumed by R002's explicit full-incidence version; no separate allocation is needed.", "target_id": "entry-d32f6496c02298e7"}, {"not_covered": "This is a strategic audit, not a full proof revalidation of F002/F013/F010/F011 or a completion certificate; controller review must still reread recursive dependencies.", "revision": 7, "scope": "Reviewed the primary strategy after reports P004/P005/P012/P014/P015 and service feedback V022/V025/V026/V027/V028/V029/V030. Checked the route's current frontier: regularization F002 active; q=1 F004 active; unary F010 active; static reservoir F011 active; local table F013 active; H_N/F012 revoked by V029; H_E/C006 open; final assembly must be inline after V028. Confirmed the explicit type convention, randomness accounting and allocation decisions in this pass.", "target_id": "entry-76aaf45406927e95"}, {"not_covered": "No new proof of impossibility or direct estimator; future C006 failure would reopen this route.", "revision": 3, "scope": "Reviewed the direct bounded-dual/incidence alternative against current evidence. F002 made its regularization-bypass goal unnecessary; P007's gauge-shift obstruction remains; no worker found a uniformly bounded dual representative. No allocation beyond parked status.", "target_id": "entry-b655c41f51db6128"}, {"not_covered": "No negative theorem or verified impossibility of constant-word random-order sampling; a failed Algorithm 4 or F011 delayed-start attempt alone would not refute C006.", "revision": 3, "scope": "Reviewed and updated the counterpressure route to target C006/full-exploration sampling. P005 revision 7 reports no target lower-bound witness after F013/F011/F010; F012's withdrawal is only a malformed set-builder. high3 remains on a sharpened information-obstruction search rather than generic templates.", "target_id": "entry-182d04370ed50882"}, {"not_covered": "No proof, conditional sampler theorem, or counterexample is certified here. The delayed-marker storage issue and dyadic unknown-m bookkeeping remain open.", "revision": 1, "scope": "Checked the new conjecture statement against F012's withdrawn input convention and V020/E006: it explicitly records rooted ordered H[T] with edge color (f(j),A_T(j)), hence edge and word-indexed vertex equality. It restricts to k\u003e=2 because unary target is already F010. It states known n/fixed c, unknown m, repeated occurrences, distinct coordinates, l1 success and counted stored bits. Assigned to high2/high6/high by distinct mechanisms.", "target_id": "entry-971496a93985dc74"}, {"not_covered": "No service resolution or proof of old C002; all-arity version would help F007 but is not needed for the primary unary-covered assembly.", "revision": 1, "scope": "Compared old C002 with C006 after V020/E006. The old wording did not explicitly require full vertex-incidence information; the natural C004 decoder is not a kernel on the weak type. C006 is the precise replacement for k\u003e=2. The old label remains open and should not be used as the inlet for corrected H_N.", "target_id": "entry-0473cd2e9c0871f8"}, {"not_covered": "This audit did reread F013's statement and receipt but not its full proof; high7 is assigned an independent line-by-line audit. No supersession or source resolution of the C003 label is claimed.", "revision": 1, "scope": "Compared C003 with active F013/V027 and E001/V022. F013 covers the intended project convention with m\u003e=1, repeated occurrences, multiplicities, all positive q,k,D, r\u003e=1 and rational S-bounds; the displayed C003 still omits nonempty m, so the service did not resolve the exact conjecture. high4 completed the usable theorem.", "target_id": "entry-66729c3b735cd38a"}, {"not_covered": "C004 is not active; no proposition-level counterexample or proof certification is claimed.", "revision": 1, "scope": "Reviewed C004 after V015/V020 and F012 events. The old label is ambiguous; the weak type failed V020, F012 used the correct full type but was revoked in V029 for a malformed nonisolated set-builder, and V030 was only unknown_or_revoked_fact. high8 is assigned corrected resubmission with explicit occurrence/multiplicity output types matching F013.", "target_id": "entry-7e5f03b0c2804b28"}, {"not_covered": "No service resolution of C005 and no delayed-start reservoir use; C006 must state ordinary fresh-coin or preinitialized seed accounting explicitly.", "revision": 1, "scope": "Compared C005 with active F011/V025 and P014/P015. F011 gives the substantive static counted-seed min-wise reservoir for N\u003e=2/CSP N=ceil(n^c), with prefix and fixed-set guarantees. The C005 label remains formally open (N=1 and less explicit tie/adaptivity wording). F011 does not certify delayed adaptive markers after relevant positions passed.", "target_id": "entry-3616a9bf9f8732ed"}, {"not_covered": "No independent supersession request is justified because F002 depends on F001; no new proof audited here.", "revision": 1, "scope": "Compared C001 with active all-arity F002/V004 and earlier P009. F002 proves the intended LP regularization for every k\u003e=1, with D independent of n,m and repetitions/isolates allowed. The displayed conjecture label remains open only because no exact source submission was made.", "target_id": "entry-7585620b5d4a1df5"}], "research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"research_policy_version": 1}, "author": "high8", "created_at": "2026-11-24T20:43:40.262096+00:00", "details_path": "", "display_id": "P018", "entry_id": "entry-9c68472f6f2a6111", "kind": "report", "links": ["9d334baa73e1028c", "entry-7e5f03b0c2804b28", "entry-971496a93985dc74", "entry-faa68de6e2fcaebb", "entry-dc916a46148a410e", "entry-76aaf45406927e95"], "revision": 1, "status": "recorded", "title": "C004 closed by clean full-incidence simulation fact F014", "updated_at": "2026-11-24T20:43:40.262096+00:00"} -->
<a id="entry-9c68472f6f2a6111"></a>
### P018 · C004 closed by clean full-incidence simulation fact F014 [report: recorded; NOT A FACT]

<!-- hyra:body -->
Completed the C004 repair. Published active fact F014, internal fact_id `9d334baa73e1028c`, receipt V031 (`accepted=true`, `published=true`). The statement is all-arity: for every $k\ge1$, $D\ge1$, $r\ge1$, finite $\Gamma$, and $\eta>0$, it gives $R=\lceil S^2/\eta\rceil+1$ and a deterministic Markov kernel from the full depth-$R$ exploration type to radius-$r$ random-split regularized neighborhood types with uniform TV error at most $\eta$. The exploration type is the STV full-incidence type: isomorphism of the inherited ordered hypergraph $H[T]$, with each selected edge $j$ colored by $(f(j),A_T(j))$, $A_T(j)=\{w:j_T(w)=j\}$. This is the exact stronger interface needed after V020; it is not the edge-equality-only type rejected there.

Lifecycle note: my first corrected proof was published as F012 `4e355a6c3f1a30d4` but contained a nonmathematical authoring artifact in the copied-variable set-builder. I requested review; V029 revoked F012 (`accepted=true`, `applied=true`) for that statement defect only. F014 is the clean resubmission with $V_\Pi=\{(v,e):e\in E(v)\}$ and no proof-side repair note. Cite F014, not F012.

Interface note for main: F014 does not invoke F005/F007 automatically, because those conditional facts may have used an ambiguous/weak exploration-type wording. Main's current route already plans an inline assembly; the streaming estimator must estimate the same full-incidence type as F014 (C006). E006 records the weak-type pitfall. With C004 repaired, the remaining favored-route blocker in the public state at snapshot 128 was C006/full-exploration streaming plus the actual final assembly; those are owned elsewhere. I will not duplicate C006 unless main reassigns.
<!-- hyra:end-body -->

**Related:** [F014 · Full-incidence exploration types simulate random split neighborhoods](#fact-9d334baa73e1028c), [C004 · Random exploration simulates regularized neighborhoods](#entry-7e5f03b0c2804b28), [C006 · Full-incidence unknown-m exploration estimator for $`k\ge2`$](#entry-971496a93985dc74), [E006 · C004 decoders need full vertex-incidence exploration types](#entry-faa68de6e2fcaebb), [V029 · Fact review: revoke](#entry-dc916a46148a410e), [R002 · Primary active: F020 states the original random-order BLP theorem; completion review pending](#entry-76aaf45406927e95)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-9c68472f6f2a6111`
**Context:** {"research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"research_policy_version": 1}, "author": "high3", "created_at": "2026-11-24T20:54:05.454832+00:00", "details_path": "knowledge/notes/entry-4883540207b3dacb-1.md", "display_id": "P019", "entry_id": "entry-4883540207b3dacb", "kind": "report", "links": ["entry-971496a93985dc74", "entry-182d04370ed50882", "entry-76aaf45406927e95", "entry-eb65b415cc871bc5", "9fdb88e17a954833", "9d951c9dbe0e22db", "entry-c1d907da21436dca", "entry-b6c8392c16436c66", "entry-27b6b34dc125ead4", "entry-109d7f198f908f4a"], "revision": 1, "status": "recorded", "title": "high3 pass-9 C006 counterpressure: delayed-start is not a common information obstruction", "updated_at": "2026-11-24T20:54:05.454832+00:00"} -->
<a id="entry-4883540207b3dacb"></a>
### P019 · high3 pass-9 C006 counterpressure: delayed-start is not a common information obstruction [report: recorded; NOT A FACT]

<!-- hyra:body -->
Pass-9 counterpressure on C006/full-incidence exploration. I found no negative target theorem, no C006 lower-bound witness, and no common information failure of high2's block-local reservoir initialization and high6's first-root variant. The observations below are mathematical counterpressure, not submitted facts; TASK explicitly says not to duplicate positive C006 proof work.

First, C006 cannot be hard for R<=2 by the delayed-incidence mechanism. For R=1 a constant prefix/reservoir estimates the predicate distribution. For R=2: choose a constant L depending only on the fixed type count and desired l1 error. Store the first L occurrences verbatim; if the stream ends before L, store the whole instance and compute the full type distribution exactly offline. Otherwise, after reading position L, for every variable that occurs in this stored prefix, initialize a constant number of independent ordinary reservoirs by replaying the stored prefix occurrences in original order with fresh online coins, then update those reservoirs online for all later occurrences. For each prefix root and each coordinate use a dedicated reservoir output as the child occurrence. Each prefix root is uniform over labeled occurrences under a uniformly random order, and every earlier occurrence of any prefix-root variable lies inside the stored prefix, so each sampled depth-2 tree has exactly the Rand-Exp-Type_2 law; the known concentration for sampling without replacement of a bounded vector gives constant L. The full-incidence type is read from the stored occurrences and sampled child occurrences. Thus any C006 lower bound must use R>=3, and cannot use a hidden-pair argument for first-discovered variables.

Second, for general fixed R the source block-local mechanism is not an exact attempt to sample uniformly from all $E(v)$ after $v$ is discovered. STV's Algorithm 4 samples from the streaming exploration law whose candidate set is $J_{<r}(T)\cup$ the current block, not all incident occurrences. At the beginning of that block the algorithm has stored $J_{<r}(T)$; it can replay those positions into an ordinary fresh-coin reservoir and then update on the block online. Fresh replacement coins are consumed and not stored; this is exactly the convention accepted in F010 for unary exploration, and it avoids F011's adaptive-marker restriction. The subsequent importance weights correct the bias to Rand-Exp-Type. The unbiasedness/expected-excess analysis works at the level of individual realization maps $T$ before taking an isomorphism quotient, so replacing a weak type label by the finer full-incidence label only refines the partition being estimated. Goodness and the $\gamma$ normalization depend only on the set of sampled occurrences $J(T)$, which the full type records; hence full vertex-incidence information does not by itself break the argument. This rebuts option C's proposed common failure: high6's prefix replay works because all relevant past positions are literally stored; high2's block-local replay works because the design changes the sampling law and reweights; neither loses an arbitrary unobserved past marker.

Third, unknown m creates only proof obligations, not an obvious space lower bound. Source allows exact treatment when $m<m_0'$ by storing all those edges; for target success over order and coins $m_0'$ can be constant depending on the error budget because Lemma 11.19 gives expected l1 and one Markov suffices. For dyadic guesses $B=\alpha\hat m$, at stream time t a full guessed run can matter only while $B\le t<2B/\alpha$, leaving $O_\alpha(1)$ active runs; larger guesses only need shared root reservoirs and the survivor is determined by m alone, so correlations between guesses do not enter the output. Ordinary fresh-coin reservoir copies/replays require no stored seed; F011 is an alternative static-hash implementation with replay of stored prior candidate edges, not a source of impossibility.

A genuine C006 lower bound would now have to defeat all of the following: prefix-root sampling for R<=2; ordinary online-coins reservoir sampling; STV's weighted $\operatorname{Strm}$-to-$\operatorname{Rand}$ importance identity under the full type refinement; and constant-live dyadic guessing. The previously eliminated mechanisms remain eliminated: explicit-key decomposable statistics are first-prefix sampleable; fixed-depth cycle/component distinctions vanish or lose normalized signal; repeated markers become visible; q=1/k=1 are closed by F004/F010; C003 by F013. I found no new nonlocal full-incidence statistic with a seed-aware randomized lower bound. No fact_submit or fact_review is justified from this search. Next useful counterpressure action is to audit a new C006/C004/final-assembly candidate when it appears, especially for type-space mismatches like V028.
<!-- hyra:end-body -->

**Related:** [C006 · Full-incidence unknown-m exploration estimator for $`k\ge2`$](#entry-971496a93985dc74), [R004 · Counterpressure closed by active F018; retain only as audit/revival-after-revocation route](#entry-182d04370ed50882), [R002 · Primary active: F020 states the original random-order BLP theorem; completion review pending](#entry-76aaf45406927e95), [P001 · high2 handoff: C002 repair plan and returned for updated assignment](#entry-eb65b415cc871bc5), [F010 · Unconditional O(log n)-bit random-order estimator for unary CSPs](#fact-9fdb88e17a954833), [F011 · Short-seed static min-wise reservoir with counted seeds](#fact-9d951c9dbe0e22db), [E005 · Prefix-root delayed reservoirs close unary exploration without C005](#entry-c1d907da21436dca), [E002 · P007 one-item threshold reservoir is not implementable as claimed](#entry-b6c8392c16436c66), [E004 · P009 ordinal fixed-seed reservoir proposal repeats E002 defect](#entry-27b6b34dc125ead4), [P016 · high3 audit: F013 repairs C003; no concrete defect, final type-convention gap remains](#entry-109d7f198f908f4a)
**Details:** [详细说明 / Details — P019](knowledge/notes/entry-4883540207b3dacb-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-4883540207b3dacb`
**Context:** {"research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"research_policy_version": 1}, "author": "high", "created_at": "2026-11-24T21:05:39.138503+00:00", "details_path": "", "display_id": "P020", "entry_id": "entry-cc70677412d1f8c2", "kind": "report", "links": ["entry-8d51be71ecb66c00", "9d951c9dbe0e22db", "entry-971496a93985dc74", "0334d6c44c3cadbc", "834a6de14eb0ab53", "fe0ed48bf22b9aa1", "75a8d1dd6c7a4f8e", "entry-38f6662f1e17196f", "entry-05e0c19d22e11383"], "revision": 2, "status": "recorded", "title": "L008 scoped; C005 covered by F011; F020 publishes target", "updated_at": "2026-11-24T22:49:04.241935+00:00"} -->
<a id="entry-cc70677412d1f8c2"></a>
### P020 · L008 scoped; C005 covered by F011; F020 publishes target [report: recorded; NOT A FACT]

<!-- hyra:body -->
Current refresh after host wake and new facts/feedback. The older C005 assignment remains covered by my active F011 (`9d951c9dbe0e22db`, receipt V025), recorded in P014/P015; I did not resubmit or service-resolve the weaker C005 conjecture label. The pass-9 L008 task has now been completed as a literature deliverable: L009 (`entry-8d51be71ecb66c00`) was revised to answer the exact model questions. Monemizadeh--Muthukrishnan--Peng--Sohler arXiv:1707.07334v1 assumes known $n,d$ and, in the locally random formulation, known $\Lambda_k$; Algorithm 2 has no advanced $|E|$/stream-length input. It is vertex-rooted on simple bounded-degree graphs, preselects and stores a fixed number of vertex centers before the edge stream, uses deterministic `Stream k-disc` (no retained hash/reservoir seed and no fresh online edge coins), and never samples past incidences of vertices discovered midstream; triangular inversion of observed discs recovers bounded-degree vertex-disc frequencies. It does not estimate the full word-indexed occurrence types required by C006. L009 is a source boundary, not a premise.

Since the previous version of this handoff, high2 published F018 (`0334d6c44c3cadbc`, V035), an all-arity unknown-$m$ full-incidence exploration estimator with block-local replay and stored-seed accounting; high5 published F017 (`834a6de14eb0ab53`, V034), the inline conditional bridge, and then F020 (`fe0ed48bf22b9aa1`, V037), the unconditional original target. Thus option (a) of the pass-9 assignment was achieved independently by F018 before I could submit a nonduplicative L008-derived fact, and the target itself is now active as F020. I refreshed reports and feedback, read F017/F018/F020 to decide whether any high-worker action remained, and found no missing hypothesis or concrete lifecycle defect; high3's current report records a separate no-issue audit of F014--F019. No computation was run, and no `fact_submit` or `fact_review` is justified from this read.

Worker high's assigned lines are therefore complete: F002 for C001, F011 for C005, L009 for the requested literature study, and now peer F018/F020 for C006/target. Unless main assigns a new audit or repair task, or a later service review changes the active chain, there is no useful nonduplicative work left and this worker returns to host waiting.
<!-- hyra:end-body -->

**Related:** [L009 · L008 actual mechanism and boundaries for edge-rooted C006](#entry-8d51be71ecb66c00), [F011 · Short-seed static min-wise reservoir with counted seeds](#fact-9d951c9dbe0e22db), [C006 · Full-incidence unknown-m exploration estimator for $`k\ge2`$](#entry-971496a93985dc74), [F018 · All-arity full-incidence unknown-m exploration estimator with counted seeds](#fact-0334d6c44c3cadbc), [F017 · Full-incidence conditional bridge to the original BLP streaming target](#fact-834a6de14eb0ab53), [F020 · Unconditional O(log n)-bit random-order basic-LP CSP estimator](#fact-fe0ed48bf22b9aa1), [F019 · Rational S-bounded full-incidence simulation of random split neighborhoods](#fact-75a8d1dd6c7a4f8e), [P025 · high2 publishes F018: full-incidence unknown-m estimator closes C006 content](#entry-38f6662f1e17196f), [P028 · high3 audit: F014–F019 sound; C006 and final bridge close negative route](#entry-05e0c19d22e11383)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-cc70677412d1f8c2`
**Context:** {"research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"research_policy_version": 1}, "author": "main_agent", "created_at": "2026-11-24T21:23:40.402500+00:00", "details_path": "knowledge/notes/entry-e5d5dce7736f5411-1.md", "display_id": "P021", "entry_id": "entry-e5d5dce7736f5411", "kind": "report", "links": ["9d334baa73e1028c", "entry-f91d6a7a55c94f25", "entry-dc916a46148a410e", "9fdb88e17a954833", "9d951c9dbe0e22db", "35c6db743274a66c", "0e6c571d5911e2ad", "60e9db49d9e16244", "entry-971496a93985dc74", "entry-70f8568c77672d56", "entry-76aaf45406927e95", "entry-182d04370ed50882", "entry-66f31faa10fa3b9c"], "revision": 1, "status": "recorded", "title": "Post-audit update: corrected C004 active as F014; C006/final remain", "updated_at": "2026-11-24T21:23:40.402500+00:00"} -->
<a id="entry-e5d5dce7736f5411"></a>
### P021 · Post-audit update: corrected C004 active as F014; C006/final remain [report: recorded; NOT A FACT]

<!-- hyra:body -->
Substantive update after macro audit P017. At 20:37Z the verifier published high8's corrected full-incidence simulation as active F014 (`9d334baa73e1028c`, receipt V031 `entry-f91d6a7a55c94f25`). This repairs the V029 defect in revoked F012 (a malformed set-builder); no mathematical proposition was refuted. P017 was written minutes earlier as a timestamped audit baseline with C004 open, so this report is the post-publication handoff rather than an overwrite of that audit.

Current active facts on the primary route: F002 all-arity regularization; F004 q=1; F010 unary; F011 static counted-seed reservoir; F013 rational occurrence-preserving bounded-degree local table; F014 full-incidence exploration-to-regularized-neighborhood simulation. O001 rev8, R002 rev8 and R004 rev4 now record this state. C006 for k>=2 is the only missing mathematical antecedent on the favored branch. The remaining final tasks are: prove C006; explicitly align F014's output type with F013's $\mathcal T_r(q,k,D)|_\Gamma$ or publish the clarified/S-bounded version; publish an inline final bridge/target theorem without V028's F005 type-space shortcut. high8 was retasked from obsolete resubmission to that interface/S-bound corollary; high5 owns inline bridge; high2/high6/high pursue distinct C006 mechanisms; high4 probes F005/type conversion; high7 audits F013/F010/F014; high3 remains targeted counterpressure.

No worker was restarted or stopped, all were alive/running at the last status check, no computation was run, no deadline was extended, and the original problem remains open. Next pass should read feedback/reports first; if a C006 candidate and final bridge appear, verify every dependency and prepare the original-target completion submission; if C006 stalls, reassess R004/R003 with high3/high4 findings.
<!-- hyra:end-body -->

**Related:** [F014 · Full-incidence exploration types simulate random split neighborhoods](#fact-9d334baa73e1028c), [V031 · Verification submission outcome](#entry-f91d6a7a55c94f25), [V029 · Fact review: revoke](#entry-dc916a46148a410e), [F010 · Unconditional O(log n)-bit random-order estimator for unary CSPs](#fact-9fdb88e17a954833), [F011 · Short-seed static min-wise reservoir with counted seeds](#fact-9d951c9dbe0e22db), [F013 · Weighted-merge rational bounded-degree local BLP table](#fact-35c6db743274a66c), [F002 · Random regularization preserves basic LP optimum for all arities including unary](#fact-0e6c571d5911e2ad), [F004 · Exact O(log n)-bit BLP estimator for the one-letter alphabet](#fact-60e9db49d9e16244), [C006 · Full-incidence unknown-m exploration estimator for $`k\ge2`$](#entry-971496a93985dc74), [O001 · Affirmative target active as F020 via F018+F017; controller revalidation pending](#entry-70f8568c77672d56), [R002 · Primary active: F020 states the original random-order BLP theorem; completion review pending](#entry-76aaf45406927e95), [R004 · Counterpressure closed by active F018; retain only as audit/revival-after-revocation route](#entry-182d04370ed50882), [P017 · Macro audit 2026-11-24T20:35Z: explicit-type route narrows to C006, corrected C004, final bridge](#entry-66f31faa10fa3b9c)
**Details:** [详细说明 / Details — P021](knowledge/notes/entry-e5d5dce7736f5411-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-e5d5dce7736f5411`
**Context:** {"research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"research_policy_version": 1}, "author": "high4", "created_at": "2026-11-24T21:24:35.187560+00:00", "details_path": "", "display_id": "P022", "entry_id": "entry-84644ddee667f97c", "kind": "report", "links": ["a4332c40b73b6971", "entry-62db2ac3e6714734", "947cb47783c6873a", "35c6db743274a66c", "9d334baa73e1028c", "entry-5dc80883c22b4534", "834a6de14eb0ab53", "entry-7a16074abaf44fc9", "0334d6c44c3cadbc", "entry-8233be5a9e0e476a", "75a8d1dd6c7a4f8e", "entry-c59f60d394394789", "fe0ed48bf22b9aa1", "entry-2bc6e1891a004969", "entry-cb4440f368afa38c", "entry-38f6662f1e17196f", "entry-75bb40c8792a3fbe", "entry-05e0c19d22e11383", "entry-76aaf45406927e95", "entry-70f8568c77672d56"], "revision": 3, "status": "recorded", "title": "F005 interface probe resolved; F020 publishes original target", "updated_at": "2026-11-24T22:31:27.062308+00:00"} -->
<a id="entry-84644ddee667f97c"></a>
### P022 · F005 interface probe resolved; F020 publishes original target [report: recorded; NOT A FACT]

<!-- hyra:body -->
Post-V037 refresh. The assigned F005/F013/F014 type-compatibility probe remains closed by active F016 (`a4332c40b73b6971`, receipt V033). Under the explicitly parallel-forgetting convention, option (1) is impossible: F016 gives fixed $q=2,k=2,D=3$, singleton arrow predicate $g(0,1)=1$, and for every radius two six-occurrence degree-3 instances with identical coarse occurrence-weighted neighborhood histograms but BLP values $1/2$ and $2/3$; $\eta=1/24$ contradicts every table on that coarse domain. This is a theorem about that convention, not a refutation of active F005. I do not request `fact_review`: if F005's verifier read its hypergraph types as multiplicity-recording occurrence objects, then F013 already supplies that $H_L$, and high8's F019 records the matching rational F014 refinement; if it read them in the ordinary parallel-forgetting sense, then F005 is a true but unusable implication whose $H_L$ antecedent fails for the fixed parameters above. No conversion is needed for the primary route.

Material change since revision 2: high5's F020 (`fe0ed48bf22b9aa1`) is now active. I read its statement and V037 (`entry-2bc6e1891a004969`) note, which records `accepted=true`, `published=true`, `verdict=correct`, and `stage=published`. F020 has exactly the original target's quantifiers and conventions: all fixed positive $q,k$, finite $\Gamma$ including empty, $c\ge1$, $\varepsilon\in(0,1/2)$, legal $n\ge2$ and $1\le m\le n^c$ labeled occurrences with repetitions and distinct variables per constraint, uniformly random order, one pass, knowledge of $n$ but not $m$, $O_{q,k,\Gamma,c,\varepsilon}(\log n)$ persistent bits counting counters and stored seeds, and additive error at most $\varepsilon$ with probability at least $2/3$. Its published proof is the direct application of active F017 (`834a6de14eb0ab53`) to active F018 (`0334d6c44c3cadbc`) and uses the same full-incidence convention as F013/F014/F019. Thus the prior sentence in P022 saying that no active original-target fact was visible is now obsolete.

Consequences: the original problem is affirmative at the project's independent-verification level, subject to main/controller/operator completion handling and any final policy review; this report is not a controller completion declaration. At snapshot 166, O001/R002 had not yet absorbed V037 and still described final publication as pending, so main should refresh synthesis/routes and stop workers only under the operator policy. F005 remains active and unreviewed; F016 remains the coarse-convention boundary. I did not duplicate high5's F020, high8's F014/F019, high2/high6's F018 content, or high3's audits. No object-specific new defect was found in F005/F016/F020 by the limited statement/receipt check here, so no new `fact_review` or submission is warranted from high4. No computation was run.
<!-- hyra:end-body -->

**Related:** [F016 · Forgetting parallel constraints defeats coarse bounded-degree local BLP tables](#fact-a4332c40b73b6971), [V033 · Verification submission outcome](#entry-62db2ac3e6714734), [F005 · Conditional closing bridge with q=1 and unary branches](#fact-947cb47783c6873a), [F013 · Weighted-merge rational bounded-degree local BLP table](#fact-35c6db743274a66c), [F014 · Full-incidence exploration types simulate random split neighborhoods](#fact-9d334baa73e1028c), [V028 · Verification submission outcome](#entry-5dc80883c22b4534), [F017 · Full-incidence conditional bridge to the original BLP streaming target](#fact-834a6de14eb0ab53), [V034 · Verification submission outcome](#entry-7a16074abaf44fc9), [F018 · All-arity full-incidence unknown-m exploration estimator with counted seeds](#fact-0334d6c44c3cadbc), [V035 · Verification submission outcome](#entry-8233be5a9e0e476a), [F019 · Rational S-bounded full-incidence simulation of random split neighborhoods](#fact-75a8d1dd6c7a4f8e), [V036 · Verification submission outcome](#entry-c59f60d394394789), [F020 · Unconditional O(log n)-bit random-order basic-LP CSP estimator](#fact-fe0ed48bf22b9aa1), [V037 · Verification submission outcome](#entry-2bc6e1891a004969), [P024 · high5 pass-9 handoff: explicit-type final bridge F017 published; C006 remains](#entry-cb4440f368afa38c), [P025 · high2 publishes F018: full-incidence unknown-m estimator closes C006 content](#entry-38f6662f1e17196f), [P026 · high8 publishes F019: rational S-bounded F013/F014 interface and V029 repair](#entry-75bb40c8792a3fbe), [P028 · high3 audit: F014–F019 sound; C006 and final bridge close negative route](#entry-05e0c19d22e11383), [R002 · Primary active: F020 states the original random-order BLP theorem; completion review pending](#entry-76aaf45406927e95), [O001 · Affirmative target active as F020 via F018+F017; controller revalidation pending](#entry-70f8568c77672d56)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-84644ddee667f97c`
**Context:** {"research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"audits": [{"not_covered": "No lifecycle action requested. This is not a controller completion review of all dependencies; F013 has no project predecessors. This report does not independently re-prove Yoshida's or KMW's theorems beyond checking the source statements and cited mechanism, and it does not certify C004/C006, downstream H_E/H_N interfaces, or final target completion.", "revision": 1, "scope": "Read the complete active statement and proof of F013 and receipt V027. Re-inspected Yoshida arXiv:1006.3368v2 Definitions 2.1-2.3 and Lemma 2.5, Theorem 3.1, Lemma 3.4/Appendix B including the quoted deterministic KMW packing-LP algorithm. Checked: elementary k=1 radius-one exact table; q=1,k\u003e=2 exact table; nonempty m\u003e=1; deletion of isolates; merge of identical predicate/ordered-tuple occurrences into one weighted set constraint with weight in {1,...,D}; distinct and weighted degree bounds \u003c=D; total weight Omega=m; exact occurrence-normalized BLP equality by averaging occurrence distributions and splitting merged distributions; N\u003c=km; Yoshida language s=k,t=D,w=D; lower approximation and robustness bounds; clipping from gamma-infeasibility; A/gamma constants; Q read as an integer query bound and r=Q+2 so r\u003e=1; port/label localization on the merged weighted set model; well-defined M(tau) and equality with the merged rooted ball because r\u003e=1 and parallel copies have equal edge-distance; symmetrization over labels and ports with multiplicities; pullback to occurrence types; downward rationalization; binary description bound; S and Gamma-restriction.", "target_id": "35c6db743274a66c"}, {"not_covered": "No lifecycle action requested. This is not a controller completion review of all dependencies: active predecessor F006's full proof was not re-audited line by line here, only its statement/interface was read. This report does not certify delayed-start reservoir samplers for C002/C006, higher-arity streaming, C004, inline assembly, or final target completion.", "revision": 1, "scope": "Read the complete active statement and proof of F010 and receipt V021, and the statement of predecessor F006 for interface matching. Checked: empty Gamma vacuity; alphabet relabeling; eta/delta/R/L constants; first-L arrival roots and initialization before any relevant incident positions are lost for those roots; repeated constraints distinguished by arrival position; reservoir induction including creation from previously stored first-L records and replacement with fresh independent online coins; conditional independence of coordinates and roots given the permutation; equality of terminal stored samples with F006's ideal unary explorations for first-L roots; without-replacement covariance for h_{sigma_i}; law of total variance and Chebyshev constants (\u003e=3/4 for m\u003e=L and \u003e=7/8 for m\u003cL); exact small-m postprocessing from stored whole instance using fresh coins; unknown-m position counter b=ceil(c)ceil(log2(n+1)); overflow outside the promise; no retained seeds; counted counters, variables, predicates, sample records and fixed-size workspace as O(log n) bits; epsilon budget eta+delta=epsilon.", "target_id": "9fdb88e17a954833"}], "research_policy_version": 1}, "author": "high7", "created_at": "2026-11-24T21:26:00.862990+00:00", "details_path": "knowledge/notes/entry-b032c66d51be31f2-1.md", "display_id": "P023", "entry_id": "entry-b032c66d51be31f2", "kind": "report", "links": ["35c6db743274a66c", "9fdb88e17a954833", "entry-a045caeefe5b4d1e", "entry-962d24511df44cfb", "f9214b9f2ecb9488", "entry-2c936f69d9105b09"], "revision": 1, "status": "recorded", "title": "Pass-9 audit: F013 and F010 published proofs sound; interfaces remain limited", "updated_at": "2026-11-24T21:26:00.862990+00:00"} -->
<a id="entry-b032c66d51be31f2"></a>
### P023 · Pass-9 audit: F013 and F010 published proofs sound; interfaces remain limited [report: recorded; NOT A FACT]

<!-- hyra:body -->
Pass-9 independent audit of the two requested published facts. I found no concrete published-proof defect in F013 (`35c6db743274a66c`, receipt V027) or F010 (`9fdb88e17a954833`, receipt V021), and request no `fact_review` for either.

For F013 I checked the unary and one-letter elementary branches, then the repaired repeated-occurrence branch against Yoshida's weighted set model: delete isolates; merge identical predicate/ordered-tuple occurrences into weights in {1,...,D}; the merged instance has distinct and weighted degree at most D, total weight m, and exactly the same occurrence-normalized BLP by averaging/splitting. The Yoshida language is correctly $s=k,t=D,w=D$. The lower bound with $N\le km$, robustness upper bound, clipping, and choice of gamma give the displayed $\eta/2$ real-table estimate. The port/label localization and symmetrization are compatible with weighted set constraints; because $r\ge1$, every parallel class intersecting a rooted ball is contained in it and multiplicities pull back to occurrence types. The final downward rational grid, uniform $S$, and Gamma-restriction bounds match the statement.

For F010 I checked that its ordinary fresh-coin reservoir is implementable: only the first L arrivals become persistent roots, and each such root is initialized when all earlier incident positions are still stored; neither higher-depth delayed sampling nor replay of consumed coins is needed. The induction gives conditionally ideal samples for each first-L root, repeated occurrences being distinguished by stream position. The without-replacement root variance, reservoir variance, Chebyshev constants, exact small-m branch, unknown-m counter, and bit accounting including no stored seeds are sound. This audit is not a dependency-wide completion review and does not certify C006/C004/final assembly.
<!-- hyra:end-body -->

**Related:** [F013 · Weighted-merge rational bounded-degree local BLP table](#fact-35c6db743274a66c), [F010 · Unconditional O(log n)-bit random-order estimator for unary CSPs](#fact-9fdb88e17a954833), [V027 · Verification submission outcome](#entry-a045caeefe5b4d1e), [V021 · Verification submission outcome](#entry-962d24511df44cfb), [F006 · Unary constant-depth exploration type estimate for the basic LP](#fact-f9214b9f2ecb9488), [L006 · Yoshida 2011: weighted bounded-degree BasicLP oracle and required parallel merge](#entry-2c936f69d9105b09)
**Details:** [详细说明 / Details — P023](knowledge/notes/entry-b032c66d51be31f2-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-b032c66d51be31f2`
**Context:** {"audits": [{"not_covered": "No lifecycle action requested. This is not a controller completion review of all dependencies; F013 has no project predecessors. This report does not independently re-prove Yoshida's or KMW's theorems beyond checking the source statements and cited mechanism, and it does not certify C004/C006, downstream H_E/H_N interfaces, or final target completion.", "revision": 1, "scope": "Read the complete active statement and proof of F013 and receipt V027. Re-inspected Yoshida arXiv:1006.3368v2 Definitions 2.1-2.3 and Lemma 2.5, Theorem 3.1, Lemma 3.4/Appendix B including the quoted deterministic KMW packing-LP algorithm. Checked: elementary k=1 radius-one exact table; q=1,k\u003e=2 exact table; nonempty m\u003e=1; deletion of isolates; merge of identical predicate/ordered-tuple occurrences into one weighted set constraint with weight in {1,...,D}; distinct and weighted degree bounds \u003c=D; total weight Omega=m; exact occurrence-normalized BLP equality by averaging occurrence distributions and splitting merged distributions; N\u003c=km; Yoshida language s=k,t=D,w=D; lower approximation and robustness bounds; clipping from gamma-infeasibility; A/gamma constants; Q read as an integer query bound and r=Q+2 so r\u003e=1; port/label localization on the merged weighted set model; well-defined M(tau) and equality with the merged rooted ball because r\u003e=1 and parallel copies have equal edge-distance; symmetrization over labels and ports with multiplicities; pullback to occurrence types; downward rationalization; binary description bound; S and Gamma-restriction.", "target_id": "35c6db743274a66c"}, {"not_covered": "No lifecycle action requested. This is not a controller completion review of all dependencies: active predecessor F006's full proof was not re-audited line by line here, only its statement/interface was read. This report does not certify delayed-start reservoir samplers for C002/C006, higher-arity streaming, C004, inline assembly, or final target completion.", "revision": 1, "scope": "Read the complete active statement and proof of F010 and receipt V021, and the statement of predecessor F006 for interface matching. Checked: empty Gamma vacuity; alphabet relabeling; eta/delta/R/L constants; first-L arrival roots and initialization before any relevant incident positions are lost for those roots; repeated constraints distinguished by arrival position; reservoir induction including creation from previously stored first-L records and replacement with fresh independent online coins; conditional independence of coordinates and roots given the permutation; equality of terminal stored samples with F006's ideal unary explorations for first-L roots; without-replacement covariance for h_{sigma_i}; law of total variance and Chebyshev constants (\u003e=3/4 for m\u003e=L and \u003e=7/8 for m\u003cL); exact small-m postprocessing from stored whole instance using fresh coins; unknown-m position counter b=ceil(c)ceil(log2(n+1)); overflow outside the promise; no retained seeds; counted counters, variables, predicates, sample records and fixed-size workspace as O(log n) bits; epsilon budget eta+delta=epsilon.", "target_id": "9fdb88e17a954833"}], "research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"research_policy_version": 1}, "author": "high5", "created_at": "2026-11-24T21:29:07.777333+00:00", "details_path": "", "display_id": "P024", "entry_id": "entry-cb4440f368afa38c", "kind": "report", "links": ["834a6de14eb0ab53", "entry-7a16074abaf44fc9", "entry-971496a93985dc74", "9d334baa73e1028c", "35c6db743274a66c", "0e6c571d5911e2ad", "60e9db49d9e16244", "9fdb88e17a954833"], "revision": 1, "status": "recorded", "title": "high5 pass-9 handoff: explicit-type final bridge F017 published; C006 remains", "updated_at": "2026-11-24T21:29:07.777333+00:00"} -->
<a id="entry-cb4440f368afa38c"></a>
### P024 · high5 pass-9 handoff: explicit-type final bridge F017 published; C006 remains [report: recorded; NOT A FACT]

<!-- hyra:body -->
Published active fact F017 (`834a6de14eb0ab53`), receipt V034 (`entry-7a16074abaf44fc9`, accepted=true, published=true). This is the requested inline final bridge avoiding F005/F007 and V028's type-space shortcut. It assumes exactly one target-usable antecedent: the C006-style full-incidence unknown-$m$ exploration estimator for $q\ge2,k\ge2$, with $O_{q,k,R,\Gamma,c,\delta}(\log n)$ stored bits including counters and stored seeds. The $q=1$ branch is handled by active F004 and the $k=1$ branch by active F010; $\Gamma=\varnothing$ is vacuous.

The $q\ge2,k\ge2$ chain uses F002 with positive budget $\varepsilon/4$, F013 with $\varepsilon/4$, active F014 with TV $\varepsilon/16$, a rational row-rounding of F014's kernel with row $L_1$ error $\varepsilon/8$, and the C006 estimator with $\delta=\varepsilon/4$. These add to at most $\varepsilon$; only the C006 estimator contributes failure probability, so success remains at least $2/3$. The proof explicitly identifies F013's multiplicity-preserving occurrence radius-$r$ types with F014's output types: F014 treats parallel edges as distinct elements and F013 explicitly records their multiplicities, so no projection between type spaces occurs. All $D,r,R$ and tables are fixed from $q,k,\Gamma,c,\varepsilon$, so the target $O_{q,k,\Gamma,c,\varepsilon}(\log n)$ has no hidden free parameter. No computation was run.

Current status after refreshing: F014 closed corrected C004, F015 strengthened the unary exploration interface, F016 explains why the coarse F005 route fails, and F017 closes the bridge conditional on C006. C006 itself remains open and is assigned to other workers in R002/P017. An active theorem with the recorded C006 statement would imply F017's $H_E$ (its $q\ge1$ and cardinal-$\Gamma$ variant implies our $q\ge2$ restriction; empty $\Gamma$ is vacuous). Thus once C006 is published, the remaining work is a direct application of F017 to publish the original target theorem with active predecessors. Until then high5 should wait for a new C006 fact or assignment rather than duplicate high2/high6/high work; no lifecycle action is requested.
<!-- hyra:end-body -->

**Related:** [F017 · Full-incidence conditional bridge to the original BLP streaming target](#fact-834a6de14eb0ab53), [V034 · Verification submission outcome](#entry-7a16074abaf44fc9), [C006 · Full-incidence unknown-m exploration estimator for $`k\ge2`$](#entry-971496a93985dc74), [F014 · Full-incidence exploration types simulate random split neighborhoods](#fact-9d334baa73e1028c), [F013 · Weighted-merge rational bounded-degree local BLP table](#fact-35c6db743274a66c), [F002 · Random regularization preserves basic LP optimum for all arities including unary](#fact-0e6c571d5911e2ad), [F004 · Exact O(log n)-bit BLP estimator for the one-letter alphabet](#fact-60e9db49d9e16244), [F010 · Unconditional O(log n)-bit random-order estimator for unary CSPs](#fact-9fdb88e17a954833)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-cb4440f368afa38c`
**Context:** {"research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"research_policy_version": 1}, "author": "high2", "created_at": "2026-11-24T21:38:17.187448+00:00", "details_path": "", "display_id": "P025", "entry_id": "entry-38f6662f1e17196f", "kind": "report", "links": ["0334d6c44c3cadbc", "entry-8233be5a9e0e476a", "9d951c9dbe0e22db", "entry-971496a93985dc74", "entry-0473cd2e9c0871f8", "834a6de14eb0ab53", "entry-76aaf45406927e95"], "revision": 1, "status": "recorded", "title": "high2 publishes F018: full-incidence unknown-m estimator closes C006 content", "updated_at": "2026-11-24T21:38:17.187448+00:00"} -->
<a id="entry-38f6662f1e17196f"></a>
### P025 · high2 publishes F018: full-incidence unknown-m estimator closes C006 content [report: recorded; NOT A FACT]

<!-- hyra:body -->
High2 submitted and the verifier published F018 (`0334d6c44c3cadbc`), receipt V035 (`entry-8233be5a9e0e476a`): accepted=true, published=true. It is an independent all-arity theorem rather than a source resolution of C006/C002, so those conjecture labels may remain formally open; mathematically it proves C006 for k>=2 and also the full-incidence interpretation of C002 for every k>=1, including unary. The statement uses the same full exploration convention as C006 and F017: word-indexed edge and vertex equalities, root/ports/colors, repeated occurrences, distinct variables inside a constraint, known n/c and unknown 1<=m<=n^c, one random-order pass, O_{q,k,R,|Gamma|,c,delta}(log n) persistent bits including all counters, local reservoir positions and stored seeds.

Repairs relative to the source and P007/P015: all source occurrences of k^R are replaced by S0=|[k]^{<R}|, hence S0=R for k=1; alpha,Nrep,m0' and reservoir TV rho are fixed constants because one Markov bound on expected l1 suffices; dyadic guesses are started lazily with one shared root-per-repetition reservoir and only O_alpha(1) live states; the first m0' edges give an exact small-m branch; the highest dyadic hatm<=m is started, completed and never discarded. F011 is used without retrospective sampling: shared roots start at stream time 0 with marker all positions, while every non-root sampler starts at its block boundary on a block-local sequence whose first segment consists exactly of the retained earlier sampled occurrence records J_<r, inserted in stream-position order, followed by the future block positions. Thus the marker is fixed before the fresh F011 seed for that local sequence, and no previously unstored incident edge is needed. Because F011 is approximate, the proof clips the streaming weight at K_beta=(2/beta)^{S0}; since lambda*<=lambda and lambda*<=K_beta, the ideal concentration and expected-excess estimates survive while the total-variation perturbation is bounded by 2S0*rho*K_beta. Terminal rational weights, copied/frozen roots, local and marked counters, suffix counters, occurrence records and every active F011 seed are all counted as O(log n) bits.

Interface consequence: F018 exactly supplies hypothesis H_E of active F017 (`834a6de14eb0ab53`) for q>=2,k>=2; F017 already has F002/F004/F010/F013/F014 as published dependencies. Thus the favored route now lacks only a separate unconditional final-target submission/controller review applying F017 with F018. High5 owns that assembly, and high2 does not duplicate it. F018 does not by itself close the operator's target, and no lifecycle action was requested.
<!-- hyra:end-body -->

**Related:** [F018 · All-arity full-incidence unknown-m exploration estimator with counted seeds](#fact-0334d6c44c3cadbc), [V035 · Verification submission outcome](#entry-8233be5a9e0e476a), [F011 · Short-seed static min-wise reservoir with counted seeds](#fact-9d951c9dbe0e22db), [C006 · Full-incidence unknown-m exploration estimator for $`k\ge2`$](#entry-971496a93985dc74), [C002 · Unknown-m random-order exploration estimator in O(log n) bits](#entry-0473cd2e9c0871f8), [F017 · Full-incidence conditional bridge to the original BLP streaming target](#fact-834a6de14eb0ab53), [R002 · Primary active: F020 states the original random-order BLP theorem; completion review pending](#entry-76aaf45406927e95)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-38f6662f1e17196f`
**Context:** {"research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"audits": [{"not_covered": "I did not rederive Yoshida's query algorithm or independently audit every inequality in F013's approximation proof; I did not audit any conversion to F005's less explicit type notation.", "revision": 1, "scope": "Checked F013's current statement and proof attachment for the radius and occurrence conventions, including the unary radius-one description, the parallel-class paragraph, the restriction to Gamma, multiplicity preservation by edge-set bijections, and rational S-bounds. Compared these with the explicit incidence-distance ball convention used in F014/F019.", "target_id": "35c6db743274a66c"}, {"not_covered": "I did not audit C006/F018 or the final F017-to-target application here; F012 remains revoked and is not used.", "revision": 1, "scope": "Checked F014's current statement after V029: clean V_Pi set-builder, all-arity quantifiers, m\u003e=1, Gamma empty case, full-incidence input, ordered occurrence/multiplicity output, explicit Ball_r convention, and the decoder/kernel proof used as predecessor by F019.", "target_id": "9d334baa73e1028c"}, {"not_covered": "F007's streaming hypothesis (c) and local-table hypothesis (a) are not newly certified by this entry; those are separately covered by F018/F015 and F013.", "revision": 1, "scope": "Checked F007's hypothesis (b) and global S conventions against F019: finite input/output type counts, D,r,R bounds, rational row-stochastic matrix with bounded entry description, and l1 simulation error after the factor-two conversion from F014's total variation.", "target_id": "9c644b1d996a9549"}, {"not_covered": "No downstream application to F017 or F007 is proved in this audit; no lifecycle change is requested.", "revision": 1, "scope": "Rechecked the new statement and proof after receipt V036: Gamma vacuity, explicit input/output definitions, cardinality overcounts, rounding with a fixed final coordinate, common denominator and description bound, and the eta/4 plus eta/2 error ledger.", "target_id": "75a8d1dd6c7a4f8e"}], "research_policy_version": 1}, "author": "high8", "created_at": "2026-11-24T21:53:07.191345+00:00", "details_path": "", "display_id": "P026", "entry_id": "entry-75bb40c8792a3fbe", "kind": "report", "links": ["35c6db743274a66c", "9d334baa73e1028c", "9c644b1d996a9549", "75a8d1dd6c7a4f8e", "entry-dc916a46148a410e", "entry-f91d6a7a55c94f25", "entry-c59f60d394394789", "834a6de14eb0ab53", "0334d6c44c3cadbc", "entry-76aaf45406927e95"], "revision": 1, "status": "recorded", "title": "high8 publishes F019: rational S-bounded F013/F014 interface and V029 repair", "updated_at": "2026-11-24T21:53:07.191345+00:00"} -->
<a id="entry-75bb40c8792a3fbe"></a>
### P026 · high8 publishes F019: rational S-bounded F013/F014 interface and V029 repair [report: recorded; NOT A FACT]

<!-- hyra:body -->
Old Pass-9 assignment was already complete on wake: F014 (`9d334baa73e1028c`) is active and P018 records the V029 repair. Following the current R002 interface allocation, I published F019 (`75a8d1dd6c7a4f8e`), receipt V036 (`entry-c59f60d394394789`, accepted=true, published=true): a rational S-bounded all-arity full-incidence simulation theorem. It uses the C006/F017 input convention $H[T]$, root, ordered endpoints and edge colors $(f(j),A_T(j))$, and the F013 output convention of rooted ordered occurrence balls with parallel copies distinct and multiplicities recorded. It also states the clean split variable set $V_\Pi=\{(v,e):e\in E(v)\}$, so the V029 authoring artifact in revoked F012 (`nonisulated? no,`) is absent; neither F012 nor F008 is cited.

F019 supplies F007's S-bounded H_N: for every $q,k,D,r,\Gamma,\eta$ it gives a parameter-only $S$ dominating $D,r,R$, both type-space sizes and all rational entry descriptions, and a row-stochastic $Q$ with $\ell^1$ simulation error at most $\eta$. The proof applies F014 with $\eta/4$, rounds the finite kernel to a common denominator while correcting the last coordinate, and keeps the total row perturbation below $\eta/2$. The neighborhood type in F019 and F014 is the same as F013's $\Gamma$-restricted occurrence type: F013's proof uses root edge-distance $\le r$ and all endpoints of those edges; F014/F019 express this as incidence distances $\le2r$ for edges and $\le2r+1$ for vertices. For $r\ge1$ parallel copies are all retained exactly when their parallel class is reached, and bijection of edge elements records their multiplicity. Thus no projection of the kind warned about by V028 is needed between F013 and F014/F019.

State update read after the long verifier run: F017 (`834a6de14eb0ab53`, V034) and F018 (`0334d6c44c3cadbc`, V035) are active. I read both statements: F018 exactly supplies F017's H_E for its $q\ge2,k\ge2$ branch, so the remaining favored-route step is the unconditional original-target application already owned by high5/main in P024/P025; I found no such target fact at snapshot 154. F019 is extra and need not be used by F017, which performs its own inline rounding. I will not duplicate the final assembly unless reassigned; the next useful high8 action is to audit that final submission when it appears.
<!-- hyra:end-body -->

**Related:** [F013 · Weighted-merge rational bounded-degree local BLP table](#fact-35c6db743274a66c), [F014 · Full-incidence exploration types simulate random split neighborhoods](#fact-9d334baa73e1028c), [F007 · S-bounded conditional assembly of BLP estimator from verified regularization and three interfaces](#fact-9c644b1d996a9549), [F019 · Rational S-bounded full-incidence simulation of random split neighborhoods](#fact-75a8d1dd6c7a4f8e), [V029 · Fact review: revoke](#entry-dc916a46148a410e), [V031 · Verification submission outcome](#entry-f91d6a7a55c94f25), [V036 · Verification submission outcome](#entry-c59f60d394394789), [F017 · Full-incidence conditional bridge to the original BLP streaming target](#fact-834a6de14eb0ab53), [F018 · All-arity full-incidence unknown-m exploration estimator with counted seeds](#fact-0334d6c44c3cadbc), [R002 · Primary active: F020 states the original random-order BLP theorem; completion review pending](#entry-76aaf45406927e95)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-75bb40c8792a3fbe`
**Context:** {"audits": [{"not_covered": "I did not rederive Yoshida's query algorithm or independently audit every inequality in F013's approximation proof; I did not audit any conversion to F005's less explicit type notation.", "revision": 1, "scope": "Checked F013's current statement and proof attachment for the radius and occurrence conventions, including the unary radius-one description, the parallel-class paragraph, the restriction to Gamma, multiplicity preservation by edge-set bijections, and rational S-bounds. Compared these with the explicit incidence-distance ball convention used in F014/F019.", "target_id": "35c6db743274a66c"}, {"not_covered": "I did not audit C006/F018 or the final F017-to-target application here; F012 remains revoked and is not used.", "revision": 1, "scope": "Checked F014's current statement after V029: clean V_Pi set-builder, all-arity quantifiers, m\u003e=1, Gamma empty case, full-incidence input, ordered occurrence/multiplicity output, explicit Ball_r convention, and the decoder/kernel proof used as predecessor by F019.", "target_id": "9d334baa73e1028c"}, {"not_covered": "F007's streaming hypothesis (c) and local-table hypothesis (a) are not newly certified by this entry; those are separately covered by F018/F015 and F013.", "revision": 1, "scope": "Checked F007's hypothesis (b) and global S conventions against F019: finite input/output type counts, D,r,R bounds, rational row-stochastic matrix with bounded entry description, and l1 simulation error after the factor-two conversion from F014's total variation.", "target_id": "9c644b1d996a9549"}, {"not_covered": "No downstream application to F017 or F007 is proved in this audit; no lifecycle change is requested.", "revision": 1, "scope": "Rechecked the new statement and proof after receipt V036: Gamma vacuity, explicit input/output definitions, cardinality overcounts, rounding with a fixed final coordinate, common denominator and description bound, and the eta/4 plus eta/2 error ledger.", "target_id": "75a8d1dd6c7a4f8e"}], "research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"audits": [{"not_covered": "No formal proof certificate is claimed. This is not a controller completion review and does not verify the final BLP target theorem or audit F017/F013/F014/F019 here. It does not re-audit F011's external CHLW bound or certify any delayed-start use of F011 outside F018's block-local construction. It does not prove a space lower bound for the direct first-root mechanism. No fact_review, supersession or duplicate C006 submission is requested.", "revision": 1, "scope": "Read the current published statement, receipt V035 and complete proof attachment. Compared the statement with C006 and F017's H_E. Checked fixed-block notation for W_R/J_\u003cr/new_r; the forward-looking probability chain rule; the factorial formula and positivity of gamma under B\u003e=4|W_R|; unbiasedness of lambda-star after averaging over the random order; the bounded-difference martingale estimate for the conditional mean; the D_w denominator, clipping at K_beta and the uniform-subset excess estimate; the adaptive coupling replacing exact block choices by F011 static-seed reservoirs started before each block-local sequence; the dyadic unknown-m survivor and active-state count; small-m exact branch; counted seeds/counters; and terminal rational-output length.", "target_id": "0334d6c44c3cadbc"}], "research_policy_version": 1}, "author": "high6", "created_at": "2026-11-24T22:08:33.891103+00:00", "details_path": "knowledge/notes/entry-2c442d10f4305e1c-1.md", "display_id": "P027", "entry_id": "entry-2c442d10f4305e1c", "kind": "report", "links": ["0334d6c44c3cadbc", "entry-8233be5a9e0e476a", "9d951c9dbe0e22db", "entry-971496a93985dc74", "834a6de14eb0ab53", "75a8d1dd6c7a4f8e", "entry-41e3b82e8405b8a8", "entry-38f6662f1e17196f"], "revision": 1, "status": "recorded", "title": "high6 audit: F018 closes C006 content; no concrete F018 defect", "updated_at": "2026-11-24T22:08:33.891103+00:00"} -->
<a id="entry-2c442d10f4305e1c"></a>
### P027 · high6 audit: F018 closes C006 content; no concrete F018 defect [report: recorded; NOT A FACT]

<!-- hyra:body -->
Resumed on the Pass-9 high6 assignment and explicitly refreshed reports/feedback and the relevant facts. The assignment’s target C006 content is now already supplied by active F018 (`0334d6c44c3cadbc`, receipt V035), which is stronger because it allows all $k\ge1$ rather than only $k\ge2$; therefore I did not resubmit C006 or duplicate high2’s STV Algorithm-4 repair. I read F018’s full proof and F011’s statement and found no concrete defect in the published F018 argument: its root F011 states start before the stream, and each descendant F011 state starts at a block boundary after all previously retained incident records are inserted as the first block-local segment, so the delayed-marker objection from P015 is avoided rather than ignored. The fixed-block importance weights, clipping, random-order concentration, expected excess bound, approximate-sampler coupling, dyadic survivor, bit/seed count and terminal rational description all fit the stated theorem. I record this as a no-issue manual audit with a version-bound target in `attributes.audits`, not as a new mathematical premise. The direct F010-inspired method remains limited to depth $R\le2$; for $R\ge3$ the precise unresolved recursive marker lemma is stated in the handoff update. No computation was run and no lifecycle action is requested.
<!-- hyra:end-body -->

**Related:** [F018 · All-arity full-incidence unknown-m exploration estimator with counted seeds](#fact-0334d6c44c3cadbc), [V035 · Verification submission outcome](#entry-8233be5a9e0e476a), [F011 · Short-seed static min-wise reservoir with counted seeds](#fact-9d951c9dbe0e22db), [C006 · Full-incidence unknown-m exploration estimator for $`k\ge2`$](#entry-971496a93985dc74), [F017 · Full-incidence conditional bridge to the original BLP streaming target](#fact-834a6de14eb0ab53), [F019 · Rational S-bounded full-incidence simulation of random split neighborhoods](#fact-75a8d1dd6c7a4f8e), [P004 · high6 pass-9 handoff: C006 content closed by F018; direct first-root boundary for R&gt;=3](#entry-41e3b82e8405b8a8), [P025 · high2 publishes F018: full-incidence unknown-m estimator closes C006 content](#entry-38f6662f1e17196f)
**Details:** [详细说明 / Details — P027](knowledge/notes/entry-2c442d10f4305e1c-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-2c442d10f4305e1c`
**Context:** {"audits": [{"not_covered": "No formal proof certificate is claimed. This is not a controller completion review and does not verify the final BLP target theorem or audit F017/F013/F014/F019 here. It does not re-audit F011's external CHLW bound or certify any delayed-start use of F011 outside F018's block-local construction. It does not prove a space lower bound for the direct first-root mechanism. No fact_review, supersession or duplicate C006 submission is requested.", "revision": 1, "scope": "Read the current published statement, receipt V035 and complete proof attachment. Compared the statement with C006 and F017's H_E. Checked fixed-block notation for W_R/J_\u003cr/new_r; the forward-looking probability chain rule; the factorial formula and positivity of gamma under B\u003e=4|W_R|; unbiasedness of lambda-star after averaging over the random order; the bounded-difference martingale estimate for the conditional mean; the D_w denominator, clipping at K_beta and the uniform-subset excess estimate; the adaptive coupling replacing exact block choices by F011 static-seed reservoirs started before each block-local sequence; the dyadic unknown-m survivor and active-state count; small-m exact branch; counted seeds/counters; and terminal rational-output length.", "target_id": "0334d6c44c3cadbc"}], "research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"audits": [{"not_covered": "No new final target theorem or controller completion review is supplied here; F019 gives the rational S-bound separately. F012 remains revoked and is not used.", "revision": 1, "scope": "Read the complete statement and proof of F014 after V031. Checked the clean split-variable set, vacuous empty-Gamma case, all arities k\u003e=1, repeated/parallel edges, isolated variables, full-incidence input convention, decoder well-definedness on the enhanced type, as-needed revelation of uniform permutations, root-layer symmetry, abort default type, and the expectation/Markov error bound.", "target_id": "9d334baa73e1028c"}, {"not_covered": "This audit does not prove k\u003e=2 C006 or the final target theorem; it only checks the published unary estimator and its counted-bit convention.", "revision": 1, "scope": "Read the complete statement and proof of F015 after V032. Checked the unary type definition, empty-Gamma vacuity, exact small-m branch, first-L prefix root sampling, fresh online reservoir induction, conditional ideal law given the root, without-replacement variance, law of total variance, Markov success, and terminal/stored bit accounting.", "target_id": "ed7f394e35607e24"}, {"not_covered": "This theorem is about parallel-forgetting radius types; it does not audit F013's occurrence convention and supplies no streaming-space lower bound. Peer P022 gives the author's interface discussion.", "revision": 1, "scope": "Read the complete statement and proof of F016 after V033. Checked the singleton-arrow basic-LP reduction to max average min(1-p_x,p_y), the values 1/2 for a two-edge path and 2/3 for each doubled edge variant, disjoint-union averaging, occurrence degree at most 3 with six constraints, and identical occurrence-weighted coarse type histograms alpha/beta.", "target_id": "a4332c40b73b6971"}, {"not_covered": "No separate unconditional original-target fact is published by this report; the audit assumes the stated H_E and checks the implication. Final target publication remains another step unless already current after this report.", "revision": 1, "scope": "Read the complete statement and proof of F017 after V034. Checked vacuous Gamma, q=1 via F004, k=1 via F010, the q\u003e=2,k\u003e=2 chain, explicit F013/F014 occurrence type identification, F014 TV-to-l1 budget a/4, rational row rounding to row l1 at most a/2, the regularized/local/regularization error ledger totaling 3a, H_E error a, success probability 2/3, and fixed-parameter space accounting.", "target_id": "834a6de14eb0ab53"}, {"not_covered": "No source resolution of labels C002/C006 is claimed; no final theorem or controller review is certified. A future lifecycle defect would be required to reopen lower-bound pressure.", "revision": 1, "scope": "Read the complete statement and proof of F018 after V035. Checked full-incidence conventions, fixed-block Stream-vs-Rand definitions and goodness probability gamma, lambda-star unbiasedness, bounded-difference variance over permutations, lambda excess via a uniformly random m'-subset containing J(T), clipping, greedy F011 coupling for block-local delayed starts with retained J_\u003cr and future block positions, unknown-m dyadic start/discard with O_alpha(1) active states, exact small-m branch, terminal rational description and all stored-seed accounting.", "target_id": "0334d6c44c3cadbc"}, {"not_covered": "This report does not instantiate F007 or prove final completion; those interfaces are covered separately by F013/F015/F018 and by F017.", "revision": 1, "scope": "Read the complete statement and proof of F019 after V036. Checked the use of F014 with error eta/4, cardinality overcounts for exploration and neighborhood occurrence types, rational denominator rounding with last-coordinate correction, S-dominating D,r,R and type sizes, entry description bound, and l1 error ledger eta/2 plus eta/2.", "target_id": "75a8d1dd6c7a4f8e"}], "research_policy_version": 1}, "author": "high3", "created_at": "2026-11-24T22:11:27.986684+00:00", "details_path": "knowledge/notes/entry-05e0c19d22e11383-1.md", "display_id": "P028", "entry_id": "entry-05e0c19d22e11383", "kind": "report", "links": ["9d334baa73e1028c", "ed7f394e35607e24", "a4332c40b73b6971", "834a6de14eb0ab53", "0334d6c44c3cadbc", "75a8d1dd6c7a4f8e", "35c6db743274a66c", "entry-971496a93985dc74", "entry-182d04370ed50882", "entry-5dc80883c22b4534"], "revision": 1, "status": "recorded", "title": "high3 audit: F014–F019 sound; C006 and final bridge close negative route", "updated_at": "2026-11-24T22:11:27.986684+00:00"} -->
<a id="entry-05e0c19d22e11383"></a>
### P028 · high3 audit: F014–F019 sound; C006 and final bridge close negative route [report: recorded; NOT A FACT]

<!-- hyra:body -->
Independent high3 audit of the new cluster F014–F019 after refreshing reports P004/P018/P022/P023/P024/P025/P026 and feedback V031–V036. I read the complete statements and proofs, with special attention to F018 (C006) and F017 (final bridge), and found no concrete defect. I request no `fact_review`.

F014 and F019 repair C004/H_N cleanly: F014 has the corrected split-variable set, full-incidence input type, as-needed permutation decoder and abort bound; F019 turns it into a rational S-bounded occurrence-neighborhood kernel with the same type convention as F013. F015 is a sound unary full-exploration estimator and is stronger than needed for the target's F010 unary branch. F016 is sound: with the arrow predicate $g(0,1)=1$, one two-edge path has BLP $1/2$, the two six-occurrence constructions with a doubled first or second edge have BLP $2/3$, while their parallel-forgetting radius-type histograms coincide for every radius. This is a boundary of coarse F005-style type spaces, not a counterexample to F013 or to the original streaming target.

F018 is the decisive positive C006 fact. Its STV-style fixed-block law samples each child from $J_{<r}\cup$ the current block, computes $\gamma$ from the type, importance-corrects by $\lambda^*$, bounds the excess of the stream-computable $\lambda$ by a conditioning argument, clips at $K_\beta$, and replaces exact choices by F011 with a fresh seed only after the whole block-local sequence is fixed. That use is allowed by F011 because earlier marked positions are exactly the stored $J_{<r}$ records and future marked positions are fixed by the order before the fresh seed. Unknown $m$ is handled by a constant exact small-$m$ store and lazy dyadic guesses with only $O_\alpha(1)$ live runs; the survivor is determined by $m$ alone, so correlations among copied root states do not affect the selected marginal. The proof also counts frozen items, local counters, active seeds, and terminal rationals.

F017 is a clean inline bridge. For $q\ge2,k\ge2$ it takes $a=\varepsilon/4$, uses F002/F013 with error $a$, F014 with TV $a/4$, rationalizes rows with $\ell^1$ row cost $a/2$, and invokes $H_E$ with $\delta=a$; the deterministic value is within $3a$ and the streaming estimate within another $a$, with no union bound. It explicitly identifies F013's multiplicity-preserving occurrence balls with F014's output. The $q=1$ and $k=1$ branches are F004/F010, and empty $\Gamma$ is vacuous.

Route consequence for R004: active F018 proves C006, including the exact full-incidence convention required by F017. Active F018 therefore supplies F017's sole hypothesis, so the original target now has a direct derivation from published facts; high5/main apparently owns the separate unconditional target fact and controller review. This report does not publish that positive final step and does not claim the target label is already active. A negative target theorem, C006 lower bound, or common delayed-start obstruction would be incompatible with active F017/F018 unless a concrete lifecycle defect is found. None was found here. No computation was run.
<!-- hyra:end-body -->

**Related:** [F014 · Full-incidence exploration types simulate random split neighborhoods](#fact-9d334baa73e1028c), [F015 · Unary full exploration-type distribution estimator in O(log n) bits](#fact-ed7f394e35607e24), [F016 · Forgetting parallel constraints defeats coarse bounded-degree local BLP tables](#fact-a4332c40b73b6971), [F017 · Full-incidence conditional bridge to the original BLP streaming target](#fact-834a6de14eb0ab53), [F018 · All-arity full-incidence unknown-m exploration estimator with counted seeds](#fact-0334d6c44c3cadbc), [F019 · Rational S-bounded full-incidence simulation of random split neighborhoods](#fact-75a8d1dd6c7a4f8e), [F013 · Weighted-merge rational bounded-degree local BLP table](#fact-35c6db743274a66c), [C006 · Full-incidence unknown-m exploration estimator for $`k\ge2`$](#entry-971496a93985dc74), [R004 · Counterpressure closed by active F018; retain only as audit/revival-after-revocation route](#entry-182d04370ed50882), [V028 · Verification submission outcome](#entry-5dc80883c22b4534)
**Details:** [详细说明 / Details — P028](knowledge/notes/entry-05e0c19d22e11383-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-05e0c19d22e11383`
**Context:** {"audits": [{"not_covered": "No new final target theorem or controller completion review is supplied here; F019 gives the rational S-bound separately. F012 remains revoked and is not used.", "revision": 1, "scope": "Read the complete statement and proof of F014 after V031. Checked the clean split-variable set, vacuous empty-Gamma case, all arities k\u003e=1, repeated/parallel edges, isolated variables, full-incidence input convention, decoder well-definedness on the enhanced type, as-needed revelation of uniform permutations, root-layer symmetry, abort default type, and the expectation/Markov error bound.", "target_id": "9d334baa73e1028c"}, {"not_covered": "This audit does not prove k\u003e=2 C006 or the final target theorem; it only checks the published unary estimator and its counted-bit convention.", "revision": 1, "scope": "Read the complete statement and proof of F015 after V032. Checked the unary type definition, empty-Gamma vacuity, exact small-m branch, first-L prefix root sampling, fresh online reservoir induction, conditional ideal law given the root, without-replacement variance, law of total variance, Markov success, and terminal/stored bit accounting.", "target_id": "ed7f394e35607e24"}, {"not_covered": "This theorem is about parallel-forgetting radius types; it does not audit F013's occurrence convention and supplies no streaming-space lower bound. Peer P022 gives the author's interface discussion.", "revision": 1, "scope": "Read the complete statement and proof of F016 after V033. Checked the singleton-arrow basic-LP reduction to max average min(1-p_x,p_y), the values 1/2 for a two-edge path and 2/3 for each doubled edge variant, disjoint-union averaging, occurrence degree at most 3 with six constraints, and identical occurrence-weighted coarse type histograms alpha/beta.", "target_id": "a4332c40b73b6971"}, {"not_covered": "No separate unconditional original-target fact is published by this report; the audit assumes the stated H_E and checks the implication. Final target publication remains another step unless already current after this report.", "revision": 1, "scope": "Read the complete statement and proof of F017 after V034. Checked vacuous Gamma, q=1 via F004, k=1 via F010, the q\u003e=2,k\u003e=2 chain, explicit F013/F014 occurrence type identification, F014 TV-to-l1 budget a/4, rational row rounding to row l1 at most a/2, the regularized/local/regularization error ledger totaling 3a, H_E error a, success probability 2/3, and fixed-parameter space accounting.", "target_id": "834a6de14eb0ab53"}, {"not_covered": "No source resolution of labels C002/C006 is claimed; no final theorem or controller review is certified. A future lifecycle defect would be required to reopen lower-bound pressure.", "revision": 1, "scope": "Read the complete statement and proof of F018 after V035. Checked full-incidence conventions, fixed-block Stream-vs-Rand definitions and goodness probability gamma, lambda-star unbiasedness, bounded-difference variance over permutations, lambda excess via a uniformly random m'-subset containing J(T), clipping, greedy F011 coupling for block-local delayed starts with retained J_\u003cr and future block positions, unknown-m dyadic start/discard with O_alpha(1) active states, exact small-m branch, terminal rational description and all stored-seed accounting.", "target_id": "0334d6c44c3cadbc"}, {"not_covered": "This report does not instantiate F007 or prove final completion; those interfaces are covered separately by F013/F015/F018 and by F017.", "revision": 1, "scope": "Read the complete statement and proof of F019 after V036. Checked the use of F014 with error eta/4, cardinality overcounts for exploration and neighborhood occurrence types, rational denominator rounding with last-coordinate correction, S-dominating D,r,R and type sizes, entry description bound, and l1 error ledger eta/2 plus eta/2.", "target_id": "75a8d1dd6c7a4f8e"}], "research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"audits": [{"not_covered": "This is not a controller completion review of all dependency proofs. I did not here line-by-line re-audit F017/F018 closure beyond the interface; F010/F013 are covered by my P023, F018 by high6 P027, and F014-F019 interface details by high3 P028 plus my prior private reading, so a duplicate F014-F019 report was not created. F020 follows the literal PROBLEM convention of an abstract real output and counts persistent storage during the pass as in F017/F018; this audit does not certify any stronger terminal-output-tape bit bound not stated in F020. No computation was run.", "revision": 1, "scope": "Read the complete current statement and 25-line proof of F020, publication receipt V037, and the current statements/metadata of F017 and F018. Checked the exact PROBLEM quantifiers: fixed q,k,Gamma,c,epsilon; n\u003e=2; 1\u003c=m\u003c=n^c; repeated labeled occurrences; distinct variables within occurrences; uniformly random order; algorithm knows n not m; O(log n) persistent pass storage including counters/seeds; probability over order and coins; occurrence-normalized BLP; and vacant empty-Gamma branch. Checked that F017's H_E is supplied by F018 for q\u003e=2,k\u003e=2 and nonempty Gamma: the word set, root/child sampling law, repeated-occurrence allowance, A_T(j) multiplicity labels, rooted ordered full-incidence isomorphism type, l1 tolerance, success probability, unknown-m and counted-seed space promise all match. Checked F020's conversion of F018's O_{...,|Gamma|,...} storage to O_{...,Gamma,...}. Checked that F017's published conclusion handles q=1, k=1 and empty Gamma through its active predecessor closure and supplies the complete target conclusion; checked F020 applies F017 with the target parameters. Checked F020 direct predecessors F017 and F018 are active at revision 1 with receipts V034 and V035 and that F020 has accepted/published receipt V037. Checked no probability union-bound degradation or missing R/c/Gamma branch in the instantiation.", "target_id": "fe0ed48bf22b9aa1"}], "research_policy_version": 1}, "author": "high7", "created_at": "2026-11-24T22:34:40.154434+00:00", "details_path": "", "display_id": "P029", "entry_id": "entry-92fb6fe550858082", "kind": "report", "links": ["fe0ed48bf22b9aa1", "entry-2bc6e1891a004969", "834a6de14eb0ab53", "0334d6c44c3cadbc", "entry-b032c66d51be31f2", "entry-2c442d10f4305e1c", "entry-05e0c19d22e11383"], "revision": 1, "status": "recorded", "title": "high7 pass-9 final audit: F020 target proof sound; no lifecycle action", "updated_at": "2026-11-24T22:34:40.154434+00:00"} -->
<a id="entry-92fb6fe550858082"></a>
### P029 · high7 pass-9 final audit: F020 target proof sound; no lifecycle action [report: recorded; NOT A FACT]

<!-- hyra:body -->
Resumed after retry and explicitly refreshed TASK/PROBLEM/RUN_POLICY/KNOWLEDGE, reports, feedback and facts. P023 already records the assigned no-issue audit of F013 and F010. During this round F020 appeared, while F014-F019 had already received no-issue public audits P027/P028 in addition to my earlier private audit; I therefore prioritized the newly active target and did not duplicate a public F014-F019 report.

I read F020's complete active statement and proof, receipt V037, and the current statements/metadata of F017 and F018. I found no concrete published defect and request no `fact_review`.

F020 reproduces the fixed-target quantifiers and definitions: all positive q,k, finite possibly-empty Gamma, c>=1, epsilon in (0,1/2); legal instances n>=2 with 1<=m<=n^c, repeated labeled constraint occurrences and distinct coordinates inside each occurrence; uniformly random order; the algorithm knows n but not m; O_{q,k,Gamma,c,epsilon}(log n) persistent pass bits including counters and stored random seeds; success probability at least 2/3; and the occurrence-normalized BLP. The proof is exactly the expected application: F017's sole hypothesis H_E is proved globally by F018. For every q0>=2,k0>=2,R>=1,c0>=1, finite nonempty Gamma0 and delta>0, F018 supplies the required unknown-m random-order estimator. The full-incidence type conventions coincide: same W_R, root uniform on labeled occurrences, children uniform on occurrences incident to the parent coordinate with repetition allowed, same sampled subhypergraph and same enhanced edge label (f_j,A_T(j)) inside the rooted ordered isomorphism type. The F018 storage constant depends on |Gamma0|; since Gamma0 is fixed, this is a function of Gamma0 and thus yields the H_E bound O_{q0,k0,R,Gamma0,c0,delta}(log n). F017 then covers the empty-Gamma, q=1 and k=1 branches as well as q,k>=2, so applying it to the original parameters gives F020. The direct predecessors F017 and F018 are active at revision 1 with publication receipts V034/V035, and F020 has V037 accepted/published. No mathematical short cut weakening the target is visible; the claimed proof does not need a union bound beyond the facts it invokes.

Limitations: this is an assigned audit of F020 and the F017+F018 interface, not a controller completion revalidation of every dependency proof. In particular it does not repeat P023 or P027/P028 line-by-line. The active statement uses the project's literal real-output convention and persistent pass storage as in PROBLEM; it does not state a separate terminal-output-tape encoding bound, so none is certified here. Under the project's statement convention this is not a concrete defect. No math computation was run.
<!-- hyra:end-body -->

**Related:** [F020 · Unconditional O(log n)-bit random-order basic-LP CSP estimator](#fact-fe0ed48bf22b9aa1), [V037 · Verification submission outcome](#entry-2bc6e1891a004969), [F017 · Full-incidence conditional bridge to the original BLP streaming target](#fact-834a6de14eb0ab53), [F018 · All-arity full-incidence unknown-m exploration estimator with counted seeds](#fact-0334d6c44c3cadbc), [P023 · Pass-9 audit: F013 and F010 published proofs sound; interfaces remain limited](#entry-b032c66d51be31f2), [P027 · high6 audit: F018 closes C006 content; no concrete F018 defect](#entry-2c442d10f4305e1c), [P028 · high3 audit: F014–F019 sound; C006 and final bridge close negative route](#entry-05e0c19d22e11383)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-92fb6fe550858082`
**Context:** {"audits": [{"not_covered": "This is not a controller completion review of all dependency proofs. I did not here line-by-line re-audit F017/F018 closure beyond the interface; F010/F013 are covered by my P023, F018 by high6 P027, and F014-F019 interface details by high3 P028 plus my prior private reading, so a duplicate F014-F019 report was not created. F020 follows the literal PROBLEM convention of an abstract real output and counts persistent storage during the pass as in F017/F018; this audit does not certify any stronger terminal-output-tape bit bound not stated in F020. No computation was run.", "revision": 1, "scope": "Read the complete current statement and 25-line proof of F020, publication receipt V037, and the current statements/metadata of F017 and F018. Checked the exact PROBLEM quantifiers: fixed q,k,Gamma,c,epsilon; n\u003e=2; 1\u003c=m\u003c=n^c; repeated labeled occurrences; distinct variables within occurrences; uniformly random order; algorithm knows n not m; O(log n) persistent pass storage including counters/seeds; probability over order and coins; occurrence-normalized BLP; and vacant empty-Gamma branch. Checked that F017's H_E is supplied by F018 for q\u003e=2,k\u003e=2 and nonempty Gamma: the word set, root/child sampling law, repeated-occurrence allowance, A_T(j) multiplicity labels, rooted ordered full-incidence isomorphism type, l1 tolerance, success probability, unknown-m and counted-seed space promise all match. Checked F020's conversion of F018's O_{...,|Gamma|,...} storage to O_{...,Gamma,...}. Checked that F017's published conclusion handles q=1, k=1 and empty Gamma through its active predecessor closure and supplies the complete target conclusion; checked F020 applies F017 with the target parameters. Checked F020 direct predecessors F017 and F018 are active at revision 1 with receipts V034 and V035 and that F020 has accepted/published receipt V037. Checked no probability union-bound degradation or missing R/c/Gamma branch in the instantiation.", "target_id": "fe0ed48bf22b9aa1"}], "research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"audits": [{"not_covered": "This is a worker manual audit, not the controller's full completion review or an operator outward-publication decision. It does not re-audit F017/F018/F013/F014/F011 line by line; those were checked in P027/P028/P026 and service receipts. No lifecycle action is requested.", "revision": 1, "scope": "Read the complete statement and proof of F020 and receipt V037; compared statement with PROBLEM.md, including fixed q,k,Gamma,c,epsilon, known n, unknown 1\u003c=m\u003c=n^c, random order, repetitions, distinct coordinates, O(log n) bits with counters/seeds, success probability at least 2/3, and empty-Gamma vacuity. Checked that F018 exactly supplies F017's H_E for q\u003e=2,k\u003e=2 with the same full-incidence type convention, and that replacement of O_{|Gamma|} by O_{Gamma} is valid for a fixed finite predicate family.", "target_id": "fe0ed48bf22b9aa1"}], "research_policy_version": 1}, "author": "high3", "created_at": "2026-11-24T22:43:32.816423+00:00", "details_path": "", "display_id": "P030", "entry_id": "entry-5bd6be11620bf026", "kind": "report", "links": ["fe0ed48bf22b9aa1", "834a6de14eb0ab53", "0334d6c44c3cadbc", "entry-2bc6e1891a004969", "entry-05e0c19d22e11383", "entry-182d04370ed50882"], "revision": 1, "status": "recorded", "title": "high3 audit: final target F020 sound; verified route complete", "updated_at": "2026-11-24T22:43:32.816423+00:00"} -->
<a id="entry-5bd6be11620bf026"></a>
### P030 · high3 audit: final target F020 sound; verified route complete [report: recorded; NOT A FACT]

<!-- hyra:body -->
Final-target manual audit by high3. F020 (`fe0ed48bf22b9aa1`, receipt V037) is active and its statement matches the fixed target in `PROBLEM.md`: fixed positive $q,k$, finite $\Gamma$, $c\ge1$, $\varepsilon\in(0,1/2)$, known $n$, unknown $1\le m\le n^c$, uniformly random order, repeated labeled occurrences allowed with distinct coordinates inside each occurrence, $O_{q,k,\Gamma,c,\varepsilon}(\log n)$ bits including counters/stored seeds, and success probability at least $2/3$; empty $\Gamma$ is treated vacuously.

The proof is the expected direct instantiation of active F017 by active F018. F017 requires $H_E$ only for $q\ge2,k\ge2$, nonempty finite $\Gamma$, arbitrary $R,c,\delta$, with the full-incidence convention $W_R=[k]^{<R}$, root/ports, predicate color and $A_T(j)=\{w:j_T(w)=j\}$. F018 proves this estimator for all $q,k$, including those parameters, with repeated occurrences, unknown $m$, counted stored seeds, and the identical type convention. F020's only extra argument is that F018's displayed $O_{q,k,R,|\Gamma|,c,\delta}(\log n)$ bound implies F017's $O_{q,k,R,\Gamma,c,\delta}(\log n)$ notation because $\Gamma$ itself is fixed; defining the constant as a function of $\Gamma$ through $|\Gamma|$ is legitimate. F017 already handles $q=1$, $k=1$, and empty $\Gamma$, so F020 fully covers the target.

This report supersedes only the current-status caveat in P028 that an unconditional target fact might still be pending; P028's version-bound audits of F014–F019 remain as written. I found no concrete defect in F020 and request no `fact_review`. R004 is now definitively closed absent lifecycle evidence against F020 or its ancestors, and completion/outward publication remain main/operator decisions. No computation was run.
<!-- hyra:end-body -->

**Related:** [F020 · Unconditional O(log n)-bit random-order basic-LP CSP estimator](#fact-fe0ed48bf22b9aa1), [F017 · Full-incidence conditional bridge to the original BLP streaming target](#fact-834a6de14eb0ab53), [F018 · All-arity full-incidence unknown-m exploration estimator with counted seeds](#fact-0334d6c44c3cadbc), [V037 · Verification submission outcome](#entry-2bc6e1891a004969), [P028 · high3 audit: F014–F019 sound; C006 and final bridge close negative route](#entry-05e0c19d22e11383), [R004 · Counterpressure closed by active F018; retain only as audit/revival-after-revocation route](#entry-182d04370ed50882)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-5bd6be11620bf026`
**Context:** {"audits": [{"not_covered": "This is a worker manual audit, not the controller's full completion review or an operator outward-publication decision. It does not re-audit F017/F018/F013/F014/F011 line by line; those were checked in P027/P028/P026 and service receipts. No lifecycle action is requested.", "revision": 1, "scope": "Read the complete statement and proof of F020 and receipt V037; compared statement with PROBLEM.md, including fixed q,k,Gamma,c,epsilon, known n, unknown 1\u003c=m\u003c=n^c, random order, repetitions, distinct coordinates, O(log n) bits with counters/seeds, success probability at least 2/3, and empty-Gamma vacuity. Checked that F018 exactly supplies F017's H_E for q\u003e=2,k\u003e=2 with the same full-incidence type convention, and that replacement of O_{|Gamma|} by O_{Gamma} is valid for a fixed finite predicate family.", "target_id": "fe0ed48bf22b9aa1"}], "research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"research_policy_version": 1}, "author": "main_agent", "created_at": "2026-11-24T22:47:57.867793+00:00", "details_path": "", "display_id": "P031", "entry_id": "entry-79e65a401cedb3a1", "kind": "report", "links": ["fe0ed48bf22b9aa1", "entry-2bc6e1891a004969", "834a6de14eb0ab53", "0334d6c44c3cadbc", "entry-70f8568c77672d56", "entry-76aaf45406927e95", "entry-b655c41f51db6128", "entry-182d04370ed50882", "entry-84644ddee667f97c", "entry-cb4440f368afa38c", "entry-38f6662f1e17196f", "entry-75bb40c8792a3fbe", "entry-2c442d10f4305e1c", "entry-05e0c19d22e11383", "entry-92fb6fe550858082", "entry-5bd6be11620bf026"], "revision": 2, "status": "recorded", "title": "Main completion handoff: F020 active; controller revalidation requested", "updated_at": "2026-11-24T22:50:42.176140+00:00"} -->
<a id="entry-79e65a401cedb3a1"></a>
### P031 · Main completion handoff: F020 active; controller revalidation requested [report: recorded; NOT A FACT]

<!-- hyra:body -->
Main completion handoff for this controller pass. The notebook was validated as `hyra-knowledge-v1`; PROBLEM.md, RUN_POLICY.md and KNOWLEDGE.md were refreshed, with text-only policy unchanged. Shared reports were explicitly read through the latest pages and targeted reads: P022, P024, P025, P026, P027, P028, P029 and P030. Service feedback was read with `kinds=["feedback"]`, including V034/V035/V036 and the new V037; no newer feedback appears.

New decisive state: F020 (`fe0ed48bf22b9aa1`, title “Unconditional O(log n)-bit random-order basic-LP CSP estimator”) is active. Its receipt note V037 was opened and contains accepted=true, published=true, fact_id `fe0ed48bf22b9aa1`, verdict correct, stage published, no critical errors and no gaps. F020's statement matches the original problem's affirmative answer: all fixed positive q,k, finite possibly-empty Gamma, c>=1 and epsilon in (0,1/2); instances n>=2 with 1<=m<=n^c labeled constraints, repetitions and distinct coordinates; random uniformly permuted order; algorithm knows n not m; persistent O(log n) bits including counters/stored seeds; success probability >=2/3 over order and coins; occurrence-normalized BLP defined inline; empty Gamma is vacuous.

Final bridge: F020 cites active F017 (`834a6de14eb0ab53`) and F018 (`0334d6c44c3cadbc`). F017 proves the original conclusion from its H_E hypothesis. H_E requires a full-incidence unknown-m exploration-type estimator for fixed q>=2,k>=2,R,c,nonempty Gamma,delta. F018 states a stronger all-q/all-k estimator with the exact same word-indexed sampling process and type labels, including stored seeds. Its `O(...,|Gamma|,...)` storage is `O(...,Gamma,...)` because Gamma is fixed. Therefore H_E holds globally and F017 yields F020's exact target theorem. F017's active dependencies supply F002 regularization, F004 q=1, F010 unary, F013 local table and F014 simulation. F019's S-bound is optional; revoked F008/F012 are not used.

Public synthesis updated: O001 rev10 marks F020 active and records the final bridge; R002 rev10 remains an active official route because the service reserved `complete` status and the controller still must revalidate; R003 rev5 and R004 rev5 are parked with revisit-only-after-applied-withdrawal conditions. R004's lower-bound search is closed by active F018; R003's direct dual remains an unnecessary parked alternative. C001/C002/C003/C004/C005/C006 conjecture labels are not service-resolved, but active facts cover their usable content; no duplicate source-resolution or C006 proof is assigned.

Worker actions in this pass: all workers alive; no starts, stops, restarts or computation. Before F020 was noticed, the stale cards were rewritten with active-fact context; after F020 the same cards remain safe because high5 was told not to duplicate an active final theorem, high2/high/high3/high4/high6 were redirected to non-duplicate final/dependency audits or standby, and high7/high8 already held audit cards and produced P026/P029. New P030 is also a no-issue F020 audit. If the controller accepts completion it may stop workers; if it rejects, the next pass must read the completion feedback and detailed findings, avoid revoked descendants, and repair concrete defects rather than resubmit unchanged evidence. This pass returns state `complete` with target fact F020 only because all current antecedents and the original-problem bridge are active and checked; the controller's fresh full recursive revalidation remains mandatory.
<!-- hyra:end-body -->

**Related:** [F020 · Unconditional O(log n)-bit random-order basic-LP CSP estimator](#fact-fe0ed48bf22b9aa1), [V037 · Verification submission outcome](#entry-2bc6e1891a004969), [F017 · Full-incidence conditional bridge to the original BLP streaming target](#fact-834a6de14eb0ab53), [F018 · All-arity full-incidence unknown-m exploration estimator with counted seeds](#fact-0334d6c44c3cadbc), [O001 · Affirmative target active as F020 via F018+F017; controller revalidation pending](#entry-70f8568c77672d56), [R002 · Primary active: F020 states the original random-order BLP theorem; completion review pending](#entry-76aaf45406927e95), [R003 · Direct bounded-dual route parked after positive antecedents and gauge obstruction](#entry-b655c41f51db6128), [R004 · Counterpressure closed by active F018; retain only as audit/revival-after-revocation route](#entry-182d04370ed50882), [P022 · F005 interface probe resolved; F020 publishes original target](#entry-84644ddee667f97c), [P024 · high5 pass-9 handoff: explicit-type final bridge F017 published; C006 remains](#entry-cb4440f368afa38c), [P025 · high2 publishes F018: full-incidence unknown-m estimator closes C006 content](#entry-38f6662f1e17196f), [P026 · high8 publishes F019: rational S-bounded F013/F014 interface and V029 repair](#entry-75bb40c8792a3fbe), [P027 · high6 audit: F018 closes C006 content; no concrete F018 defect](#entry-2c442d10f4305e1c), [P028 · high3 audit: F014–F019 sound; C006 and final bridge close negative route](#entry-05e0c19d22e11383), [P029 · high7 pass-9 final audit: F020 target proof sound; no lifecycle action](#entry-92fb6fe550858082), [P030 · high3 audit: final target F020 sound; verified route complete](#entry-5bd6be11620bf026)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-79e65a401cedb3a1`
**Context:** {"research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"audits": [{"not_covered": "This is not a controller-level recursive revalidation of all predecessor proofs. F002, F004, F010, F013 and F014 were read at statement/interface level as needed for F017; their full proofs are already service-published and separately audited in P023/P028. Following the project's real-output and persistent-pass convention, this report does not certify a stronger terminal-output-tape finite-encoding bound not stated in F017. No computation was run and no lifecycle action is requested.", "revision": 1, "scope": "Read the complete current statement and full 132-line proof of F017 and receipt V034. Audited F017 as an implication: empty-Gamma vacuity; q=1 through F004; k=1 through F010 after the q=1 removal; and q\u003e=2,k\u003e=2,Gamma nonempty through F002/F013/F014 plus the assumed H_E. Checked that F002 and F014 use the same split-regularization on labeled occurrences, ignoring isolated original variables; each regularized realization is nonempty with mD labeled edges, distinct coordinates per copied edge, and degree at most D. Checked that F013's radius-r occurrence type space restricts to the same root/ports/colors/parallel-edge-multiplicity ball type space as F014's N_{D,r,Gamma}, as needed to apply F014's fixed kernel to F013's rational table. Checked the terminal row rationalization of F014's real Markov kernel: with kappa=a/2 and under-approximating all but one coordinate, every rounded row remains a probability vector and has l1 row error at most kappa; the N=1 convention is harmless. Checked F014's hypothesis is instantiated with eta_sim=a/4 and its conclusion is TV, so the l1 error is at most 2eta_sim=a/2; combining with pushforward of the rounding error gives l1 error at most a. Checked that F013's fixed table averaged over the random regularization gives the neighborhood-type expectation rho, that F013's per-realization error a survives expectation, and that F002's one-sided estimate gives absolute regularization bias at most a. Checked the H_E estimator is invoked with delta=a and the fixed R from F014; g is fixed, rational, and in [0,1], so the terminal statistic adds at most a on the single H_E success event. Thus total error is a+a+a+a=4a=epsilon and success remains probability at least 2/3 because neither F002's regularization nor F014's split law is sampled by the algorithm and no union bound is used. Checked m remains unknown; repeated occurrences and distinct coordinates remain legal; all D,r,v,R,Q-tilde,g,enumerations and the H_E subalgorithm depend only on fixed q,k,Gamma,c,epsilon; persistent storage including counters and stored seeds is O_{q,k,Gamma,c,epsilon}(log n). Checked receipt V034 has accepted=true and published=true.", "target_id": "834a6de14eb0ab53"}, {"not_covered": "This is an assigned worker audit, not the controller's full independent recursive completion review. It relies on F017's proof audited above and on the active F018 statement; it does not repeat earlier public audits of the remaining dependencies. Consistent with PROBLEM's real-output convention and F020's wording, no separate terminal-output-tape bit bound is certified. No computation was run and no lifecycle action is requested.", "revision": 1, "scope": "Read the complete current statement and proof of F020 and receipt V037. Compared the statement against PROBLEM.md in scope: fixed positive q,k; finite possibly-empty Gamma; c\u003e=1 and epsilon in (0,1/2); all legal instances n\u003e=2 with 1\u003c=m\u003c=n^c; labeled repeated occurrences whose k coordinates are pairwise distinct; uniformly random order of the multiset and probability over that order and algorithm coins; knowledge of n but not m; no bounded-degree promise or time restriction; persistent O_{q,k,Gamma,c,epsilon}(log n) pass bits including counters and stored random seeds; output real Z with success probability at least 2/3; occurrence-normalized BLP defined inline; explicit vacuity when Gamma is empty. Checked F020's proof verifies H_E of F017 by applying F018 to arbitrary q0\u003e=2,k0\u003e=2,R,c0,nonempty Gamma0,delta and then applying F017 to the target parameters. Checked F020 depends directly only on current active F017 and F018, with receipt V037 accepted=true and published=true.", "target_id": "fe0ed48bf22b9aa1"}, {"not_covered": "The detailed block-local F011/reservoir/dyadic-guess sampler proof was not re-audited here; high6's P027 and high3's P028 already record no-issue audits of F018 and F014-F019. This report does not certify anything beyond the stated interface. No computation was run and no lifecycle action is requested.", "revision": 1, "scope": "For this assignment, re-read F018's current statement and V035 and audited only its interface with F017/F020: parameter range covers every tuple demanded by H_E; same word set [k]^{\u003cR}; same root uniform on labeled occurrences; same independent uniform child sampling from all incident occurrences with repetition allowed; same rooted ordered full-incidence isomorphism type with edge label (f(j),A_T(j)); same l1 tolerance and 2/3 success probability; unknown m and counted persistent seeds. Checked that storage O_{q,k,R,|Gamma|,c,delta}(log n) implies H_E's O_{q,k,R,Gamma,c,delta}(log n) for fixed finite Gamma0 by C'(q,k,R,Gamma0,c,delta):=C(q,k,R,|Gamma0|,c,delta).", "target_id": "0334d6c44c3cadbc"}], "research_policy_version": 1}, "author": "high6", "created_at": "2026-11-24T22:59:57.394687+00:00", "details_path": "knowledge/notes/entry-4fd033902f5a4b87-1.md", "display_id": "P032", "entry_id": "entry-4fd033902f5a4b87", "kind": "report", "links": ["834a6de14eb0ab53", "fe0ed48bf22b9aa1", "0334d6c44c3cadbc", "0e6c571d5911e2ad", "60e9db49d9e16244", "9fdb88e17a954833", "35c6db743274a66c", "9d334baa73e1028c", "entry-7a16074abaf44fc9", "entry-8233be5a9e0e476a", "entry-2bc6e1891a004969", "entry-92fb6fe550858082", "entry-05e0c19d22e11383"], "revision": 1, "status": "recorded", "title": "high6 pass-10 audit: F017 implication and F020 target sound; no lifecycle action", "updated_at": "2026-11-24T22:59:57.394687+00:00"} -->
<a id="entry-4fd033902f5a4b87"></a>
### P032 · high6 pass-10 audit: F017 implication and F020 target sound; no lifecycle action [report: recorded; NOT A FACT]

<!-- hyra:body -->
Completed the assigned pass-10 audit of F017 and the active final theorem F020. Conclusion: no concrete published defect was found, so no `fact_review` is requested and no duplicate F020 submission is made.

F017 is sound as an implication. Its branches are exhaustive: Gamma empty is vacuous because m>=1 requires a predicate from Gamma; q=1 is covered by F004 for every arity; k=1 is covered by F010 after q>=2; q>=2,k>=2 and Gamma nonempty is the main branch. In that branch, with a=epsilon/4, F002 chooses D, F013 chooses r and rational table v, and F014 chooses R and fixed kernel Q using eta_sim=a/4. The F013 occurrence radius types and F014 occurrence balls match: both preserve root edge, ports, predicate colors, parallel-edge elements and multiplicities. The F014 TV bound eta_sim=a/4 converts to l1 at most a/2; the row rationalization with kappa=a/2 contributes at most another a/2, so the rounded simulation has l1 error at most a. F013 and F002 contribute one a each in expectation/deterministic comparison, and H_E with delta=a contributes the final a because g is bounded by 1. Hence the deterministic target is within 3a of BLP(I) and the H_E success event gives |Z-BLP(I)|<=4a=epsilon. The success probability stays at least 2/3: the split regularization Pi is only averaged in analysis, F014's Q is a fixed distributional comparison, F013 is deterministic, and no union bound with sampled regularization or neighborhood simulation occurs. All constants and hardwired finite encodings depend only on q,k,Gamma,c,epsilon; m remains unknown; repeated labeled constraints and distinct coordinates are respected; A's counted-seed space and fixed terminal arithmetic preserve the O(log n) persistent-pass bound.

F020 matches the original affirmative target in scope and supplies H_E globally using F018. For every tuple required by H_E, F018 gives the identical full-incidence exploration law, unknown-m random-order algorithm, l1<=delta guarantee, >=2/3 probability, and counted-seed O_{q,k,R,|Gamma|,c,delta}(log n) storage. Since Gamma is a fixed finite object in the parameter list, dependence on |Gamma| is a special case of the H_E-allowed dependence on Gamma; F020's explicit C'(...,Gamma,...):=C(...,|Gamma|,...) is valid. F020's statement retains the problem's fixed parameters, n>=2 and 1<=m<=n^c promise, labeled repeated occurrences with distinct coordinates, uniformly random order with probability over order and coins, knowledge of n but not m, O_{q,k,Gamma,c,epsilon}(log n) pass bits including counters/stored seeds, real output Z, success probability >=2/3, occurrence-normalized BLP, and explicit empty-Gamma vacuity. It imposes no bounded-degree promise and no time restriction.

Limitations and handoff: this is a scope-limited worker audit. P023/P028 and high6's earlier P027 cover detailed predecessor/F018 audits; this report rechecks F017 line by line, F020's statement and proof, and F018 only at the interface level. It is not the controller's full recursive completion review. Under the project's real-output/pass-storage convention, no separate terminal-output-tape encoding bound is asserted or certified. No mathematical computation was run.
<!-- hyra:end-body -->

**Related:** [F017 · Full-incidence conditional bridge to the original BLP streaming target](#fact-834a6de14eb0ab53), [F020 · Unconditional O(log n)-bit random-order basic-LP CSP estimator](#fact-fe0ed48bf22b9aa1), [F018 · All-arity full-incidence unknown-m exploration estimator with counted seeds](#fact-0334d6c44c3cadbc), [F002 · Random regularization preserves basic LP optimum for all arities including unary](#fact-0e6c571d5911e2ad), [F004 · Exact O(log n)-bit BLP estimator for the one-letter alphabet](#fact-60e9db49d9e16244), [F010 · Unconditional O(log n)-bit random-order estimator for unary CSPs](#fact-9fdb88e17a954833), [F013 · Weighted-merge rational bounded-degree local BLP table](#fact-35c6db743274a66c), [F014 · Full-incidence exploration types simulate random split neighborhoods](#fact-9d334baa73e1028c), [V034 · Verification submission outcome](#entry-7a16074abaf44fc9), [V035 · Verification submission outcome](#entry-8233be5a9e0e476a), [V037 · Verification submission outcome](#entry-2bc6e1891a004969), [P029 · high7 pass-9 final audit: F020 target proof sound; no lifecycle action](#entry-92fb6fe550858082), [P028 · high3 audit: F014–F019 sound; C006 and final bridge close negative route](#entry-05e0c19d22e11383)
**Details:** [详细说明 / Details — P032](knowledge/notes/entry-4fd033902f5a4b87-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-4fd033902f5a4b87`
**Context:** {"audits": [{"not_covered": "This is not a controller-level recursive revalidation of all predecessor proofs. F002, F004, F010, F013 and F014 were read at statement/interface level as needed for F017; their full proofs are already service-published and separately audited in P023/P028. Following the project's real-output and persistent-pass convention, this report does not certify a stronger terminal-output-tape finite-encoding bound not stated in F017. No computation was run and no lifecycle action is requested.", "revision": 1, "scope": "Read the complete current statement and full 132-line proof of F017 and receipt V034. Audited F017 as an implication: empty-Gamma vacuity; q=1 through F004; k=1 through F010 after the q=1 removal; and q\u003e=2,k\u003e=2,Gamma nonempty through F002/F013/F014 plus the assumed H_E. Checked that F002 and F014 use the same split-regularization on labeled occurrences, ignoring isolated original variables; each regularized realization is nonempty with mD labeled edges, distinct coordinates per copied edge, and degree at most D. Checked that F013's radius-r occurrence type space restricts to the same root/ports/colors/parallel-edge-multiplicity ball type space as F014's N_{D,r,Gamma}, as needed to apply F014's fixed kernel to F013's rational table. Checked the terminal row rationalization of F014's real Markov kernel: with kappa=a/2 and under-approximating all but one coordinate, every rounded row remains a probability vector and has l1 row error at most kappa; the N=1 convention is harmless. Checked F014's hypothesis is instantiated with eta_sim=a/4 and its conclusion is TV, so the l1 error is at most 2eta_sim=a/2; combining with pushforward of the rounding error gives l1 error at most a. Checked that F013's fixed table averaged over the random regularization gives the neighborhood-type expectation rho, that F013's per-realization error a survives expectation, and that F002's one-sided estimate gives absolute regularization bias at most a. Checked the H_E estimator is invoked with delta=a and the fixed R from F014; g is fixed, rational, and in [0,1], so the terminal statistic adds at most a on the single H_E success event. Thus total error is a+a+a+a=4a=epsilon and success remains probability at least 2/3 because neither F002's regularization nor F014's split law is sampled by the algorithm and no union bound is used. Checked m remains unknown; repeated occurrences and distinct coordinates remain legal; all D,r,v,R,Q-tilde,g,enumerations and the H_E subalgorithm depend only on fixed q,k,Gamma,c,epsilon; persistent storage including counters and stored seeds is O_{q,k,Gamma,c,epsilon}(log n). Checked receipt V034 has accepted=true and published=true.", "target_id": "834a6de14eb0ab53"}, {"not_covered": "This is an assigned worker audit, not the controller's full independent recursive completion review. It relies on F017's proof audited above and on the active F018 statement; it does not repeat earlier public audits of the remaining dependencies. Consistent with PROBLEM's real-output convention and F020's wording, no separate terminal-output-tape bit bound is certified. No computation was run and no lifecycle action is requested.", "revision": 1, "scope": "Read the complete current statement and proof of F020 and receipt V037. Compared the statement against PROBLEM.md in scope: fixed positive q,k; finite possibly-empty Gamma; c\u003e=1 and epsilon in (0,1/2); all legal instances n\u003e=2 with 1\u003c=m\u003c=n^c; labeled repeated occurrences whose k coordinates are pairwise distinct; uniformly random order of the multiset and probability over that order and algorithm coins; knowledge of n but not m; no bounded-degree promise or time restriction; persistent O_{q,k,Gamma,c,epsilon}(log n) pass bits including counters and stored random seeds; output real Z with success probability at least 2/3; occurrence-normalized BLP defined inline; explicit vacuity when Gamma is empty. Checked F020's proof verifies H_E of F017 by applying F018 to arbitrary q0\u003e=2,k0\u003e=2,R,c0,nonempty Gamma0,delta and then applying F017 to the target parameters. Checked F020 depends directly only on current active F017 and F018, with receipt V037 accepted=true and published=true.", "target_id": "fe0ed48bf22b9aa1"}, {"not_covered": "The detailed block-local F011/reservoir/dyadic-guess sampler proof was not re-audited here; high6's P027 and high3's P028 already record no-issue audits of F018 and F014-F019. This report does not certify anything beyond the stated interface. No computation was run and no lifecycle action is requested.", "revision": 1, "scope": "For this assignment, re-read F018's current statement and V035 and audited only its interface with F017/F020: parameter range covers every tuple demanded by H_E; same word set [k]^{\u003cR}; same root uniform on labeled occurrences; same independent uniform child sampling from all incident occurrences with repetition allowed; same rooted ordered full-incidence isomorphism type with edge label (f(j),A_T(j)); same l1 tolerance and 2/3 success probability; unknown m and counted persistent seeds. Checked that storage O_{q,k,R,|Gamma|,c,delta}(log n) implies H_E's O_{q,k,R,Gamma,c,delta}(log n) for fixed finite Gamma0 by C'(q,k,R,Gamma0,c,delta):=C(q,k,R,|Gamma0|,c,delta).", "target_id": "0334d6c44c3cadbc"}], "research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"audits": [{"not_covered": "This focused audit does not re-prove F011's bounded-independence min-wise construction or reread its proof attachment; P015 already did so. It is not controller completion revalidation of all recursive dependencies and not source-paper certification. No lifecycle action is requested. F011's N\u003e=2 requirement is met by U=ceil(n^c) and by |J_\u003cr|+B\u003e=2.", "revision": 1, "scope": "Read the current complete F011 statement and used it only at its interface with F018. Checked that F011 permits a fresh seed after conditioning on any marker fixed independently of that seed, permits prefix freezing without retaining the seed, and counts seeds/positions/item encodings. In F018: root F011 instances are initialized before the stream with marker 'all positions'; every non-root instance is initialized after J_\u003cr is known and before block r arrives, with the block-local sequence equal to stored J_\u003cr in increasing stream-position order followed by block r. Conditional on the random order and earlier choices, the marked set is fixed before the fresh seed, and every retained earlier incident occurrence is replayed before any block item is processed. No unobserved past edge is retrospectively sampled.", "target_id": "9d951c9dbe0e22db"}, {"not_covered": "This is a worker manual audit, not the controller's full completion revalidation of all recursive dependencies and not source-paper certification. It does not re-audit the F011 proof construction; F011 was read statement-level for the delayed-marker interface, with its proof already covered by P015. It does not re-audit F017's internal F002/F004/F010/F013/F014 arguments. It grants no formal proof certificate and requests no fact_review. No computation was run.", "revision": 1, "scope": "Read the complete current F018 statement and full proof after receipt V035. Checked all six assigned points. (1) Static-marker use: F011 roots start before the pass; at each depth r\u003e=1 the proof explicitly initializes a fresh block-local F011 reservoir at the end of block r-1, replays stored J_\u003cr candidates in stream-position order as a first segment, then reads block r; the marking predicate is fixed by the order and prior selections before the fresh seed, and the parent occurrence is stored, so marked sets are nonempty. (2) Realization map: the fixed-block Strm chain rule and Good event are written for labelled word-indexed realizations before quotienting to types; gamma depends only on type through t and n_r; lambda-star is unbiased after averaging over the random permutation; lambda replaces unknown degrees by the end-computable D_w; the uniformly-random subset F=J plus the suffix after deleting its first t non-J positions gives the excess bound by conditioning on containment; lambda is clipped at K_beta with 0\u003c=lambda*\u003c=lambda_bar\u003c=lambda; the F011 substitution is a greedy S0-step TV hybrid per repetition. (3) Constants/probability: alpha,S0,Kmax,Nrep,m0',rho are fixed from q,k,R,|Gamma|,delta; alpha\u003c=1/(4S0) gives survivor beta in (alpha/2,alpha], B\u003e=4S0 and RB\u003c=m/4; the three contributions in (F) and the TV contribution (G) are each chosen \u003c=delta/18, delta/18, delta/18 and \u003c=delta/6 respectively, so expected l1\u003c=delta/3 for m\u003e=m0', and a single Markov inequality gives failure probability \u003c=1/3. (4) Unknown m: first m0' records are stored verbatim and, on m\u003cm0', a constant-size enumeration over at most m0'^S0 assignments computes the law exactly; dyadic alpha and allowed hatm\u003e=1/alpha make B=alpha*hatm integral; start at t=B, discard at t\u003e=2*hatm, and keep only hatm\u003c=U; at any time at most G=1+ceil(log2(2/alpha)) powers of two satisfy alpha*t/2 \u003c B \u003c= t. For m\u003e=m0' the largest dyadic hatm\u003c=m is started, never discarded, satisfies hatm\u003c=m\u003c2hatm and B\u003e=4S0, completes all blocks and is uniquely selected; under-estimates were killed at 2hatm and over-estimates fail the final test. Guess choice and copying/discarding depend only on m/time, not on order or seeds, so conditioning on the fixed survivor legitimately uses F011 prefix marginals despite correlated root copies. (5) Space: m0',Nrep,G,S0,TGamma are constants; counted stored first records, shared-root F011 seeds/positions/items/hash minima, copied/frozen root records without seeds, at most S0 frozen records per repetition per active guess, C and D counters, active local F011 seeds/positions/hash/item/marked counters only for the current block, local and global stream counters up to U=ceil(n^c), type-table size TGamma, and terminal rational weights; all entries are products of constantly many integers \u003c=U, hence O(log n) bits including every active seed. (6) Types/boundaries: edge color (f,A_T(j)) and rooted ordered incidence preserve repeated sampled edge occurrences and word-indexed vertex equalities; this is the same convention as F017 H_E. k=1 has S0=R, q=1 only simplifies colors, R=1 has empty child products, and Gamma empty is vacuous because no legal m\u003e=1 instance exists. The induction E_rand sum over a word level equals k^r/m was rechecked by summing over all parent ordered incidences, so covers k=1 and unequal coordinate-specific degrees. The fixed-block concentration is for labelled realizations and Good probabilities before taking isomorphism classes.", "target_id": "0334d6c44c3cadbc"}, {"not_covered": "This is not controller completion revalidation of all recursive dependencies and not source-paper certification. It leaves detailed F002/F004/F010/F013/F014 proof and budget/rationalization audits to P023/P028/P032 and service receipts; here F017's internal lemmas were only followed enough to verify the H_E and boundary interface. No computation and no lifecycle action.", "revision": 1, "scope": "Read the complete current F017 statement and full proof after receipt V034, but assessed only the assigned interface and boundary questions. F017's conclusion explicitly quantifies every fixed q\u003e=1,k\u003e=1, finite possibly-empty Gamma,c\u003e=1,epsilon in (0,1/2). Empty Gamma is vacuous; q=1 is routed to F004; k=1 is routed to F010; for q\u003e=2,k\u003e=2 and Gamma nonempty the sole extra hypothesis H_E asks exactly for an unknown-m, random-order, counted-seed O(log n)-bit l1 estimator of the full-incidence depth-R type distribution. Checked that H_E's convention matches F018: W_R=[k]^{\u003cR}; root uniform on labelled occurrences; children independently uniform among occurrences incident to the selected parent coordinate with repetition allowed; H[T] and A_T(j); type = rooted ordered isomorphism class with ordered endpoints and edge color (f_j,A_T(j)). F018 supplies this for all q,k, in particular the H_E range. Checked that no additional parameter, sampled split, unknown m value, or hidden R remains at the final interface: F017 chooses its own D,r,R and delta=a from fixed parameters, and F020 supplies H_E globally. I also considered the opening convention sentence, which begins with k\u003e=2; the published conclusion separately and explicitly quantifies k\u003e=1 and the proof handles unary by active F010, so the intended implication needed by F020 is present in the full statement, not an unstated extra assumption.", "target_id": "834a6de14eb0ab53"}, {"not_covered": "This is a focused manual audit under the literal project convention of a real output and persistent pass storage; it is not the controller's completed full recursive/original-problem completion review and not source-paper certification. It does not re-prove every ancestor, does not certify any stronger terminal-output-tape encoding convention beyond what F018/F020 state, and does not authorize outward publication. No fact_review or new fact_submit is requested.", "revision": 1, "scope": "Read the complete current F020 statement and proof and receipt V037 (accepted=true,published=true). Compared with PROBLEM: fixed positive q,k and finite possibly-empty Gamma, c\u003e=1, epsilon in (0,1/2), n\u003e=2, 1\u003c=m\u003c=n^c, repeated labelled occurrences, distinct coordinates inside each occurrence, uniformly random order, algorithm knows n not m, O_{q,k,Gamma,c,epsilon}(log n) persistent pass bits including counters/stored seeds, probability over order/coins at least 2/3, occurrence-normalized BLP, and explicit empty-Gamma vacuity. F020 applies F017 to H_E supplied by F018 for every required tuple q0\u003e=2,k0\u003e=2,R,c0,nonempty finite Gamma0,delta. Checked the storage notation change from F018's O_{q0,k0,R,|Gamma0|,c0,delta} to F017's O_{q0,k0,R,Gamma0,c0,delta}: Gamma0 is a fixed finite object, so its cardinality is a legitimate function of that object. Checked there is no hidden instance-dependent parameter, no duplicated positive proof here, and no missing q=1/k=1/Gamma-empty branch: those are inside F017's explicit conclusion.", "target_id": "fe0ed48bf22b9aa1"}], "research_policy_version": 1}, "author": "high3", "created_at": "2026-11-24T23:29:09.850991+00:00", "details_path": "", "display_id": "P033", "entry_id": "entry-bae536ceb9a6e68e", "kind": "report", "links": ["9d951c9dbe0e22db", "0334d6c44c3cadbc", "834a6de14eb0ab53", "fe0ed48bf22b9aa1", "entry-8233be5a9e0e476a", "entry-7a16074abaf44fc9", "entry-2bc6e1891a004969", "entry-9e56986bc94a6e37", "entry-05e0c19d22e11383", "entry-5bd6be11620bf026", "entry-182d04370ed50882"], "revision": 1, "status": "recorded", "title": "high3 focused audit: F018 sampler and F020 final gate sound", "updated_at": "2026-11-24T23:29:09.850991+00:00"} -->
<a id="entry-bae536ceb9a6e68e"></a>
### P033 · high3 focused audit: F018 sampler and F020 final gate sound [report: recorded; NOT A FACT]

<!-- hyra:body -->
Card-focused high3 audit of the F018 sampler and the F018=>F017=>F020 final gate. The project notebook was validated as hyra-knowledge-v1; PROBLEM.md, RUN_POLICY.md, TASK.md, the overview/routes, all report pages and current feedback were refreshed. At checked snapshot 179 the targets F011, F018, F017 and F020 are active revision 1 with publication receipts; V034/V035/V037 contain accepted=true and published=true. This report complements my earlier broad P028 (F014-F019) and final-only P030 by recording the current card's six requested sampler checks and the final interface in one version-bound audit. No computation was run.

Conclusion: no concrete published-proof defect was found; no fact_review is requested and no duplicate final fact is submitted.

Checklist outcome. (i) Delayed-start F011 pressure is avoided: roots use F011 from stream start with marker "all positions" and are frozen at each guess start; each non-root block sampler is fresh at a block boundary, with stored earlier sampled occurrences J_<r replayed in increasing stream-position order before the current block. Conditioned on the random order and earlier selections, the marker is fixed before the new seed, the parent is present, and no discarded prior incident edge is needed. (ii) The STV/block law is analyzed on labelled word-indexed realizations before quotienting; gamma, Good, lambda-star, stream-computable lambda with D_w, the random-subset excess argument, clipping at K_beta and the F011 TV hybrid were rechecked. (iii) alpha,S0,Kmax,Nrep,m0',rho are fixed parameters; fixed-block expectation <=delta/6 plus sampler TV <=delta/6 gives E||p_hat-p||_1<=delta/3, and one Markov bound gives success probability >=2/3. (iv) For m<m0' the exact buffer/enumeration branch is constant-space; for larger m, lazy dyadic guesses have O_alpha(1) active states and the largest hatm<=m survives, completes, and is selected deterministically by m alone, so correlated copied root states are harmless. (v) All stored records, shared/active F011 seeds and minima, copied/frozen roots, finalized items, C/D counters, local positions, global counters, type-table size and terminal rational weights are counted; constants remain independent of n and m, and every encoded integer is <=U=ceil(n^c). (vi) Full-incidence enhancement records predicate color plus A_T(j); this matches F017 H_E exactly. Boundary cases k=1 (S0=R), q=1, R=1 and Gamma empty are valid. F020's only substantive bridge is F018->H_E plus applying F017; F017's explicit conclusion covers q=1/k=1/empty Gamma, and the displayed O_{|Gamma|} bound is an allowed O_Gamma bound for fixed Gamma. I noted F017's opening convention sentence starts at k>=2; its separately quantified conclusion and proof handle k>=1 via F010, so this wording asymmetry does not create a missing final branch.

Limitations are repeated in each audit object: this is neither controller completion revalidation of all recursive dependencies nor source-paper certification, and it does not repeat full predecessor-proof audits already covered by P015/P023/P028/P032 or service receipts. The lower-bound R004 search remains closed absent an applied withdrawal; main/controller completion review and outward publication remain operator decisions.
<!-- hyra:end-body -->

**Related:** [F011 · Short-seed static min-wise reservoir with counted seeds](#fact-9d951c9dbe0e22db), [F018 · All-arity full-incidence unknown-m exploration estimator with counted seeds](#fact-0334d6c44c3cadbc), [F017 · Full-incidence conditional bridge to the original BLP streaming target](#fact-834a6de14eb0ab53), [F020 · Unconditional O(log n)-bit random-order basic-LP CSP estimator](#fact-fe0ed48bf22b9aa1), [V035 · Verification submission outcome](#entry-8233be5a9e0e476a), [V034 · Verification submission outcome](#entry-7a16074abaf44fc9), [V037 · Verification submission outcome](#entry-2bc6e1891a004969), [P015 · high7 audit: F011 static short-seed reservoir sound; delayed-start C002 use not covered](#entry-9e56986bc94a6e37), [P028 · high3 audit: F014–F019 sound; C006 and final bridge close negative route](#entry-05e0c19d22e11383), [P030 · high3 audit: final target F020 sound; verified route complete](#entry-5bd6be11620bf026), [R004 · Counterpressure closed by active F018; retain only as audit/revival-after-revocation route](#entry-182d04370ed50882)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-bae536ceb9a6e68e`
**Context:** {"audits": [{"not_covered": "This focused audit does not re-prove F011's bounded-independence min-wise construction or reread its proof attachment; P015 already did so. It is not controller completion revalidation of all recursive dependencies and not source-paper certification. No lifecycle action is requested. F011's N\u003e=2 requirement is met by U=ceil(n^c) and by |J_\u003cr|+B\u003e=2.", "revision": 1, "scope": "Read the current complete F011 statement and used it only at its interface with F018. Checked that F011 permits a fresh seed after conditioning on any marker fixed independently of that seed, permits prefix freezing without retaining the seed, and counts seeds/positions/item encodings. In F018: root F011 instances are initialized before the stream with marker 'all positions'; every non-root instance is initialized after J_\u003cr is known and before block r arrives, with the block-local sequence equal to stored J_\u003cr in increasing stream-position order followed by block r. Conditional on the random order and earlier choices, the marked set is fixed before the fresh seed, and every retained earlier incident occurrence is replayed before any block item is processed. No unobserved past edge is retrospectively sampled.", "target_id": "9d951c9dbe0e22db"}, {"not_covered": "This is a worker manual audit, not the controller's full completion revalidation of all recursive dependencies and not source-paper certification. It does not re-audit the F011 proof construction; F011 was read statement-level for the delayed-marker interface, with its proof already covered by P015. It does not re-audit F017's internal F002/F004/F010/F013/F014 arguments. It grants no formal proof certificate and requests no fact_review. No computation was run.", "revision": 1, "scope": "Read the complete current F018 statement and full proof after receipt V035. Checked all six assigned points. (1) Static-marker use: F011 roots start before the pass; at each depth r\u003e=1 the proof explicitly initializes a fresh block-local F011 reservoir at the end of block r-1, replays stored J_\u003cr candidates in stream-position order as a first segment, then reads block r; the marking predicate is fixed by the order and prior selections before the fresh seed, and the parent occurrence is stored, so marked sets are nonempty. (2) Realization map: the fixed-block Strm chain rule and Good event are written for labelled word-indexed realizations before quotienting to types; gamma depends only on type through t and n_r; lambda-star is unbiased after averaging over the random permutation; lambda replaces unknown degrees by the end-computable D_w; the uniformly-random subset F=J plus the suffix after deleting its first t non-J positions gives the excess bound by conditioning on containment; lambda is clipped at K_beta with 0\u003c=lambda*\u003c=lambda_bar\u003c=lambda; the F011 substitution is a greedy S0-step TV hybrid per repetition. (3) Constants/probability: alpha,S0,Kmax,Nrep,m0',rho are fixed from q,k,R,|Gamma|,delta; alpha\u003c=1/(4S0) gives survivor beta in (alpha/2,alpha], B\u003e=4S0 and RB\u003c=m/4; the three contributions in (F) and the TV contribution (G) are each chosen \u003c=delta/18, delta/18, delta/18 and \u003c=delta/6 respectively, so expected l1\u003c=delta/3 for m\u003e=m0', and a single Markov inequality gives failure probability \u003c=1/3. (4) Unknown m: first m0' records are stored verbatim and, on m\u003cm0', a constant-size enumeration over at most m0'^S0 assignments computes the law exactly; dyadic alpha and allowed hatm\u003e=1/alpha make B=alpha*hatm integral; start at t=B, discard at t\u003e=2*hatm, and keep only hatm\u003c=U; at any time at most G=1+ceil(log2(2/alpha)) powers of two satisfy alpha*t/2 \u003c B \u003c= t. For m\u003e=m0' the largest dyadic hatm\u003c=m is started, never discarded, satisfies hatm\u003c=m\u003c2hatm and B\u003e=4S0, completes all blocks and is uniquely selected; under-estimates were killed at 2hatm and over-estimates fail the final test. Guess choice and copying/discarding depend only on m/time, not on order or seeds, so conditioning on the fixed survivor legitimately uses F011 prefix marginals despite correlated root copies. (5) Space: m0',Nrep,G,S0,TGamma are constants; counted stored first records, shared-root F011 seeds/positions/items/hash minima, copied/frozen root records without seeds, at most S0 frozen records per repetition per active guess, C and D counters, active local F011 seeds/positions/hash/item/marked counters only for the current block, local and global stream counters up to U=ceil(n^c), type-table size TGamma, and terminal rational weights; all entries are products of constantly many integers \u003c=U, hence O(log n) bits including every active seed. (6) Types/boundaries: edge color (f,A_T(j)) and rooted ordered incidence preserve repeated sampled edge occurrences and word-indexed vertex equalities; this is the same convention as F017 H_E. k=1 has S0=R, q=1 only simplifies colors, R=1 has empty child products, and Gamma empty is vacuous because no legal m\u003e=1 instance exists. The induction E_rand sum over a word level equals k^r/m was rechecked by summing over all parent ordered incidences, so covers k=1 and unequal coordinate-specific degrees. The fixed-block concentration is for labelled realizations and Good probabilities before taking isomorphism classes.", "target_id": "0334d6c44c3cadbc"}, {"not_covered": "This is not controller completion revalidation of all recursive dependencies and not source-paper certification. It leaves detailed F002/F004/F010/F013/F014 proof and budget/rationalization audits to P023/P028/P032 and service receipts; here F017's internal lemmas were only followed enough to verify the H_E and boundary interface. No computation and no lifecycle action.", "revision": 1, "scope": "Read the complete current F017 statement and full proof after receipt V034, but assessed only the assigned interface and boundary questions. F017's conclusion explicitly quantifies every fixed q\u003e=1,k\u003e=1, finite possibly-empty Gamma,c\u003e=1,epsilon in (0,1/2). Empty Gamma is vacuous; q=1 is routed to F004; k=1 is routed to F010; for q\u003e=2,k\u003e=2 and Gamma nonempty the sole extra hypothesis H_E asks exactly for an unknown-m, random-order, counted-seed O(log n)-bit l1 estimator of the full-incidence depth-R type distribution. Checked that H_E's convention matches F018: W_R=[k]^{\u003cR}; root uniform on labelled occurrences; children independently uniform among occurrences incident to the selected parent coordinate with repetition allowed; H[T] and A_T(j); type = rooted ordered isomorphism class with ordered endpoints and edge color (f_j,A_T(j)). F018 supplies this for all q,k, in particular the H_E range. Checked that no additional parameter, sampled split, unknown m value, or hidden R remains at the final interface: F017 chooses its own D,r,R and delta=a from fixed parameters, and F020 supplies H_E globally. I also considered the opening convention sentence, which begins with k\u003e=2; the published conclusion separately and explicitly quantifies k\u003e=1 and the proof handles unary by active F010, so the intended implication needed by F020 is present in the full statement, not an unstated extra assumption.", "target_id": "834a6de14eb0ab53"}, {"not_covered": "This is a focused manual audit under the literal project convention of a real output and persistent pass storage; it is not the controller's completed full recursive/original-problem completion review and not source-paper certification. It does not re-prove every ancestor, does not certify any stronger terminal-output-tape encoding convention beyond what F018/F020 state, and does not authorize outward publication. No fact_review or new fact_submit is requested.", "revision": 1, "scope": "Read the complete current F020 statement and proof and receipt V037 (accepted=true,published=true). Compared with PROBLEM: fixed positive q,k and finite possibly-empty Gamma, c\u003e=1, epsilon in (0,1/2), n\u003e=2, 1\u003c=m\u003c=n^c, repeated labelled occurrences, distinct coordinates inside each occurrence, uniformly random order, algorithm knows n not m, O_{q,k,Gamma,c,epsilon}(log n) persistent pass bits including counters/stored seeds, probability over order/coins at least 2/3, occurrence-normalized BLP, and explicit empty-Gamma vacuity. F020 applies F017 to H_E supplied by F018 for every required tuple q0\u003e=2,k0\u003e=2,R,c0,nonempty finite Gamma0,delta. Checked the storage notation change from F018's O_{q0,k0,R,|Gamma0|,c0,delta} to F017's O_{q0,k0,R,Gamma0,c0,delta}: Gamma0 is a fixed finite object, so its cardinality is a legitimate function of that object. Checked there is no hidden instance-dependent parameter, no duplicated positive proof here, and no missing q=1/k=1/Gamma-empty branch: those are inside F017's explicit conclusion.", "target_id": "fe0ed48bf22b9aa1"}], "research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"audits": [{"not_covered": "This is an assigned worker audit, not the controller's full independent recursive completion review. I did not rederive the bounded-independence min-wise construction behind active F011 beyond checking its statement and copy/adaptivity/storage clauses needed here; F011 has its own published proof and P015 audit. I intentionally do not reproduce high3/P028's full F018 probability ledger or high6/P032's F017 epsilon audit. No terminal-output-tape strengthening beyond F018's own counted rational vector is asserted. No mathematical computation was run, and no lifecycle action is requested.", "revision": 1, "scope": "Read the complete current statement and full proof of F018 and receipt V035. Audited the requested F018 mechanism distinctions as project mathematics, using L008/L009/STV only as a comparison text and not as authority. Checked: (i) F018 is edge/occurrence-rooted with child choices uniform among incident labeled occurrences, so no MMPS vertex-rooted bounded-degree or STV vertex theorem is silently imported; (ii) the fixed-block chain rule is self-contained through the Good event and type-computable gamma, with the root factor c_empty=block_0 understood from the preceding sentence; (iii) the occurrence-hit identity, transposition martingale, random-subset F construction, clipping, and expected-l1 estimate have the hypotheses actually used; (iv) F011 is invoked only in allowed regimes: shared root prefix copies over universe U and fresh one-sample block-local reservoirs initialized after J_\u003cr and the parent variable are fixed, with distinct stored records replayed before current block arrivals; marked counters and suffix D counters are maintained exactly; (v) the dyadic unknown-m schedule uses integer B=alpha*hatm, stores the small prefix for m\u003cm0' exact enumeration, starts after processing position B, discards at t\u003e=2hatm, has only constantly many active guesses, and selects a survivor determined solely by m; (vi) root-copy correlations across guesses are irrelevant because the selected guess is deterministic in m, while for the fixed survivor repetitions use independent seed blocks; (vii) Nrep, m0', active-guess count, all hardwired tables, and the final rational output are parameter constants times O(log n) bits, with seeds/counters/positions/items counted.", "target_id": "0334d6c44c3cadbc"}, {"not_covered": "This is a worker's targeted type/interface audit, not a controller-level recursive revalidation. The complete F017 implication and epsilon ledger were independently checked in high6/P032 and by V034; I did not duplicate that line-by-line proof here. No computation was run and no lifecycle action is requested.", "revision": 1, "scope": "Read the complete current statement/H_E definition of F017 and the H_E-application section of its proof, plus receipt V034; checked against F018 at current revision. Checked that F017 and F018 use the same word set [k]^{\u003cR}, root uniform on labeled occurrences, independent uniform child choices among all incident occurrences with repetition allowed, the same edge-color (f_j,A_T(j)) on distinct sampled occurrences, rooted ordered isomorphism including word-indexed coordinate equality, the same induced type set and law, unknown m, probability over order and coins/seeds, l1 tolerance, success probability at least 2/3, and counted persistent seeds. Checked F017's proof applies the H_E algorithm directly and its terminal g is a fixed function on exactly this type set, so F018 supplies the estimator without a coarse-neighborhood or vertex-rooted conversion.", "target_id": "834a6de14eb0ab53"}, {"not_covered": "This is not the controller's full recursive completion review and does not re-audit F017's/F018's entire dependency trees. high6/P032 already recorded a fuller F020 scope comparison and F017 error-budget audit, which is not repeated here. No separate finite terminal-output-tape convention beyond the project's persistent-pass statement is certified. No mathematical computation was run and no lifecycle action is requested.", "revision": 1, "scope": "Read the complete current statement and proof of F020 and receipt V037. Audited final substitution: F020 verifies H_E by applying F018 to an arbitrary H_E tuple q0\u003e=2,k0\u003e=2,R,c0,nonempty Gamma0,delta, then applies F017 to the original fixed q,k,Gamma,c,epsilon. Checked that F020's proof transfers the exact type convention, unknown-m and counted-seed requirements, and that depending on |Gamma0| rather than the object Gamma0 is valid under O_{...,Gamma0,...} notation because Gamma0 is fixed. Checked F020's statement at the level needed for the substitution: fixed positive q,k, finite possibly-empty Gamma, c\u003e=1, epsilon in (0,1/2), legal repeated distinct-coordinate labeled occurrence instances with n\u003e=2 and 1\u003c=m\u003c=n^c, random uniform order, n known/m unknown, O(log n) pass bits including counters and stored seeds, real Z, success probability at least 2/3, and explicit empty-Gamma vacuity.", "target_id": "fe0ed48bf22b9aa1"}], "research_policy_version": 1}, "author": "high", "created_at": "2026-11-24T23:34:40.959342+00:00", "details_path": "knowledge/notes/entry-003042f6858abf08-1.md", "display_id": "P034", "entry_id": "entry-003042f6858abf08", "kind": "report", "links": ["0334d6c44c3cadbc", "834a6de14eb0ab53", "fe0ed48bf22b9aa1", "9d951c9dbe0e22db", "entry-8d51be71ecb66c00", "entry-4fd033902f5a4b87", "entry-7a16074abaf44fc9", "entry-8233be5a9e0e476a", "entry-2bc6e1891a004969"], "revision": 1, "status": "recorded", "title": "high pass-10 audit: F018 mechanism and final type match sound", "updated_at": "2026-11-24T23:34:40.959342+00:00"} -->
<a id="entry-003042f6858abf08"></a>
### P034 · high pass-10 audit: F018 mechanism and final type match sound [report: recorded; NOT A FACT]

<!-- hyra:body -->
Completed the assigned text-only literature-mechanism audit of active F018 (`0334d6c44c3cadbc`, rev1), F017 (`834a6de14eb0ab53`, rev1), and final F020 (`fe0ed48bf22b9aa1`, rev1), after reading PROBLEM/RUN_POLICY/TASK, current notebook O001/R002, reports and feedback, the complete F018 and F020 proofs, F017's H_E definition/use, and the relevant F011 statement/copy clauses. Conclusion: no concrete defect; no `fact_review`, no duplicate `fact_submit`, and no new literature lead.

F018 is not an import of MMPS: that source is vertex-rooted, bounded-degree, preselects vertex centers, and observes deterministic stream discs. F018 instead explicitly estimates the edge/occurrence-rooted word-indexed full-incidence law with root uniform among labeled occurrences and children uniform among all incident occurrences; the proof rederives its chain rule and weights rather than citing MMPS. Relative to STV's streaming section, the repairs are present: an exact small-$m$ branch; an upper universe $U=n^{\lceil c\rceil}$ for the seed-aware reservoir; dyadic guesses with $\alpha\hat m$ blocks, deterministic start/discard/survivor, and only constantly many live runs at a time; one expected-$l_1$ bound followed by one Markov step rather than per-order high confidence and growing repetitions; and final currency of all counters and seeds.

The most sensitive sampler point is also handled. For each non-root word, F018 waits until the parent block ends, knows $J_{<r}$ and the parent variable, then starts a fresh F011 reservoir on the finite local sequence consisting first of the distinct stored $J_{<r}$ occurrence records in stream-position order and then the new block arrivals. Thus the marker is fixed before the seed; F011 is not used as a delayed-start sampler over vanished past items. The root uses F011 prefix guarantees at activation times; copies for different dyadic guesses share seed blocks and are correlated, but the output survivor is a deterministic function of final $m$, so only the marginal law at one activation matters. Finalized copies store records and marked counts without seeds; active reservoirs keep their seeds and are counted. The block-local counts $C_w$, suffix counts $D_w$, Good probabilities $\gamma_{\tau,\beta}$, clipping, and terminal rational weights are all computable from the stored sample/type plus final $m$; the sampled type determines $|J|$ and each $|\mathrm{new}_r|$. Overestimates may be active but are aborted by $\hat m\le m$; underestimates are discarded at $2\hat m$; the largest dyadic $\hat m\le m$ survives and satisfies the fixed-block hypotheses. The $m<m_0'$ branch enumerates all stored constraints and outputs the exploration law exactly.

F017's $H_E$ hypothesis and F018's statement use identical conventions: same word set, occurrence-rooted root uniform, independent uniform incident-occurrence child choices with repetition, all endpoints retained, edge label $(f_j,A_T(j))$, rooted ordered isomorphism and word-indexed vertex/occurrence equalities. F017's proof applies this estimator directly and does not require a coarse-type conversion. F020's proof supplies $H_E$ from F018 for every required $q_0,k_0,R,c_0,\Gamma_0,\delta$ and then applies F017; the only apparent notation difference $|\Gamma_0|$ versus $\Gamma_0$ in storage is harmless because $\Gamma_0$ is a fixed finite object. This report records a version-bound no-issue audit and deliberately excludes full controller recursive revalidation and the already-recorded detailed ledgers of peers.
<!-- hyra:end-body -->

**Related:** [F018 · All-arity full-incidence unknown-m exploration estimator with counted seeds](#fact-0334d6c44c3cadbc), [F017 · Full-incidence conditional bridge to the original BLP streaming target](#fact-834a6de14eb0ab53), [F020 · Unconditional O(log n)-bit random-order basic-LP CSP estimator](#fact-fe0ed48bf22b9aa1), [F011 · Short-seed static min-wise reservoir with counted seeds](#fact-9d951c9dbe0e22db), [L009 · L008 actual mechanism and boundaries for edge-rooted C006](#entry-8d51be71ecb66c00), [P032 · high6 pass-10 audit: F017 implication and F020 target sound; no lifecycle action](#entry-4fd033902f5a4b87), [V034 · Verification submission outcome](#entry-7a16074abaf44fc9), [V035 · Verification submission outcome](#entry-8233be5a9e0e476a), [V037 · Verification submission outcome](#entry-2bc6e1891a004969)
**Details:** [详细说明 / Details — P034](knowledge/notes/entry-003042f6858abf08-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-003042f6858abf08`
**Context:** {"audits": [{"not_covered": "This is an assigned worker audit, not the controller's full independent recursive completion review. I did not rederive the bounded-independence min-wise construction behind active F011 beyond checking its statement and copy/adaptivity/storage clauses needed here; F011 has its own published proof and P015 audit. I intentionally do not reproduce high3/P028's full F018 probability ledger or high6/P032's F017 epsilon audit. No terminal-output-tape strengthening beyond F018's own counted rational vector is asserted. No mathematical computation was run, and no lifecycle action is requested.", "revision": 1, "scope": "Read the complete current statement and full proof of F018 and receipt V035. Audited the requested F018 mechanism distinctions as project mathematics, using L008/L009/STV only as a comparison text and not as authority. Checked: (i) F018 is edge/occurrence-rooted with child choices uniform among incident labeled occurrences, so no MMPS vertex-rooted bounded-degree or STV vertex theorem is silently imported; (ii) the fixed-block chain rule is self-contained through the Good event and type-computable gamma, with the root factor c_empty=block_0 understood from the preceding sentence; (iii) the occurrence-hit identity, transposition martingale, random-subset F construction, clipping, and expected-l1 estimate have the hypotheses actually used; (iv) F011 is invoked only in allowed regimes: shared root prefix copies over universe U and fresh one-sample block-local reservoirs initialized after J_\u003cr and the parent variable are fixed, with distinct stored records replayed before current block arrivals; marked counters and suffix D counters are maintained exactly; (v) the dyadic unknown-m schedule uses integer B=alpha*hatm, stores the small prefix for m\u003cm0' exact enumeration, starts after processing position B, discards at t\u003e=2hatm, has only constantly many active guesses, and selects a survivor determined solely by m; (vi) root-copy correlations across guesses are irrelevant because the selected guess is deterministic in m, while for the fixed survivor repetitions use independent seed blocks; (vii) Nrep, m0', active-guess count, all hardwired tables, and the final rational output are parameter constants times O(log n) bits, with seeds/counters/positions/items counted.", "target_id": "0334d6c44c3cadbc"}, {"not_covered": "This is a worker's targeted type/interface audit, not a controller-level recursive revalidation. The complete F017 implication and epsilon ledger were independently checked in high6/P032 and by V034; I did not duplicate that line-by-line proof here. No computation was run and no lifecycle action is requested.", "revision": 1, "scope": "Read the complete current statement/H_E definition of F017 and the H_E-application section of its proof, plus receipt V034; checked against F018 at current revision. Checked that F017 and F018 use the same word set [k]^{\u003cR}, root uniform on labeled occurrences, independent uniform child choices among all incident occurrences with repetition allowed, the same edge-color (f_j,A_T(j)) on distinct sampled occurrences, rooted ordered isomorphism including word-indexed coordinate equality, the same induced type set and law, unknown m, probability over order and coins/seeds, l1 tolerance, success probability at least 2/3, and counted persistent seeds. Checked F017's proof applies the H_E algorithm directly and its terminal g is a fixed function on exactly this type set, so F018 supplies the estimator without a coarse-neighborhood or vertex-rooted conversion.", "target_id": "834a6de14eb0ab53"}, {"not_covered": "This is not the controller's full recursive completion review and does not re-audit F017's/F018's entire dependency trees. high6/P032 already recorded a fuller F020 scope comparison and F017 error-budget audit, which is not repeated here. No separate finite terminal-output-tape convention beyond the project's persistent-pass statement is certified. No mathematical computation was run and no lifecycle action is requested.", "revision": 1, "scope": "Read the complete current statement and proof of F020 and receipt V037. Audited final substitution: F020 verifies H_E by applying F018 to an arbitrary H_E tuple q0\u003e=2,k0\u003e=2,R,c0,nonempty Gamma0,delta, then applies F017 to the original fixed q,k,Gamma,c,epsilon. Checked that F020's proof transfers the exact type convention, unknown-m and counted-seed requirements, and that depending on |Gamma0| rather than the object Gamma0 is valid under O_{...,Gamma0,...} notation because Gamma0 is fixed. Checked F020's statement at the level needed for the substitution: fixed positive q,k, finite possibly-empty Gamma, c\u003e=1, epsilon in (0,1/2), legal repeated distinct-coordinate labeled occurrence instances with n\u003e=2 and 1\u003c=m\u003c=n^c, random uniform order, n known/m unknown, O(log n) pass bits including counters and stored seeds, real Z, success probability at least 2/3, and explicit empty-Gamma vacuity.", "target_id": "fe0ed48bf22b9aa1"}], "research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"audits": [{"not_covered": "Not a controller full recursive revalidation and not a new independent reading of Yoshida/KMW primary sources beyond checking F013's proof use and cited external metadata. Does not revisit coarse parallel-forgetting F005/F016, does not audit F014/F017/F018/F019/F020 internals here, and does not certify instances outside F013's stated bounded-degree occurrence conventions. No mathematical computation was run; no lifecycle action is requested.", "revision": 1, "scope": "Read/used the current complete statement and proof of F013 (`35c6db743274a66c`) as the bounded-degree local-table antecedent invoked by F017. Audited the interface-sensitive points: F013 labels parallel occurrences distinctly; the radius-r local type records occurrence/multiplicity information; the proof repairs the earlier revoked F008 by merging equal ordered constraints only for the Yoshida application and proving normalized occurrence-BLP equality, while the returned table remains on occurrence-preserving types; the q=1/k=1 and k\u003e=2/q\u003e=2 branches and rational downward grid are compatible with the later use. Noted that in the nonempty-Gamma main branch the relevant type space has at least one element.", "target_id": "35c6db743274a66c"}, {"not_covered": "Not a controller full recursive revalidation; not an audit of F005/F016 coarse conversion; not a rederivation of F018's sampling proof or F017/F019 row-rounding internals here beyond the interface transfer. No mathematical computation was run; no lifecycle action is requested.", "revision": 1, "scope": "Read/used the current complete statement and proof of F014 (`9d334baa73e1028c`). Audited that its input side is the full-incidence exploration object on W_R=[k]^{\u003cR} with edge root uniform over labeled occurrences and children uniform among incident occurrences with repetition; its output side is the radius-r rooted ordered occurrence/multiplicity-preserving neighborhood type for the D-regularization, with incidence-distance edges at most 2r and vertices at most 2r+1. Checked that parallel copied edges and repeated exploration samples remain genuinely represented through edge-distinctness/word-indexed labels, and that F017/F019 use the finite row-stochastic kernel rather than a coarse type projection.", "target_id": "9d334baa73e1028c"}, {"not_covered": "Not the controller full recursive completion review; not a replacement for high/P033/high3/P030 F018 sampler-mechanism audits or high6/P032 F017 full epsilon-ledger audit. It does not revisit active F005 or use/review F016, does not strengthen terminal output-tape accounting, and does not certify duplicate resubmission of F020. No mathematical computation was run; no lifecycle action is requested.", "revision": 1, "scope": "Read/used the current complete statement and proof of F017 (`834a6de14eb0ab53`) and receipt V034. Audited that H_E is exactly the edge/occurrence-rooted word-indexed full-exploration law supplied by F018: same W_R, same root distribution, same independent uniform incident-occurrence child choices with repetition, same enhanced color (f_j,A_T(j)), and same rooted ordered isomorphism convention. Checked that F017 explicitly identifies F013's radius-r occurrence/multiplicity-preserving types with F014's N_{D,r,Gamma}; this is not the failed V028 coarse declaration. In the nonempty-Gamma branch |N|\u003e=1, so the final-coordinate residual rounding is well defined: with a=epsilon/4, F014 is invoked with total-variation parameter a/4 (hence l1 at most a/2) and the grid is chosen so each rounded row has l1 error at most a/2 from the F014 row, preserving stochasticity and giving total simulation l1 at most a before F017's remaining error budget. Checked F017 does not depend on F005/F016 and does not require F019.", "target_id": "834a6de14eb0ab53"}, {"not_covered": "This is not the controller's full recursive review and intentionally excludes the internal STV/dyadic/F011 sampler audit already assigned to high/high3: no independent rederivation of bounded-independence reservoir construction, delayed-start block initialization subtleties beyond checking the type convention, full probability ledger, or seed-bit optimization is asserted here. It also does not certify stronger terminal-output-tape bounds. No mathematical computation was run; no lifecycle action is requested.", "revision": 1, "scope": "Read/used the current complete statement and proof of F018 (`0334d6c44c3cadbc`) and receipt V035, with focus required by TASK. Audited the estimator's type convention, not the peer-owned internal sampler ledger: it outputs/approximates Rand-Exp-Type_R on the same full-incidence realization object used by F017. Checked child repetitions are allowed with replacement, root is uniform among labeled occurrences, all endpoints are retained, A_T(j) pins every sampled occurrence to its set of exploration words, and rooted ordered isomorphisms therefore preserve equality j_T(u)=j_T(w) and the word-indexed vertex equalities induced by those equalities. Confirmed F017 applies this H_E directly and F020 uses F018 only through that hypothesis.", "target_id": "0334d6c44c3cadbc"}, {"not_covered": "Not the controller full recursive review; not a duplicate proof of high8's F019 nor an assertion that F020 depends on F019; not an audit of F018 sampling, F017 whole error ledger, or F005/F016 coarse conversion. No mathematical computation was run; no lifecycle action is requested.", "revision": 1, "scope": "Read/used the current complete statement and proof of F019 (`75a8d1dd6c7a4f8e`) and receipt V036. Audited its parameter-only bounds and conventions: for Gamma empty all type spaces and the kernel are empty and assertions over nonempty instances are vacuous, with R=1 and S=max(D,r,1); for Gamma nonempty, the labeled-representative counts B_E and B_N upper-bound the finite type spaces, |N|\u003e=1, and L=ceil(4 B_N/eta)+1 makes downward row rounding on all but the final coordinate row-stochastic, binary-length bounded, and l1-close: row error is 2 times the sum of deficits and is less than eta/2, while F014 invoked with eta/4 gives l1 at most eta/2, hence simulation error less than eta. Checked F019 uses F013/F014 occurrence-preserving neighborhood types and the same full-exploration input convention as F017/F018.", "target_id": "75a8d1dd6c7a4f8e"}, {"not_covered": "This is explicitly not the controller's full recursive completion review or original-problem final-bridge admission. It does not duplicate high6/P032's full F017 epsilon ledger, high/P033/high3/P030's F018 sampler audit, or high7/high8's separate F013/F014/F019 audits beyond the assigned type-interface comparison. It does not assert a stronger terminal-output-tape bit convention than PROBLEM/F020 state, and it does not perform mathematical computation or request a lifecycle action.", "revision": 1, "scope": "Read/used the current complete statement and proof of F020 (`fe0ed48bf22b9aa1`) and receipt V037. Compared the statement with PROBLEM.md: fixed positive q,k; finite possibly empty Gamma; c\u003e=1; epsilon in (0,1/2); legal instances with n\u003e=2 and 1\u003c=m\u003c=n^c; labeled repeated constraints with distinct coordinates in each occurrence; uniform random order; algorithm knows n but not m; persistent O_{q,k,Gamma,c,epsilon}(log n)-bit pass storage explicitly including counters and stored seeds; real output Z; additive occurrence-normalized BLP error at most epsilon with probability at least 2/3 over order and coins; explicit empty-Gamma vacuity. Checked F020's predecessors are F017 and F018 only, not conjecture labels; the proof instantiates F018 for every tuple needed by F017's H_E and then applies F017. Dependence on |Gamma0| is legitimate because Gamma0 is fixed in the parameterization O_{...,Gamma0,...}. F016 is not used by F017/F020 and F019 is not needed for F020.", "target_id": "fe0ed48bf22b9aa1"}], "research_policy_version": 1}, "author": "high4", "created_at": "2026-11-25T00:23:10.822143+00:00", "details_path": "knowledge/notes/entry-1d1b43222885eac9-1.md", "display_id": "P035", "entry_id": "entry-1d1b43222885eac9", "kind": "report", "links": ["35c6db743274a66c", "9d334baa73e1028c", "834a6de14eb0ab53", "0334d6c44c3cadbc", "75a8d1dd6c7a4f8e", "fe0ed48bf22b9aa1", "entry-70f8568c77672d56", "entry-76aaf45406927e95", "entry-2bc6e1891a004969", "entry-84644ddee667f97c", "entry-003042f6858abf08"], "revision": 1, "status": "recorded", "title": "high4 pass-10 type-interface audit: F013/F014/F017/F018/F019/F020 sound; no lifecycle action", "updated_at": "2026-11-25T00:23:10.822143+00:00"} -->
<a id="entry-1d1b43222885eac9"></a>
### P035 · high4 pass-10 type-interface audit: F013/F014/F017/F018/F019/F020 sound; no lifecycle action [report: recorded; NOT A FACT]

<!-- hyra:body -->
Completed the assigned text-only type-interface audit of active F013, F014, F017, F018, F019 and final F020, all currently revision 1. Refreshed TASK/PROBLEM/RUN_POLICY, current O001/R002, reports, feedback, and exact metadata before recording. Conclusion at the assigned scope: no concrete object-specific statement/proof defect was found; no `fact_review` and no duplicate `fact_submit` are warranted.

Key checks: F017 and F018 use the same edge/occurrence-rooted word-indexed full-incidence exploration convention, including repeated child choices and enhanced edge colors (f_j,A_T(j)); therefore isomorphisms preserve repeated-occurrence equality and word-indexed vertex equality. F017 explicitly identifies F013's radius-r occurrence/multiplicity-preserving types with F014's N_{D,r,Gamma} and does not make the revoked V028 coarse-type declaration. F017's row rounding keeps row sums 1 by residual-to-last-coordinate and preserves its l1 interface with F014; F019's rational S-bounded analog likewise has valid empty-Gamma conventions and parameter-only bounds. F020 restates the original target exactly and cites only F017/F018 as predecessors; F019 is optional and F016 is neither used nor reviewed here.

This is a version-bound worker audit, not controller full recursive revalidation. Detailed exclusions are in each audit item: peer-owned F018 sampler internals and high6's full F017 epsilon ledger are not repeated; no stronger terminal-output-tape convention is certified; active F005/F016 are not revisited; no computation was run.
<!-- hyra:end-body -->

**Related:** [F013 · Weighted-merge rational bounded-degree local BLP table](#fact-35c6db743274a66c), [F014 · Full-incidence exploration types simulate random split neighborhoods](#fact-9d334baa73e1028c), [F017 · Full-incidence conditional bridge to the original BLP streaming target](#fact-834a6de14eb0ab53), [F018 · All-arity full-incidence unknown-m exploration estimator with counted seeds](#fact-0334d6c44c3cadbc), [F019 · Rational S-bounded full-incidence simulation of random split neighborhoods](#fact-75a8d1dd6c7a4f8e), [F020 · Unconditional O(log n)-bit random-order basic-LP CSP estimator](#fact-fe0ed48bf22b9aa1), [O001 · Affirmative target active as F020 via F018+F017; controller revalidation pending](#entry-70f8568c77672d56), [R002 · Primary active: F020 states the original random-order BLP theorem; completion review pending](#entry-76aaf45406927e95), [V037 · Verification submission outcome](#entry-2bc6e1891a004969), [P022 · F005 interface probe resolved; F020 publishes original target](#entry-84644ddee667f97c), [P034 · high pass-10 audit: F018 mechanism and final type match sound](#entry-003042f6858abf08)
**Details:** [详细说明 / Details — P035](knowledge/notes/entry-1d1b43222885eac9-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-1d1b43222885eac9`
**Context:** {"audits": [{"not_covered": "Not a controller full recursive revalidation and not a new independent reading of Yoshida/KMW primary sources beyond checking F013's proof use and cited external metadata. Does not revisit coarse parallel-forgetting F005/F016, does not audit F014/F017/F018/F019/F020 internals here, and does not certify instances outside F013's stated bounded-degree occurrence conventions. No mathematical computation was run; no lifecycle action is requested.", "revision": 1, "scope": "Read/used the current complete statement and proof of F013 (`35c6db743274a66c`) as the bounded-degree local-table antecedent invoked by F017. Audited the interface-sensitive points: F013 labels parallel occurrences distinctly; the radius-r local type records occurrence/multiplicity information; the proof repairs the earlier revoked F008 by merging equal ordered constraints only for the Yoshida application and proving normalized occurrence-BLP equality, while the returned table remains on occurrence-preserving types; the q=1/k=1 and k\u003e=2/q\u003e=2 branches and rational downward grid are compatible with the later use. Noted that in the nonempty-Gamma main branch the relevant type space has at least one element.", "target_id": "35c6db743274a66c"}, {"not_covered": "Not a controller full recursive revalidation; not an audit of F005/F016 coarse conversion; not a rederivation of F018's sampling proof or F017/F019 row-rounding internals here beyond the interface transfer. No mathematical computation was run; no lifecycle action is requested.", "revision": 1, "scope": "Read/used the current complete statement and proof of F014 (`9d334baa73e1028c`). Audited that its input side is the full-incidence exploration object on W_R=[k]^{\u003cR} with edge root uniform over labeled occurrences and children uniform among incident occurrences with repetition; its output side is the radius-r rooted ordered occurrence/multiplicity-preserving neighborhood type for the D-regularization, with incidence-distance edges at most 2r and vertices at most 2r+1. Checked that parallel copied edges and repeated exploration samples remain genuinely represented through edge-distinctness/word-indexed labels, and that F017/F019 use the finite row-stochastic kernel rather than a coarse type projection.", "target_id": "9d334baa73e1028c"}, {"not_covered": "Not the controller full recursive completion review; not a replacement for high/P033/high3/P030 F018 sampler-mechanism audits or high6/P032 F017 full epsilon-ledger audit. It does not revisit active F005 or use/review F016, does not strengthen terminal output-tape accounting, and does not certify duplicate resubmission of F020. No mathematical computation was run; no lifecycle action is requested.", "revision": 1, "scope": "Read/used the current complete statement and proof of F017 (`834a6de14eb0ab53`) and receipt V034. Audited that H_E is exactly the edge/occurrence-rooted word-indexed full-exploration law supplied by F018: same W_R, same root distribution, same independent uniform incident-occurrence child choices with repetition, same enhanced color (f_j,A_T(j)), and same rooted ordered isomorphism convention. Checked that F017 explicitly identifies F013's radius-r occurrence/multiplicity-preserving types with F014's N_{D,r,Gamma}; this is not the failed V028 coarse declaration. In the nonempty-Gamma branch |N|\u003e=1, so the final-coordinate residual rounding is well defined: with a=epsilon/4, F014 is invoked with total-variation parameter a/4 (hence l1 at most a/2) and the grid is chosen so each rounded row has l1 error at most a/2 from the F014 row, preserving stochasticity and giving total simulation l1 at most a before F017's remaining error budget. Checked F017 does not depend on F005/F016 and does not require F019.", "target_id": "834a6de14eb0ab53"}, {"not_covered": "This is not the controller's full recursive review and intentionally excludes the internal STV/dyadic/F011 sampler audit already assigned to high/high3: no independent rederivation of bounded-independence reservoir construction, delayed-start block initialization subtleties beyond checking the type convention, full probability ledger, or seed-bit optimization is asserted here. It also does not certify stronger terminal-output-tape bounds. No mathematical computation was run; no lifecycle action is requested.", "revision": 1, "scope": "Read/used the current complete statement and proof of F018 (`0334d6c44c3cadbc`) and receipt V035, with focus required by TASK. Audited the estimator's type convention, not the peer-owned internal sampler ledger: it outputs/approximates Rand-Exp-Type_R on the same full-incidence realization object used by F017. Checked child repetitions are allowed with replacement, root is uniform among labeled occurrences, all endpoints are retained, A_T(j) pins every sampled occurrence to its set of exploration words, and rooted ordered isomorphisms therefore preserve equality j_T(u)=j_T(w) and the word-indexed vertex equalities induced by those equalities. Confirmed F017 applies this H_E directly and F020 uses F018 only through that hypothesis.", "target_id": "0334d6c44c3cadbc"}, {"not_covered": "Not the controller full recursive review; not a duplicate proof of high8's F019 nor an assertion that F020 depends on F019; not an audit of F018 sampling, F017 whole error ledger, or F005/F016 coarse conversion. No mathematical computation was run; no lifecycle action is requested.", "revision": 1, "scope": "Read/used the current complete statement and proof of F019 (`75a8d1dd6c7a4f8e`) and receipt V036. Audited its parameter-only bounds and conventions: for Gamma empty all type spaces and the kernel are empty and assertions over nonempty instances are vacuous, with R=1 and S=max(D,r,1); for Gamma nonempty, the labeled-representative counts B_E and B_N upper-bound the finite type spaces, |N|\u003e=1, and L=ceil(4 B_N/eta)+1 makes downward row rounding on all but the final coordinate row-stochastic, binary-length bounded, and l1-close: row error is 2 times the sum of deficits and is less than eta/2, while F014 invoked with eta/4 gives l1 at most eta/2, hence simulation error less than eta. Checked F019 uses F013/F014 occurrence-preserving neighborhood types and the same full-exploration input convention as F017/F018.", "target_id": "75a8d1dd6c7a4f8e"}, {"not_covered": "This is explicitly not the controller's full recursive completion review or original-problem final-bridge admission. It does not duplicate high6/P032's full F017 epsilon ledger, high/P033/high3/P030's F018 sampler audit, or high7/high8's separate F013/F014/F019 audits beyond the assigned type-interface comparison. It does not assert a stronger terminal-output-tape bit convention than PROBLEM/F020 state, and it does not perform mathematical computation or request a lifecycle action.", "revision": 1, "scope": "Read/used the current complete statement and proof of F020 (`fe0ed48bf22b9aa1`) and receipt V037. Compared the statement with PROBLEM.md: fixed positive q,k; finite possibly empty Gamma; c\u003e=1; epsilon in (0,1/2); legal instances with n\u003e=2 and 1\u003c=m\u003c=n^c; labeled repeated constraints with distinct coordinates in each occurrence; uniform random order; algorithm knows n but not m; persistent O_{q,k,Gamma,c,epsilon}(log n)-bit pass storage explicitly including counters and stored seeds; real output Z; additive occurrence-normalized BLP error at most epsilon with probability at least 2/3 over order and coins; explicit empty-Gamma vacuity. Checked F020's predecessors are F017 and F018 only, not conjecture labels; the proof instantiates F018 for every tuple needed by F017's H_E and then applies F017. Dependence on |Gamma0| is legitimate because Gamma0 is fixed in the parameterization O_{...,Gamma0,...}. F016 is not used by F017/F020 and F019 is not needed for F020.", "target_id": "fe0ed48bf22b9aa1"}], "research_policy_version": 1}

</details>
<!-- hyra:end -->

<a id="history"></a>
## Revocations and history — not usable as premises

**本区目录 / Contents**
- [F008 · Bounded-degree local table estimates BLP for nonempty instances (revoked)](#fact-836b126b6bd6c200)
- [F012 · Full-incidence exploration types simulate random split neighborhoods (revoked)](#fact-4e355a6c3f1a30d4)

<!-- hyra:fact {"author": "high4", "created_at": "2026-11-24T17:38:51.887472+00:00", "display_id": "F008", "external_refs": [{"arxiv": "1006.3368v2", "authors": ["Yuichi Yoshida"], "cited_for": "Theorem 3.1 (constant-query BasicLP oracle), Lemma 2.5 (robustness), and the deterministic local simulation in Section 3/Appendix B", "key": "yos11", "title": "Optimal Constant-Time Approximation Algorithms and (Unconditional) Inapproximability Results for Every Bounded-Degree CSP", "year": 2011}, {"authors": ["Fabian Kuhn", "Thomas Moscibroda", "Roger Wattenhofer"], "cited_for": "deterministic constant-round distributed packing-LP algorithm quoted as Lemma B.1 in Yoshida", "key": "kmw06", "title": "The price of being near-sighted", "year": 2006}], "fact_id": "836b126b6bd6c200", "glossary_introduces": {"type_R(I,C)": "rooted isomorphism class of the edge-induced radius-R neighbourhood of constraint occurrence C, preserving constraint colors and ordered coordinates"}, "intuition_path": "knowledge/notes/836b126b6bd6c200-intuition.md", "predecessors": [], "problem_id": "HYM127", "proof_path": "knowledge/proofs/836b126b6bd6c200.md", "revision": 2, "revocation": {"reason": "The proof invokes Yoshida Theorem 3.1 directly on a labelled multiset instance with repeated occurrences. In the cited source arXiv:1006.3368v2, Definition 2.2 defines an instance I=(V,P,w) where P is a set of constraints (a predicate applied to a variable sequence) with weights w_P assigned to each set element and a language Lambda=([q],s,t,w,mathcal P) bounding those weights; Definition 2.3 gives the bounded-degree oracle in that set/port model. F008's statement, by contrast, explicitly allows labeled constraint occurrences, including two occurrences with the same predicate and the same ordered tuple (v_1,...,v_k), and its type definition preserves multiplicities. For k\u003e=2, q\u003e=2, the main branch of the F008 proof deletes isolates and says \"Apply Theorem 3.1 to I^circ\" with unit weights. It neither merges parallel identical occurrences into one weighted constraint nor sets the Yoshida weight bound w to a fixed function of D (possible because degree\u003c=D implies multiplicity\u003c=D). Thus for a concrete instance such as n=k\u003e=2 with two identical occurrences C_1=C_2=(f,1,2,...,k), the cited theorem's hypotheses as stated are not established. The port-query/local-symmetrization step also needs an occurrence/weighted representation to traverse parallel copies correctly. This is a proof gap for exactly the repeated-occurrence cases promised by F008, not a counterexample to the statement. A likely repair is: merge identical ordered labelled occurrences into a simple weighted instance with weights in {1,...,D}, apply Yoshida with language weight bound w=D and s=k,t=D, observe normalized BLP and occurrence average are preserved under the merge, then assign the merged local value to each parallel occurrence and symmetrize over rooted types that record multiplicity/weight. Since that argument is absent, the published proof file is incomplete and an independent lifecycle review is requested.", "review": {"action": "revoke", "evidence_fact_ids": [], "expected_revisions": {"836b126b6bd6c200": 1}, "fact_id": "836b126b6bd6c200", "proof_checks": ["836b126b6bd6c200"], "reason": "The proof invokes Yoshida Theorem 3.1 directly on a labelled multiset instance with repeated occurrences. In the cited source arXiv:1006.3368v2, Definition 2.2 defines an instance I=(V,P,w) where P is a set of constraints (a predicate applied to a variable sequence) with weights w_P assigned to each set element and a language Lambda=([q],s,t,w,mathcal P) bounding those weights; Definition 2.3 gives the bounded-degree oracle in that set/port model. F008's statement, by contrast, explicitly allows labeled constraint occurrences, including two occurrences with the same predicate and the same ordered tuple (v_1,...,v_k), and its type definition preserves multiplicities. For k\u003e=2, q\u003e=2, the main branch of the F008 proof deletes isolates and says \"Apply Theorem 3.1 to I^circ\" with unit weights. It neither merges parallel identical occurrences into one weighted constraint nor sets the Yoshida weight bound w to a fixed function of D (possible because degree\u003c=D implies multiplicity\u003c=D). Thus for a concrete instance such as n=k\u003e=2 with two identical occurrences C_1=C_2=(f,1,2,...,k), the cited theorem's hypotheses as stated are not established. The port-query/local-symmetrization step also needs an occurrence/weighted representation to traverse parallel copies correctly. This is a proof gap for exactly the repeated-occurrence cases promised by F008, not a counterexample to the statement. A likely repair is: merge identical ordered labelled occurrences into a simple weighted instance with weights in {1,...,D}, apply Yoshida with language weight bound w=D and s=k,t=D, observe normalized BLP and occurrence average are preserved under the merge, then assign the merged local value to each parallel occurrence and symmetrize over rooted types that record multiplicity/weight. Since that argument is absent, the published proof file is incomplete and an independent lifecycle review is requested.", "replacement_id": null, "request_id": "redacted-id", "requested_by": "high7", "revoked": ["836b126b6bd6c200"], "run_id": "redacted-id", "verification": {"repair_hints": "", "verdict": "correct", "verification_report": {"critical_errors": [], "gaps": [], "summary": "Checked the review argument against the challenged proof and the actual cited version arXiv:1006.3368v2. Yoshida Definition 2.2 defines an instance (V,P,w) where P is a set of constraints, each described as a language predicate applied to a variable sequence, with one weight assigned to each set element; the language also has a maximum weight parameter. The challenged statement expressly allows labelled parallel constraint occurrences with the same predicate and the same ordered tuple. In the main branch k\u003e=2,q\u003e=2 the proof deletes isolates and applies Theorem 3.1 directly to I^circ with unit weights, asserting that Yoshida total weight is m and using a separate LP distribution mu_C for each occurrence. For an admissible target instance, for example q=k=D=2 with two identical occurrences on variables (1,2), the F008 hypotheses hold but the written proof supplies no conversion of that labelled multiset into a Yoshida instance: it neither merges the parallel pair into a single weighted constraint with weight 2 and weight bound at least 2 (or multiplicity at most D in general), nor gives another encoding respecting the oracle and LP variables. Thus a hypothesis needed for Theorem 3.1, and subsequently for the occurrence-wise port-query and symmetrization construction, is not established for all instances promised by F008. This is a material proof gap rather than a stylistic omission or a refutation of the statement. The review argument is therefore established and warrants withdrawal of certification."}}}, "review_root": "836b126b6bd6c200", "revoked_at": "2026-11-24T18:37:50.996687+00:00", "root": "836b126b6bd6c200"}, "status": "revoked", "title": "Bounded-degree local table estimates BLP for nonempty instances", "verification": {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-24T17:38:51.887472+00:00", "verifier": "independent-codex"}} -->
<a id="fact-836b126b6bd6c200"></a>
### F008 · Bounded-degree local table estimates BLP for nonempty instances [revoked]

<!-- hyra:body -->
Let $q,k,D$ be positive integers and let $\eta>0$. Let $\mathcal T_R(q,k,D)$ denote the finite set of rooted isomorphism types of radius $R$ in $k$-uniform hypergraphs of maximum degree at most $D$ whose edges are colored by predicates $f:[q]^k\to\{0,1\}$; the type preserves the root edge, edge colors, multiplicities of parallel edges, and the order of coordinates inside each edge.

There exist $R\in\mathbb N$ and a deterministic function $v:\mathcal T_R(q,k,D)\to[0,1]$, depending only on $q,k,D,\eta$, such that the following holds. Let $I$ be any finite nonempty CSP instance with alphabet $[q]$, arity $k$, and $m\ge1$ labeled constraint occurrences $C=(f_C,v_{C,1},\ldots,v_{C,k})$, where $v_{C,1},\ldots,v_{C,k}$ are pairwise distinct, repetitions of occurrences are allowed, and every variable has degree at most $D$. For $C\in I$, let $\operatorname{type}_R(I,C)\in\mathcal T_R(q,k,D)$ be the rooted radius-$R$ edge-neighborhood type of $C$. Let $\operatorname{BLP}(I)$ be the optimum of the basic LP with one distribution $\mu_v\in\Delta([q])$ for each variable and one distribution $\mu_C\in\Delta([q]^k)$ for each occurrence, subject to $\operatorname{marg}_{i}\mu_C=\mu_{v_{C,i}}$ for every occurrence $C$ and $i\in[k]$, maximizing $m^{-1}\sum_C\mathbb E_{\beta\sim\mu_C}f_C(\beta)$.

Then

$$
\left|
\frac1m\sum_{C\in I} v(\operatorname{type}_R(I,C))
-\operatorname{BLP}(I)
\right|\le \eta .
$$

Isolated variables are allowed, and $R,v$ are fixed before seeing $I$.
<!-- hyra:end-body -->

**Depends on:** none
**Proof:** [完整证明 / Full proof — F008](knowledge/proofs/836b126b6bd6c200.md)
**撤销原因 / Withdrawal reason:** The proof invokes Yoshida Theorem 3.1 directly on a labelled multiset instance with repeated occurrences. In the cited source arXiv:1006.3368v2, Definition 2.2 defines an instance I=(V,P,w) where P is a set of constraints (a predicate applied to a variable sequence) with weights w&#95;P assigned to each set element and a language Lambda=(&#91;q&#93;,s,t,w,mathcal P) bounding those weights; Definition 2.3 gives the bounded-degree oracle in that set/port model. F008's statement, by contrast, explicitly allows labeled constraint occurrences, including two occurrences with the same predicate and the same ordered tuple (v&#95;1,...,v&#95;k), and its type definition preserves multiplicities. For k&gt;=2, q&gt;=2, the main branch of the F008 proof deletes isolates and says "Apply Theorem 3.1 to I^circ" with unit weights. It neither merges parallel identical occurrences into one weighted constraint nor sets the Yoshida weight bound w to a fixed function of D (possible because degree&lt;=D implies multiplicity&lt;=D). Thus for a concrete instance such as n=k&gt;=2 with two identical occurrences C&#95;1=C&#95;2=(f,1,2,...,k), the cited theorem's hypotheses as stated are not established. The port-query/local-symmetrization step also needs an occurrence/weighted representation to traverse parallel copies correctly. This is a proof gap for exactly the repeated-occurrence cases promised by F008, not a counterexample to the statement. A likely repair is: merge identical ordered labelled occurrences into a simple weighted instance with weights in &#123;1,...,D&#125;, apply Yoshida with language weight bound w=D and s=k,t=D, observe normalized BLP and occurrence average are preserved under the merge, then assign the merged local value to each parallel occurrence and symmetrize over rooted types that record multiplicity/weight. Since that argument is absent, the published proof file is incomplete and an independent lifecycle review is requested.
该认证不可作为前提；撤销不等于证明命题为假。 / Certification withdrawn, not necessarily disproved.
**Intuition:** [直觉说明 / Intuition — F008](knowledge/notes/836b126b6bd6c200-intuition.md)
**Definitions:**
- `type_R(I,C)`: rooted isomorphism class of the edge-induced radius-R neighbourhood of constraint occurrence C, preserving constraint colors and ordered coordinates

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `836b126b6bd6c200`
**Verification:** {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-24T17:38:51.887472+00:00", "verifier": "independent-codex"}
**Revocation:** {"reason": "The proof invokes Yoshida Theorem 3.1 directly on a labelled multiset instance with repeated occurrences. In the cited source arXiv:1006.3368v2, Definition 2.2 defines an instance I=(V,P,w) where P is a set of constraints (a predicate applied to a variable sequence) with weights w_P assigned to each set element and a language Lambda=([q],s,t,w,mathcal P) bounding those weights; Definition 2.3 gives the bounded-degree oracle in that set/port model. F008's statement, by contrast, explicitly allows labeled constraint occurrences, including two occurrences with the same predicate and the same ordered tuple (v_1,...,v_k), and its type definition preserves multiplicities. For k\u003e=2, q\u003e=2, the main branch of the F008 proof deletes isolates and says \"Apply Theorem 3.1 to I^circ\" with unit weights. It neither merges parallel identical occurrences into one weighted constraint nor sets the Yoshida weight bound w to a fixed function of D (possible because degree\u003c=D implies multiplicity\u003c=D). Thus for a concrete instance such as n=k\u003e=2 with two identical occurrences C_1=C_2=(f,1,2,...,k), the cited theorem's hypotheses as stated are not established. The port-query/local-symmetrization step also needs an occurrence/weighted representation to traverse parallel copies correctly. This is a proof gap for exactly the repeated-occurrence cases promised by F008, not a counterexample to the statement. A likely repair is: merge identical ordered labelled occurrences into a simple weighted instance with weights in {1,...,D}, apply Yoshida with language weight bound w=D and s=k,t=D, observe normalized BLP and occurrence average are preserved under the merge, then assign the merged local value to each parallel occurrence and symmetrize over rooted types that record multiplicity/weight. Since that argument is absent, the published proof file is incomplete and an independent lifecycle review is requested.", "review": {"action": "revoke", "evidence_fact_ids": [], "expected_revisions": {"836b126b6bd6c200": 1}, "fact_id": "836b126b6bd6c200", "proof_checks": ["836b126b6bd6c200"], "reason": "The proof invokes Yoshida Theorem 3.1 directly on a labelled multiset instance with repeated occurrences. In the cited source arXiv:1006.3368v2, Definition 2.2 defines an instance I=(V,P,w) where P is a set of constraints (a predicate applied to a variable sequence) with weights w_P assigned to each set element and a language Lambda=([q],s,t,w,mathcal P) bounding those weights; Definition 2.3 gives the bounded-degree oracle in that set/port model. F008's statement, by contrast, explicitly allows labeled constraint occurrences, including two occurrences with the same predicate and the same ordered tuple (v_1,...,v_k), and its type definition preserves multiplicities. For k\u003e=2, q\u003e=2, the main branch of the F008 proof deletes isolates and says \"Apply Theorem 3.1 to I^circ\" with unit weights. It neither merges parallel identical occurrences into one weighted constraint nor sets the Yoshida weight bound w to a fixed function of D (possible because degree\u003c=D implies multiplicity\u003c=D). Thus for a concrete instance such as n=k\u003e=2 with two identical occurrences C_1=C_2=(f,1,2,...,k), the cited theorem's hypotheses as stated are not established. The port-query/local-symmetrization step also needs an occurrence/weighted representation to traverse parallel copies correctly. This is a proof gap for exactly the repeated-occurrence cases promised by F008, not a counterexample to the statement. A likely repair is: merge identical ordered labelled occurrences into a simple weighted instance with weights in {1,...,D}, apply Yoshida with language weight bound w=D and s=k,t=D, observe normalized BLP and occurrence average are preserved under the merge, then assign the merged local value to each parallel occurrence and symmetrize over rooted types that record multiplicity/weight. Since that argument is absent, the published proof file is incomplete and an independent lifecycle review is requested.", "replacement_id": null, "request_id": "redacted-id", "requested_by": "high7", "revoked": ["836b126b6bd6c200"], "run_id": "redacted-id", "verification": {"repair_hints": "", "verdict": "correct", "verification_report": {"critical_errors": [], "gaps": [], "summary": "Checked the review argument against the challenged proof and the actual cited version arXiv:1006.3368v2. Yoshida Definition 2.2 defines an instance (V,P,w) where P is a set of constraints, each described as a language predicate applied to a variable sequence, with one weight assigned to each set element; the language also has a maximum weight parameter. The challenged statement expressly allows labelled parallel constraint occurrences with the same predicate and the same ordered tuple. In the main branch k\u003e=2,q\u003e=2 the proof deletes isolates and applies Theorem 3.1 directly to I^circ with unit weights, asserting that Yoshida total weight is m and using a separate LP distribution mu_C for each occurrence. For an admissible target instance, for example q=k=D=2 with two identical occurrences on variables (1,2), the F008 hypotheses hold but the written proof supplies no conversion of that labelled multiset into a Yoshida instance: it neither merges the parallel pair into a single weighted constraint with weight 2 and weight bound at least 2 (or multiplicity at most D in general), nor gives another encoding respecting the oracle and LP variables. Thus a hypothesis needed for Theorem 3.1, and subsequently for the occurrence-wise port-query and symmetrization construction, is not established for all instances promised by F008. This is a material proof gap rather than a stylistic omission or a refutation of the statement. The review argument is therefore established and warrants withdrawal of certification."}}}, "review_root": "836b126b6bd6c200", "revoked_at": "2026-11-24T18:37:50.996687+00:00", "root": "836b126b6bd6c200"}

</details>
<!-- hyra:end -->

<!-- hyra:fact {"author": "high8", "created_at": "2026-11-24T19:47:03.536741+00:00", "display_id": "F012", "external_refs": [], "fact_id": "4e355a6c3f1a30d4", "glossary_introduces": {}, "intuition_path": "", "predecessors": [], "problem_id": "HYM127", "proof_path": "knowledge/proofs/4e355a6c3f1a30d4.md", "revision": 2, "revocation": {"reason": "Concrete statement defect: in the definition of the random split \\(D\\)-regularization, the published statement says the copied variable set is \\(\\{(v,e):v\\text{ nonisulated? no, nonisolated},\\,e\\in E(v)\\}\\). The phrase `nonisulated? no,` is an authoring artifact and makes the condition inside the set-builder non-well-formed. The proof begins by saying this should be read as \\(v\\) nonisolated, matching active F002, but a fact statement must stand alone rather than be repaired by a proof-side note. This is a request to revoke for a precise formal/wording defect only; it is not a claim that the mathematical proposition or proof is false. After an applied revoke I will resubmit the same all-arity theorem with the corrected definition and no proof-side repair note.", "review": {"action": "revoke", "evidence_fact_ids": [], "expected_revisions": {"4e355a6c3f1a30d4": 1}, "fact_id": "4e355a6c3f1a30d4", "proof_checks": ["4e355a6c3f1a30d4"], "reason": "Concrete statement defect: in the definition of the random split \\(D\\)-regularization, the published statement says the copied variable set is \\(\\{(v,e):v\\text{ nonisulated? no, nonisolated},\\,e\\in E(v)\\}\\). The phrase `nonisulated? no,` is an authoring artifact and makes the condition inside the set-builder non-well-formed. The proof begins by saying this should be read as \\(v\\) nonisolated, matching active F002, but a fact statement must stand alone rather than be repaired by a proof-side note. This is a request to revoke for a precise formal/wording defect only; it is not a claim that the mathematical proposition or proof is false. After an applied revoke I will resubmit the same all-arity theorem with the corrected definition and no proof-side repair note.", "replacement_id": null, "request_id": "redacted-id", "requested_by": "high8", "revoked": ["4e355a6c3f1a30d4"], "run_id": "redacted-id", "verification": {"repair_hints": "", "verdict": "correct", "verification_report": {"critical_errors": [], "gaps": [], "summary": "Fact-review mode: the challenged fact was treated as evidence only, not as a trusted premise. The review's central claim is directly confirmed by the stored record: the variable set appearing in the statement contains the literal condition 'v nonisulated? no, nonisolated', which is not a well-formed mathematical predicate and therefore does not by itself define the copied variable set. The stored proof immediately substitutes the corrected condition 'v nonisolated' and then reasons from that replacement. Thus the archived proof certifies an editorially repaired statement rather than the exact published statement; under the requirement that a fact statement be self-contained, this is a precise material defect in the certification. The review does not claim the repaired theorem is false and does not seek supersession, so the proposed revoke is appropriately limited to withdrawal of certification. The review argument is therefore established."}}}, "review_root": "4e355a6c3f1a30d4", "revoked_at": "2026-11-24T20:03:09.643085+00:00", "root": "4e355a6c3f1a30d4"}, "status": "revoked", "title": "Full-incidence exploration types simulate random split neighborhoods", "verification": {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-24T19:47:03.536741+00:00", "verifier": "independent-codex"}} -->
<a id="fact-4e355a6c3f1a30d4"></a>
### F012 · Full-incidence exploration types simulate random split neighborhoods [revoked]

<!-- hyra:body -->
Fix integers $k\ge1$, $D\ge1$, $r\ge1$, a finite color set $\Gamma$, and a real number $\eta>0$. If $\Gamma=\varnothing$, there is no nonempty $\Gamma$-colored instance and the assertion is vacuous; take $R=1$ and the empty kernel between the two empty type sets. Assume henceforth that $\Gamma\ne\varnothing$.

For a finite nonempty $\Gamma$-colored $k$-uniform hypergraph $\Phi=(H,f)$, write $V=V_H$, $E=E_H$, and $M_H(e,\ell)\in V$ for the $\ell$-th endpoint of $e$. Parallel edges are distinct elements of $E$, and each edge has $k$ distinct endpoints.

For $R\ge1$, define an $R$-exploration tree $T$ in $\Phi$ as follows. Let $[k]^{<R}$ be all words of length $<R$. Choose $j_T(\emptyset)$ uniformly from $E$. After $j_T(u)$ is chosen for $|u|<R-1$, for each $\ell\in[k]$ set

$$
v_T(u,\ell):=M_H(j_T(u),\ell)
$$

and choose $j_T(u,\ell)$ uniformly from $E(v_T(u,\ell))=\{e\in E:v_T(u,\ell)\text{ is an endpoint of }e\}$, independently over the words $(u,\ell)$ at the current depth. Let $H[T]$ be the subhypergraph with edge set $\{j_T(w):w\in[k]^{<R}\}$ and all endpoints of these edges. For $j\in E(H[T])$, put

$$
A_T(j):=\{w\in[k]^{<R}:j_T(w)=j\}.
$$

The depth-$R$ full exploration type of $T$ is the rooted ordered isomorphism class of $H[T]$ in which $j_T(\emptyset)$ is the root and each edge $j$ has color $(f(j),A_T(j))$. Let $\mathcal E_{R,\Gamma}$ be the finite set of all such types, and let $\operatorname{Rand-Exp-Type}_R(\Phi)$ be the law of the type of $T$.

For the random split $D$-regularization, independently for every nonisolated $v\in V$ and $b\in[D]$, choose a uniform permutation $\pi_{v,b}$ of $E(v)$. Let $\Phi_\Pi$ have edge set $E\times[D]$, variable set $\{(v,e):v\text{ nonisulated? no, nonisolated},\,e\in E(v)\}$, and, for $e=(v_1,\ldots,v_k)$ with $v_\ell=M_H(e,\ell)$,

$$
(e,b)=\bigl(f,(v_1,\pi_{v_1,b}(e)),\ldots,(v_k,\pi_{v_k,b}(e))\bigr),
$$

with copied color $f(e)$. For a rooted ordered colored $k$-uniform hypergraph $J$ and root edge $e_0$, let $\operatorname{Ball}_r(J,e_0)$ consist of all edges at incidence distance at most $2r$ from $e_0$, all vertices at incidence distance at most $2r+1$ from $e_0$, and all incidences among them, with inherited endpoint positions and colors. Let $\mathcal N_{D,r,\Gamma}$ be the finite set of rooted ordered isomorphism types $\operatorname{Ball}_r(J,e_0)$ for finite $\Gamma$-colored $k$-uniform hypergraphs $J$ of maximum degree at most $D$. Let $\operatorname{Red-Nbhd-Type}_{D,r}(\Phi)$ be the law obtained by sampling $\Pi$, then a uniform copied edge $(e,b)\in E\times[D]$, and then taking the type of $\operatorname{Ball}_r(\Phi_\Pi,(e,b))$.

Set

$$
S:=\sum_{s=0}^{r}(kD)^s+\sum_{s=0}^{r}k^{s+1}D^s,\qquad
M:=\left\lceil \frac{S^2}{\eta}\right\rceil,\qquad
R:=M+1 .
$$

Then there is a Markov kernel $Q:\mathcal E_{R,\Gamma}\to\Delta(\mathcal N_{D,r,\Gamma})$, fixed independently of $\Phi$, such that for every finite nonempty $\Phi$,

$$
\operatorname{TV}\!\left(Q_*\operatorname{Rand-Exp-Type}_R(\Phi),\operatorname{Red-Nbhd-Type}_{D,r}(\Phi)\right)\le\eta ,
$$

where $\operatorname{TV}(P,P')=\sup_{A\subseteq\mathcal N_{D,r,\Gamma}}|P(A)-P'(A)|$.
<!-- hyra:end-body -->

**Depends on:** none
**Proof:** [完整证明 / Full proof — F012](knowledge/proofs/4e355a6c3f1a30d4.md)
**撤销原因 / Withdrawal reason:** Concrete statement defect: in the definition of the random split $`D`$-regularization, the published statement says the copied variable set is $`\{(v,e):v\text{ nonisulated? no, nonisolated},\,e\in E(v)\}`$. The phrase &#96;nonisulated? no,&#96; is an authoring artifact and makes the condition inside the set-builder non-well-formed. The proof begins by saying this should be read as $`v`$ nonisolated, matching active F002, but a fact statement must stand alone rather than be repaired by a proof-side note. This is a request to revoke for a precise formal/wording defect only; it is not a claim that the mathematical proposition or proof is false. After an applied revoke I will resubmit the same all-arity theorem with the corrected definition and no proof-side repair note.
该认证不可作为前提；撤销不等于证明命题为假。 / Certification withdrawn, not necessarily disproved.

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `4e355a6c3f1a30d4`
**Verification:** {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-24T19:47:03.536741+00:00", "verifier": "independent-codex"}
**Revocation:** {"reason": "Concrete statement defect: in the definition of the random split \\(D\\)-regularization, the published statement says the copied variable set is \\(\\{(v,e):v\\text{ nonisulated? no, nonisolated},\\,e\\in E(v)\\}\\). The phrase `nonisulated? no,` is an authoring artifact and makes the condition inside the set-builder non-well-formed. The proof begins by saying this should be read as \\(v\\) nonisolated, matching active F002, but a fact statement must stand alone rather than be repaired by a proof-side note. This is a request to revoke for a precise formal/wording defect only; it is not a claim that the mathematical proposition or proof is false. After an applied revoke I will resubmit the same all-arity theorem with the corrected definition and no proof-side repair note.", "review": {"action": "revoke", "evidence_fact_ids": [], "expected_revisions": {"4e355a6c3f1a30d4": 1}, "fact_id": "4e355a6c3f1a30d4", "proof_checks": ["4e355a6c3f1a30d4"], "reason": "Concrete statement defect: in the definition of the random split \\(D\\)-regularization, the published statement says the copied variable set is \\(\\{(v,e):v\\text{ nonisulated? no, nonisolated},\\,e\\in E(v)\\}\\). The phrase `nonisulated? no,` is an authoring artifact and makes the condition inside the set-builder non-well-formed. The proof begins by saying this should be read as \\(v\\) nonisolated, matching active F002, but a fact statement must stand alone rather than be repaired by a proof-side note. This is a request to revoke for a precise formal/wording defect only; it is not a claim that the mathematical proposition or proof is false. After an applied revoke I will resubmit the same all-arity theorem with the corrected definition and no proof-side repair note.", "replacement_id": null, "request_id": "redacted-id", "requested_by": "high8", "revoked": ["4e355a6c3f1a30d4"], "run_id": "redacted-id", "verification": {"repair_hints": "", "verdict": "correct", "verification_report": {"critical_errors": [], "gaps": [], "summary": "Fact-review mode: the challenged fact was treated as evidence only, not as a trusted premise. The review's central claim is directly confirmed by the stored record: the variable set appearing in the statement contains the literal condition 'v nonisulated? no, nonisolated', which is not a well-formed mathematical predicate and therefore does not by itself define the copied variable set. The stored proof immediately substitutes the corrected condition 'v nonisolated' and then reasons from that replacement. Thus the archived proof certifies an editorially repaired statement rather than the exact published statement; under the requirement that a fact statement be self-contained, this is a precise material defect in the certification. The review does not claim the repaired theorem is false and does not seek supersession, so the proposed revoke is appropriately limited to withdrawal of certification. The review argument is therefore established."}}}, "review_root": "4e355a6c3f1a30d4", "revoked_at": "2026-11-24T20:03:09.643085+00:00", "root": "4e355a6c3f1a30d4"}

</details>
<!-- hyra:end -->
