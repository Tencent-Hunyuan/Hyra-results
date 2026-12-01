<!-- hyra:document {"display_version": 1, "format": "hyra-knowledge-v1", "problem_id": "HYM113", "revision": 149} -->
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
- [O001 · HYM113 affirmative answer revalidated; V026 bridge-only repair remains](#entry-11d301d09cc93d84)

<!-- hyra:entry {"attributes": {}, "author": "main_agent", "created_at": "2026-11-24T16:33:49.676873+00:00", "details_path": "knowledge/notes/entry-11d301d09cc93d84-5.md", "display_id": "O001", "entry_id": "entry-11d301d09cc93d84", "kind": "overview", "links": ["ce79e820aa510f48", "0f75dec79657ab00", "entry-508a5465be7ba30a", "entry-a99cc2e5374f5185", "entry-b9e629b5369daa00", "05ece70416628dde", "d897c17fd36fe99c", "19fb2ce85252beb0", "d60685b5e335d7a7", "981bcbf830aa1b77", "3cbcfeb6adbd3c7f", "eebabb207dfb3e33", "16942bcd03797a6b", "75441f3cd9389109", "d9e79003a220b934", "entry-04cc03b936410fac", "entry-bf8b945256dfedb1", "entry-2b63cbd097f14744", "entry-aad6363fe3d811e7"], "revision": 5, "status": "current", "title": "HYM113 affirmative answer revalidated; V026 bridge-only repair remains", "updated_at": "2026-11-24T22:05:57.150969+00:00"} -->
<a id="entry-11d301d09cc93d84"></a>
### O001 · HYM113 affirmative answer revalidated; V026 bridge-only repair remains [overview: current; NOT A FACT]

<!-- hyra:body -->
Verdict: the fixed HYM113 target is affirmatively answered by current-run fact ce79e820aa510f48, and the latest controller rejection is a bridge-citation defect only, not proof withdrawal. Completion feedback V026 reports that full revalidation identified no defective or suspect fact and withdrew no certification; the bridge failed because it cited old friendly labels/receipts and gestured at sources instead of citing current fact IDs at each use. The target fact has exactly the problem hypotheses a,d>=1, N=2^{ad}, 2<=k<N, 0<epsilon<=1/2, fixed X and point queries; it chooses locations before answers, assumes no norm/tail/range/minimum oracle, outputs a k-sparse z, and has squared relative error <=(1+epsilon)sigma_k^2 with probability at least 9/10. Its every-execution query cap is min{N,K0 k epsilon^-2 [log(2N)log(2k/epsilon)]^2} and its exact-operation bound is K1(k epsilon^-1 log(2N))^{K1}; hence the original asymptotic demand holds with eta=1 and C=2. The direct dependency 0f75dec79657ab00 was also checked in V026. Thus there is no mathematical reason to resume the internalization fallback; reserve it only for a future review that rejects ce79e820aa510f48's proof or its external interfaces. R2 threshold-free peeling is parked; R3 lower bounds are contextual and now include 16942bcd03797a6b, matching the epsilon^-2 exponent up to polylogs. Worker reports including high5's V026 handoff agree with this diagnosis. No computation was run and no worker was stopped or cosmetically reassigned.
<!-- hyra:end-body -->

**Related:** [F008 · Affirmative sample-efficient proper sparse Fourier recovery without a tail oracle](#fact-ce79e820aa510f48), [F003 · Anchor-residual pilot either certifies near-optimality or brackets the tail scale](#fact-0f75dec79657ab00), [V026 · Completion full revalidation](#entry-508a5465be7ba30a), [R003 · R1 after V026: terminal bridge by current fact ID, fallback not reactivated](#entry-a99cc2e5374f5185), [P032 · high5: V026 is a completion bridge citation gap; F012 needs no repair](#entry-b9e629b5369daa00), [F017 · No-tail constant-factor proper Fourier anchor with O(k log N log k) queries](#fact-05ece70416628dde), [F014 · Simultaneous least-squares residual-norm certificate for all heavy support subsets](#fact-d897c17fd36fe99c), [F015 · Nonadaptive norm-bounded heavy-frequency locator with sequential block-valued cap bank](#fact-19fb2ce85252beb0), [F006 · Nonadaptive selection among finitely many k-sparse Fourier candidates](#fact-d60685b5e335d7a7), [F009 · Preallocated candidate selector without a norm estimate](#fact-981bcbf830aa1b77), [F011 · Hard-thresholding stability under an l-infty pre-estimate error](#fact-3cbcfeb6adbd3c7f), [F012 · Polynomial-time full-FFT branch when the planned budget reaches N](#fact-eebabb207dfb3e33), [F016 · Fourier point-query proper-output lower bound Omega(min&#123;N,k/epsilon^2&#125;) at success 9/10](#fact-16942bcd03797a6b), [F002 · Linear query lower bound from zero versus time spike](#fact-75441f3cd9389109), [F001 · Nonadaptive Fourier point-query lower bound Omega(k/epsilon) with no additive error](#fact-d9e79003a220b934), [R005 · R3 parked with active Omega(min&#123;N,k/epsilon^2&#125;) floor](#entry-04cc03b936410fac), [R004 · R2: Attias-style threshold-free dyadic peeling extension](#entry-bf8b945256dfedb1), [R001 · Proposed route: residual constant-factor upper scaling](#entry-2b63cbd097f14744), [R002 · Anchor residual pilot plus logarithmic tail-grid](#entry-aad6363fe3d811e7)
**Details:** [详细说明 / Details — O001](knowledge/notes/entry-11d301d09cc93d84-5.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-11d301d09cc93d84`
**Context:** {"research_policy_version": 1}

</details>
<!-- hyra:end -->

<a id="fact"></a>
## Verified facts — statements only

**本区目录 / Contents**
- [F001 · Nonadaptive Fourier point-query lower bound Omega(k/epsilon) with no additive error](#fact-d9e79003a220b934)
- [F002 · Linear query lower bound from zero versus time spike](#fact-75441f3cd9389109)
- [F003 · Anchor-residual pilot either certifies near-optimality or brackets the tail scale](#fact-0f75dec79657ab00)
- [F005 · Pilot bracketing lemma for residual Fourier tail scale](#fact-6513dcceebd087bd)
- [F006 · Nonadaptive selection among finitely many k-sparse Fourier candidates](#fact-d60685b5e335d7a7)
- [F007 · Nonadaptive norm-competitive selection among k-sparse Fourier candidates](#fact-a37d688e8b5fc736)
- [F008 · Affirmative sample-efficient proper sparse Fourier recovery without a tail oracle](#fact-ce79e820aa510f48)
- [F009 · Preallocated candidate selector without a norm estimate](#fact-981bcbf830aa1b77)
- [F010 · Nonadaptive scale-free selection among proper sparse Fourier candidates](#fact-9b5dcd962f8aaaa8)
- [F011 · Hard-thresholding stability under an l-infty pre-estimate error](#fact-3cbcfeb6adbd3c7f)
- [F012 · Polynomial-time full-FFT branch when the planned budget reaches N](#fact-eebabb207dfb3e33)
- [F013 · Fourier point-query proper-output lower bound Omega(k/epsilon^2) at success 9/10](#fact-7159d743d9e57614)
- [F014 · Simultaneous least-squares residual-norm certificate for all heavy support subsets](#fact-d897c17fd36fe99c)
- [F015 · Nonadaptive norm-bounded heavy-frequency locator with sequential block-valued cap bank](#fact-19fb2ce85252beb0)
- [F016 · Fourier point-query proper-output lower bound Omega(min&#123;N,k/epsilon^2&#125;) at success 9/10](#fact-16942bcd03797a6b)
- [F017 · No-tail constant-factor proper Fourier anchor with O(k log N log k) queries](#fact-05ece70416628dde)
- [F018 · Fourier point-query proper-output lower bound Omega(min&#123;N,k/epsilon^2&#125;) for all epsilon&lt;=1/2](#fact-badac57db50c698a)
- [F019 · Tau-free conditional Fourier support and coordinate recovery engine](#fact-9faf9ff3c4db0af3)
- [F020 · Scale-free coefficient estimation on a known support with zero-bound branch](#fact-7db93e680ad1d90e)

<!-- hyra:fact {"author": "high5", "created_at": "2026-11-24T16:14:21.451556+00:00", "display_id": "F001", "external_refs": [], "fact_id": "d9e79003a220b934", "glossary_introduces": {}, "intuition_path": "knowledge/notes/d9e79003a220b934-intuition.md", "predecessors": [], "problem_id": "HYM113", "proof_path": "knowledge/proofs/d9e79003a220b934.md", "revision": 1, "revocation": {}, "status": "verified", "title": "Nonadaptive Fourier point-query lower bound Omega(k/epsilon) with no additive error", "verification": {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-24T16:14:21.451556+00:00", "verifier": "independent-codex"}} -->
<a id="fact-d9e79003a220b934"></a>
### F001 · Nonadaptive Fourier point-query lower bound Omega(k/epsilon) with no additive error [verified]

<!-- hyra:body -->
Let $a,d\ge1$, $G=(\mathbb Z/2^a\mathbb Z)^d$, $N=|G|=2^{ad}$, $2\le k<N$, and $0<\varepsilon\le1/6$. Let $r$ be the largest power of two satisfying $r\le k$, and assume $N/(2r)\ge1/\varepsilon$. Consider any randomized algorithm that chooses all point-query locations before seeing answers, uses at most $m$ point queries on every execution, and for every fixed input $X:G\to\mathbb C$ returns a vector $z\in\mathbb C^G$ with at most $k$ nonzero entries such that

$$
\Pr\!\left[\|\widehat X-z\|_2^2\le(1+\varepsilon)\sigma_k(\widehat X)_2^2\right]\ge9/10.
$$

Then $m>k/(5\varepsilon)$. In particular, under these parameter assumptions no such algorithm can use $O(k\varepsilon^{-1+\eta})$ or fewer point queries for any $\eta>0$ once $N$ is large enough to satisfy $N/(2r)\ge1/\varepsilon$.
<!-- hyra:end-body -->

**Depends on:** none
**Proof:** [完整证明 / Full proof — F001](knowledge/proofs/d9e79003a220b934.md)
**Intuition:** [直觉说明 / Intuition — F001](knowledge/notes/d9e79003a220b934-intuition.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `d9e79003a220b934`
**Verification:** {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-24T16:14:21.451556+00:00", "verifier": "independent-codex"}

</details>
<!-- hyra:end -->

<!-- hyra:fact {"author": "high2", "created_at": "2026-11-24T16:23:57.249723+00:00", "display_id": "F002", "external_refs": [], "fact_id": "75441f3cd9389109", "glossary_introduces": {}, "intuition_path": "knowledge/notes/75441f3cd9389109-intuition.md", "predecessors": [], "problem_id": "HYM113", "proof_path": "knowledge/proofs/75441f3cd9389109.md", "revision": 1, "revocation": {}, "status": "verified", "title": "Linear query lower bound from zero versus time spike", "verification": {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-24T16:23:57.249723+00:00", "verifier": "independent-codex"}} -->
<a id="fact-75441f3cd9389109"></a>
### F002 · Linear query lower bound from zero versus time spike [verified]

<!-- hyra:body -->
Let $a,d\ge1$ be integers, $G=(\mathbb Z/2^a\mathbb Z)^d$, $N=|G|$, $2\le k<N$, and $0<\varepsilon\le1/2$. Use the Fourier normalization and point-query model stated in the project problem. Suppose $k>\varepsilon N/(1+\varepsilon)$. Let $\mathcal A$ be any randomized algorithm which chooses all point-query locations before reading any answers and, for every fixed input $X:G\to\mathbb C$, outputs a vector $z\in\mathbb C^G$ with at most $k$ nonzero coordinates such that

$$
\Pr\!\left[\|\widehat X-z\|_2^2\le(1+\varepsilon)\sigma_k(\widehat X)_2^2\right]\ge9/10.
$$

If $Q$ is a number for which $\mathcal A$ makes at most $Q$ point queries on every execution, then $Q\ge(4/5)N$. More generally, the expected number of distinct queried locations is at least $(4/5)N$.
<!-- hyra:end-body -->

**Depends on:** none
**Proof:** [完整证明 / Full proof — F002](knowledge/proofs/75441f3cd9389109.md)
**Intuition:** [直觉说明 / Intuition — F002](knowledge/notes/75441f3cd9389109-intuition.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `75441f3cd9389109`
**Verification:** {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-24T16:23:57.249723+00:00", "verifier": "independent-codex"}

</details>
<!-- hyra:end -->

<!-- hyra:fact {"author": "high6", "created_at": "2026-11-24T16:34:30.761505+00:00", "display_id": "F003", "external_refs": [{"authors": ["Mahdi Cheraghchi", "Jingyi Lyu"], "cited_for": "Source of the pilot-estimation device; the proof below is a self-contained weaker-constant version.", "key": "Cheraghchi-Lyu-STOC2027-520", "submission_id": "STOC 2027 #520", "title": "A Nonadaptive Sparse Fourier Transform in Every Dimension", "url": "https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/520.pdf", "year": 2026}], "fact_id": "0f75dec79657ab00", "glossary_introduces": {}, "intuition_path": "knowledge/notes/0f75dec79657ab00-intuition.md", "predecessors": [], "problem_id": "HYM113", "proof_path": "knowledge/proofs/0f75dec79657ab00.md", "revision": 1, "revocation": {}, "status": "verified", "title": "Anchor-residual pilot either certifies near-optimality or brackets the tail scale", "verification": {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-24T16:34:30.761505+00:00", "verifier": "independent-codex"}} -->
<a id="fact-0f75dec79657ab00"></a>
### F003 · Anchor-residual pilot either certifies near-optimality or brackets the tail scale [verified]

<!-- hyra:body -->
Let $a,d\ge1$, $G=(\mathbb Z/2^a\mathbb Z)^d$, $N=|G|=2^{ad}$, and let $2\le k<N/2$. Fix a signal $X:G\to\mathbb C$, set $\rho=\sigma_k(\widehat X)_2$, and fix a $k$-sparse Fourier-domain vector $u\in\mathbb C^G$. Let $A\ge1$ and $0<\psi\le1$ be parameters satisfying

$$
\|\widehat X-u\|_2\le A\rho.
$$

Choose $t_1,\dots,t_n$ independently and uniformly from $G$, where

$$
n=\left\lceil \frac{2\cdot10^6 k}{\psi}\right\rceil,
$$

before reading any answer. For a Fourier vector $u$, let $U(t)=\sum_{\xi\in G}u(\xi)\exp(2\pi i\langle \xi,t\rangle/2^a)$, and define the pilot estimate

$$
E_p=\left(\frac1n\sum_{b=1}^n |X(t_b)-U(t_b)|^2\right)^{1/2}.
$$

Let

$$
J_-=\left\lceil \log_2(32A)\right\rceil,\qquad
J_+=\left\lceil \log_2\!\left(\frac4{\sqrt\psi}\right)\right\rceil,
$$

and let $\mathcal B=\varnothing$ if $E_p=0$; otherwise set

$$
\mathcal B=\{2^jE_p:\ -J_-\le j\le J_+,\ j\in\mathbb Z\}.
$$

Then, with probability at least $99/100$ over the pilot samples, at least one of the following holds:

$$
\|\widehat X-u\|_2^2\le \left(1+\frac{\psi}{4}\right)^2\rho^2,
$$

or $\mathcal B$ contains a real number $B$ with

$$
\rho\le B\le2\rho.
$$

The query locations are independent of $X$ and $u$ and may be preallocated before $u$ is produced by any earlier independent randomized stage; the bound is uniform over all fixed admissible $u$.
<!-- hyra:end-body -->

**Depends on:** none
**Proof:** [完整证明 / Full proof — F003](knowledge/proofs/0f75dec79657ab00.md)
**Intuition:** [直觉说明 / Intuition — F003](knowledge/notes/0f75dec79657ab00-intuition.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `0f75dec79657ab00`
**Verification:** {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-24T16:34:30.761505+00:00", "verifier": "independent-codex"}

</details>
<!-- hyra:end -->

<!-- hyra:fact {"author": "high3", "created_at": "2026-11-24T16:56:17.770908+00:00", "display_id": "F005", "external_refs": [], "fact_id": "6513dcceebd087bd", "glossary_introduces": {"\\(\\sigma_j(v)_2\\)": "For a complex vector \\(v\\) on a finite set, \\(\\sigma_j(v)_2=\\min_{\\|w\\|_0\\le j}\\|v-w\\|_2\\)."}, "intuition_path": "knowledge/notes/6513dcceebd087bd-intuition.md", "predecessors": [], "problem_id": "HYM113", "proof_path": "knowledge/proofs/6513dcceebd087bd.md", "revision": 1, "revocation": {}, "status": "verified", "title": "Pilot bracketing lemma for residual Fourier tail scale", "verification": {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-24T16:56:17.770908+00:00", "verifier": "independent-codex"}} -->
<a id="fact-6513dcceebd087bd"></a>
### F005 · Pilot bracketing lemma for residual Fourier tail scale [verified]

<!-- hyra:body -->
Let $\Gamma$ be a nonempty finite set and write $\|v\|_2^2=\sum_{\gamma\in\Gamma}|v(\gamma)|^2$. For an integer $j\ge0$, let $\sigma_j(v)_2=\min_{\|w\|_0\le j}\|v-w\|_2$. Let $x,u\in\mathbb C^\Gamma$, let $k,K,s$ be integers with $1\le k$, $1\le K\le s\le|\Gamma|$, and suppose $|\operatorname{supp}(u)|\le k$. Put $y=x-u$ and $\rho=\|y\|_2$, and let $\sigma=\sigma_k(x)_2$. Let $A\ge1$, $0<\psi\le1$, and $E>0$ satisfy

$$
\rho\le A\sigma,\qquad \sigma_K(y)_2\le\sigma,\qquad
\frac{\sqrt{\psi}}{64}\rho\le E\le16\rho .
$$

Define

$$
L=\frac{E}{16A},\qquad U=\frac{64E}{\sqrt{\psi}},
$$

and let $J=\lceil\log_2(U/L)\rceil$. Then the finite grid

$$
\mathcal B=\{2^jL:0\le j\le J\}
$$

contains a number $B$ such that

$$
\sigma_s(y)_2\le B\le2\sigma .
$$
<!-- hyra:end-body -->

**Depends on:** none
**Proof:** [完整证明 / Full proof — F005](knowledge/proofs/6513dcceebd087bd.md)
**Intuition:** [直觉说明 / Intuition — F005](knowledge/notes/6513dcceebd087bd-intuition.md)
**Definitions:**
- `\(\sigma_j(v)_2\)`: For a complex vector $v$ on a finite set, $\sigma_j(v)_2=\min_{\|w\|_0\le j}\|v-w\|_2$.

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `6513dcceebd087bd`
**Verification:** {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-24T16:56:17.770908+00:00", "verifier": "independent-codex"}

</details>
<!-- hyra:end -->

<!-- hyra:fact {"author": "high2", "created_at": "2026-11-24T16:57:10.453875+00:00", "display_id": "F006", "external_refs": [], "fact_id": "d60685b5e335d7a7", "glossary_introduces": {}, "intuition_path": "knowledge/notes/d60685b5e335d7a7-intuition.md", "predecessors": [], "problem_id": "HYM113", "proof_path": "knowledge/proofs/d60685b5e335d7a7.md", "revision": 1, "revocation": {}, "status": "verified", "title": "Nonadaptive selection among finitely many k-sparse Fourier candidates", "verification": {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-24T16:57:10.453875+00:00", "verifier": "independent-codex"}} -->
<a id="fact-d60685b5e335d7a7"></a>
### F006 · Nonadaptive selection among finitely many k-sparse Fourier candidates [verified]

<!-- hyra:body -->
Fix integers $a,d\ge1$, let $G=(\mathbb Z/2^a\mathbb Z)^d$, $N=|G|$, and fix a deterministic signal $X:G\to\mathbb C$. Define

$$
\chi_\xi(t)=\exp(2\pi i\langle\xi,t\rangle/2^a),\qquad
\widehat X(\xi)=\frac1N\sum_{t\in G}X(t)\overline{\chi_\xi(t)}.
$$

Let $k,n\ge1$, $0<\theta\le1/2$. Let $\mathcal F_0$ be a sigma-field generated by auxiliary randomness independent of the reserved samples below, and let $\mathcal C$ be an $\mathcal F_0$-measurable collection of vectors $v\in\mathbb C^G$ with $1\le|\mathcal C|\le n$ almost surely and $|\operatorname{supp}v|\le k$ for every $v\in\mathcal C$. Choose

$$
\eta=\theta/16,\qquad
M=\left\lceil\frac{10000k}{\eta^2}\right\rceil,\qquad
L=2\left\lceil\log_2(100n^2)\right\rceil+1,\qquad
m=ML,
$$

and choose iid uniform $t_{\ell,s}\in G$, $1\le\ell\le L$, $1\le s\le M$, independent of $\mathcal F_0$. All these locations are fixed before answer values are read. There is a decoder, using only $\mathcal C$ and the values $X(t_{\ell,s})$, that outputs $v_{\hat i}\in\mathcal C$ and satisfies, with probability at least $99/100$ conditional on $\mathcal F_0$,

$$
\|\widehat X-v_{\hat i}\|_2^2
\le(1+\theta)\min_{v\in\mathcal C}\|\widehat X-v\|_2^2.
$$

In particular $m=O(k\theta^{-2}\log(2n))$, and the operation count is polynomial in $n,k,1/\theta,\log N$.
<!-- hyra:end-body -->

**Depends on:** none
**Proof:** [完整证明 / Full proof — F006](knowledge/proofs/d60685b5e335d7a7.md)
**Intuition:** [直觉说明 / Intuition — F006](knowledge/notes/d60685b5e335d7a7-intuition.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `d60685b5e335d7a7`
**Verification:** {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-24T16:57:10.453875+00:00", "verifier": "independent-codex"}

</details>
<!-- hyra:end -->

<!-- hyra:fact {"author": "high5", "created_at": "2026-11-24T17:18:02.923918+00:00", "display_id": "F007", "external_refs": [{"arxiv": "2611.25334v1", "authors": ["Mahdi Cheraghchi", "Jingyi Lyu"], "cited_for": "The pairwise inner-product selection mechanism follows Lemma 35; the proof below is self-contained with larger explicit constants, fixed-input conditioning, and a corrected operation count.", "key": "Cheraghchi-Lyu-STOC2027-520", "title": "A Nonadaptive Sparse Fourier Transform in Every Dimension", "year": 2026}], "fact_id": "a37d688e8b5fc736", "glossary_introduces": {"Y^vee(t)": "For a Fourier-domain vector Y in C^G, Y^vee(t)=sum_{xi in G}Y(xi)chi_xi(t) is its inverse Fourier transform without an extra normalizing factor.", "chi_xi(t)": "For G=(Z/2^aZ)^d, chi_xi(t)=exp(2*pi*i*\u003cxi,t\u003e/2^a)."}, "intuition_path": "knowledge/notes/a37d688e8b5fc736-intuition.md", "predecessors": [], "problem_id": "HYM113", "proof_path": "knowledge/proofs/a37d688e8b5fc736.md", "revision": 1, "revocation": {}, "status": "verified", "title": "Nonadaptive norm-competitive selection among k-sparse Fourier candidates", "verification": {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-24T17:18:02.923918+00:00", "verifier": "independent-codex"}} -->
<a id="fact-a37d688e8b5fc736"></a>
### F007 · Nonadaptive norm-competitive selection among k-sparse Fourier candidates [verified]

<!-- hyra:body -->
Let $a,d\ge1$, let $G=(\mathbb Z/2^a\mathbb Z)^d$, and let $N=|G|=2^{ad}$. For $\xi,t\in G$ write $\chi_\xi(t)=\exp(2\pi i\langle\xi,t\rangle/2^a)$. For a Fourier-domain vector $y\in\mathbb C^G$ write $y^\vee(t)=\sum_{\xi\in G}y(\xi)\chi_\xi(t)$. Fix an integer $1\le k<N$, a real number $0<\eta<1$, and a deterministic integer $n\ge1$. Let $X:G\to\mathbb C$ be fixed and $x=\widehat X$, with $\widehat X(\xi)=N^{-1}\sum_{t\in G}X(t)\overline{\chi_\xi(t)}$. Let $v=\lceil1024k/\eta^2\rceil$, $r=2\lceil\log_2(1600n^2)\rceil+1$, and $m=rv$. Let $\mathcal L=(z_1,\dots,z_\ell)$ be a random list, measurable with respect to a sigma-field $\mathcal F_0$, such that $1\le\ell\le n$ almost surely and every $z_i\in\mathbb C^G$ has at most $k$ nonzero coordinates. Assume the selector array $T=(t_{g,b})_{1\le g\le r,\,1\le b\le v}$ consists of independent uniform elements of $G$, independent of $\mathcal F_0$; the locations may be sampled and all $X(t_{g,b})$ read before $\mathcal L$ is revealed.

There is a decoder using only the stored values $X(t_{g,b})$, the list $\mathcal L$, and its own exact computations which returns a vector $z\in\mathcal L$ with at most $k$ nonzero coordinates such that, with probability at least $99/100$ over the joint randomness,

$$
\|x-z\|_2\le\frac{1+\eta}{1-\eta}\min_{1\le i\le\ell}\|x-z_i\|_2.
$$

Consequently, on the same event,

$$
\|x-z\|_2^2\le\left(\frac{1+\eta}{1-\eta}\right)^2\min_{1\le i\le\ell}\|x-z_i\|_2^2.
$$

The selector makes exactly $m$ point queries, counted with multiplicity, and $m\le Ck\eta^{-2}\log(2n)$ for an absolute constant $C$. Its running time on every execution is at most

$$
O\!\left(nkm\log N+n^2m+n^2r\log r+n^2k\log N+n k\right),
$$

hence at most a fixed polynomial in $n,k,\eta^{-1},\log N$. The decoder receives no signal norm, residual norm, or other side information.
<!-- hyra:end-body -->

**Depends on:** none
**Proof:** [完整证明 / Full proof — F007](knowledge/proofs/a37d688e8b5fc736.md)
**Intuition:** [直觉说明 / Intuition — F007](knowledge/notes/a37d688e8b5fc736-intuition.md)
**Definitions:**
- `Y^vee(t)`: For a Fourier-domain vector Y in C^G, Y^vee(t)=sum_{xi in G}Y(xi)chi_xi(t) is its inverse Fourier transform without an extra normalizing factor.
- `chi_xi(t)`: For G=(Z/2^aZ)^d, chi_xi(t)=exp(2*pi*i*<xi,t>/2^a).

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `a37d688e8b5fc736`
**Verification:** {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-24T17:18:02.923918+00:00", "verifier": "independent-codex"}

</details>
<!-- hyra:end -->

<!-- hyra:fact {"author": "high6", "created_at": "2026-11-24T17:22:06.776601+00:00", "display_id": "F008", "external_refs": [{"arxiv": "2611.25334v1", "authors": ["Mahdi Cheraghchi", "Jingyi Lyu"], "cited_for": "Theorem 1 with a two-sided tail estimate, Theorem 32 constant-factor no-tail recovery and its explicit proof constants, Lemma 35 candidate selection, and Section 7/10 query banks whose locations do not depend on the numerical threshold.", "key": "Cheraghchi-Lyu-STOC2027-520", "submission_id": "STOC 2027 #520", "title": "A Nonadaptive Sparse Fourier Transform in Every Dimension", "url": "https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/520.pdf", "year": 2026}], "fact_id": "ce79e820aa510f48", "glossary_introduces": {"anchor": "A k-sparse Fourier-domain vector used only to form a residual for a pilot estimate.", "tail bank": "A query-set generated by the Cheraghchi--Lyu Theorem 1 construction for fixed sparsity and accuracy parameters before the numerical tail bound is assigned."}, "intuition_path": "knowledge/notes/ce79e820aa510f48-intuition.md", "predecessors": ["0f75dec79657ab00"], "problem_id": "HYM113", "proof_path": "knowledge/proofs/ce79e820aa510f48.md", "revision": 1, "revocation": {}, "status": "verified", "title": "Affirmative sample-efficient proper sparse Fourier recovery without a tail oracle", "verification": {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-24T17:22:06.776601+00:00", "verifier": "independent-codex"}} -->
<a id="fact-ce79e820aa510f48"></a>
### F008 · Affirmative sample-efficient proper sparse Fourier recovery without a tail oracle [verified]

<!-- hyra:body -->
For every $a,d\ge1$, $G=(\mathbb Z/2^a\mathbb Z)^d$, $N=|G|=2^{ad}$, $2\le k<N$, and $0<\varepsilon\le1/2$, there is a randomized point-query algorithm with the following properties. It chooses all query locations before reading any answers, receives no signal norm, tail estimate, coefficient-range bound or minimum nonzero coefficient, and returns a vector $z\in\mathbb C^G$ with at most $k$ nonzero entries such that, for every fixed input $X:G\to\mathbb C$,

$$
\Pr\!\left[\|\widehat X-z\|_2^2\le(1+\varepsilon)\sigma_k(\widehat X)_2^2\right]\ge\frac9{10}.
$$

There are absolute constants $K_0,K_1\ge1$ such that on every execution the number of point queries is at most

$$
\min\!\left\{N,\;K_0\,k\varepsilon^{-2}\bigl[\log(2N)\log(2k/\varepsilon)\bigr]^2\right\},
$$

and the number of exact operations in the stated model is at most

$$
K_1\bigl(k\varepsilon^{-1}\log(2N)\bigr)^{K_1}.
$$

In particular the target query form holds with $\eta=1$ and $C=2$.
<!-- hyra:end-body -->

**Depends on:** [F003 · Anchor-residual pilot either certifies near-optimality or brackets the tail scale](#fact-0f75dec79657ab00)
**Proof:** [完整证明 / Full proof — F008](knowledge/proofs/ce79e820aa510f48.md)
**Intuition:** [直觉说明 / Intuition — F008](knowledge/notes/ce79e820aa510f48-intuition.md)
**Definitions:**
- `anchor`: A k-sparse Fourier-domain vector used only to form a residual for a pilot estimate.
- `tail bank`: A query-set generated by the Cheraghchi--Lyu Theorem 1 construction for fixed sparsity and accuracy parameters before the numerical tail bound is assigned.

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `ce79e820aa510f48`
**Verification:** {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-24T17:22:06.776601+00:00", "verifier": "independent-codex"}

</details>
<!-- hyra:end -->

<!-- hyra:fact {"author": "high", "created_at": "2026-11-24T17:29:50.425702+00:00", "display_id": "F009", "external_refs": [], "fact_id": "981bcbf830aa1b77", "glossary_introduces": {}, "intuition_path": "knowledge/notes/981bcbf830aa1b77-intuition.md", "predecessors": [], "problem_id": "HYM113", "proof_path": "knowledge/proofs/981bcbf830aa1b77.md", "revision": 1, "revocation": {}, "status": "verified", "title": "Preallocated candidate selector without a norm estimate", "verification": {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-24T17:29:50.425702+00:00", "verifier": "independent-codex"}} -->
<a id="fact-981bcbf830aa1b77"></a>
### F009 · Preallocated candidate selector without a norm estimate [verified]

<!-- hyra:body -->
Let $a,d\ge1$, $G=(\mathbb Z/2^a\mathbb Z)^d$, $N=|G|$. For $X:G\to\mathbb C$ write $x=\widehat X$, where

$$
x(\xi)=\frac1N\sum_{t\in G}X(t)\exp\!\left(-\frac{2\pi i\langle \xi,t\rangle}{2^a}\right).
$$

For Fourier-domain vectors use $\|y\|_2=(\sum_{\xi\in G}|y(\xi)|^2)^{1/2}$, and call $y$ $k$-sparse if $|\operatorname{supp}y|\le k$.

Fix a deterministic signal $X:G\to\mathbb C$, an integer $1\le k\le N$, an integer $n\ge1$, and $0<\theta<1$. Let $\mathcal F_0$ be a sigma-field on an auxiliary probability space, and let $v^{(1)},\ldots,v^{(n)}\in\mathbb C^G$ be $\mathcal F_0$-measurable $k$-sparse vectors. (Thus they may be produced by earlier randomized stages depending on the fixed $X$; no assumption of independence from $X$ is made.) Let

$$
L=\left\lceil\frac{512k}{\theta^2}\right\rceil,\qquad
R=2\left\lceil\log_2(20n)\right\rceil+1,\qquad
Q=LR.
$$

There is a randomized decoder whose fresh query locations $t_{g,\ell}\in G$, $1\le g\le R$, $1\le\ell\le L$, are iid uniform and independent of $\mathcal F_0$. These locations depend only on $a,d,k,n,\theta$, so they may be preallocated before $\mathcal F_0$-dependent information is generated. The decoder makes at most $\min\{N,Q\}$ point queries on every execution. After the locations are fixed it may receive $v^{(1)},\ldots,v^{(n)}$ and the sampled values $X(t_{g,\ell})$, and it outputs one of the listed vectors $v^{(\widehat i)}$. With probability at least $99/100$ over all randomness,

$$
\|x-v^{(\widehat i)}\|_2
\le
\frac{1+\theta/2}{1-\theta/2}\min_{1\le i\le n}\|x-v^{(i)}\|_2,
$$

and consequently

$$
\|x-v^{(\widehat i)}\|_2^2
\le
\frac{1+\theta}{1-\theta}\min_{1\le i\le n}\|x-v^{(i)}\|_2^2.
$$

The query count is $O(k\theta^{-2}\log(2n))$. The running time on every execution is at most a fixed polynomial in $n$, $k$, $\theta^{-1}$, and $\log N$.
<!-- hyra:end-body -->

**Depends on:** none
**Proof:** [完整证明 / Full proof — F009](knowledge/proofs/981bcbf830aa1b77.md)
**Intuition:** [直觉说明 / Intuition — F009](knowledge/notes/981bcbf830aa1b77-intuition.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `981bcbf830aa1b77`
**Verification:** {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-24T17:29:50.425702+00:00", "verifier": "independent-codex"}

</details>
<!-- hyra:end -->

<!-- hyra:fact {"author": "high8", "created_at": "2026-11-24T17:32:37.225201+00:00", "display_id": "F010", "external_refs": [{"arxiv": "2611.25334v1", "authors": ["Mahdi Cheraghchi", "Jingyi Lyu"], "cited_for": "Origin of the score-rule selection mechanism; the proof below is a self-contained weaker-constant version with explicit sample and operation accounting.", "key": "Cheraghchi-Lyu-STOC2027-520", "title": "A Nonadaptive Sparse Fourier Transform in Every Dimension", "year": 2026}], "fact_id": "9b5dcd962f8aaaa8", "glossary_introduces": {"chi_xi(t)": "For G=(Z/2^aZ)^d, chi_xi(t)=exp(2*pi*i*\u003cxi,t\u003e/2^a).", "v^vee(t)": "For a Fourier-domain vector v on G, v^vee(t)=sum_{xi in G} v(xi) chi_xi(t)."}, "intuition_path": "knowledge/notes/9b5dcd962f8aaaa8-intuition.md", "predecessors": [], "problem_id": "HYM113", "proof_path": "knowledge/proofs/9b5dcd962f8aaaa8.md", "revision": 1, "revocation": {}, "status": "verified", "title": "Nonadaptive scale-free selection among proper sparse Fourier candidates", "verification": {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-24T17:32:37.225201+00:00", "verifier": "independent-codex"}} -->
<a id="fact-9b5dcd962f8aaaa8"></a>
### F010 · Nonadaptive scale-free selection among proper sparse Fourier candidates [verified]

<!-- hyra:body -->
Let $a,d\ge1$ be integers, let $G=(\mathbb Z/2^a\mathbb Z)^d$, and let $N=|G|=2^{ad}$. For $\xi,t\in G$ put

$$
\chi_\xi(t)=\exp\!\left(\frac{2\pi i\langle\xi,t\rangle}{2^a}\right),
\qquad
\widehat X(\xi)=\frac1N\sum_{t\in G}X(t)\overline{\chi_\xi(t)}.
$$

For a Fourier-domain vector $v\in\mathbb C^G$, write $v^\vee(t)=\sum_{\xi\in G}v(\xi)\chi_\xi(t)$.

Fix integers $1\le k<N$ and $n\ge1$, a real number $0<\eta<1$, a fixed input $X:G\to\mathbb C$, and vectors $v_1,\dots,v_n\in\mathbb C^G$ each supported on at most $k$ frequencies. Let

$$
M=\left\lceil\frac{800kn^2}{\eta^2}\right\rceil
\qquad\text{and}\qquad
L=\lceil\log_2(2N)\rceil .
$$

There is a randomized algorithm which receives $v_1,\dots,v_n$, has point-query access to $X$, chooses all query locations before reading any answer, uses at most $\min\{N,M\}$ point queries on every execution, and returns a vector $z$ equal to one of $v_1,\dots,v_n$ such that

$$
\Pr\!\left[\|\widehat X-z\|_2
\le \frac{1+\eta}{1-\eta}\min_{1\le i\le n}\|\widehat X-v_i\|_2\right]\ge\frac{99}{100}.
$$

The query-location distribution depends only on $G,k,n,\eta$, not on $X$ or on the candidate values, so the same guarantee applies conditionally to a candidate list produced by an independent earlier randomized stage when these locations were preallocated independently of that stage and $X$ is fixed. The running time on every execution is at most

$$
C_0\,(M^2+nkM+n^2M+n^2k)L^2
$$

exact operations for an absolute constant $C_0$. The algorithm is not given any of the errors $\|\widehat X-v_i\|_2$.
<!-- hyra:end-body -->

**Depends on:** none
**Proof:** [完整证明 / Full proof — F010](knowledge/proofs/9b5dcd962f8aaaa8.md)
**Intuition:** [直觉说明 / Intuition — F010](knowledge/notes/9b5dcd962f8aaaa8-intuition.md)
**Definitions:**
- `chi_xi(t)`: For G=(Z/2^aZ)^d, chi_xi(t)=exp(2*pi*i*<xi,t>/2^a).
- `v^vee(t)`: For a Fourier-domain vector v on G, v^vee(t)=sum_{xi in G} v(xi) chi_xi(t).

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `9b5dcd962f8aaaa8`
**Verification:** {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-24T17:32:37.225201+00:00", "verifier": "independent-codex"}

</details>
<!-- hyra:end -->

<!-- hyra:fact {"author": "high5", "created_at": "2026-11-24T17:55:13.321705+00:00", "display_id": "F011", "external_refs": [], "fact_id": "3cbcfeb6adbd3c7f", "glossary_introduces": {"H_k": "For a finite index set with a fixed deterministic tie order, H_k(u) keeps u on the first k indices in nonincreasing order of |u| and replaces all other entries by zero; selected zero entries are allowed so the output has at most k nonzero coordinates."}, "intuition_path": "knowledge/notes/3cbcfeb6adbd3c7f-intuition.md", "predecessors": [], "problem_id": "HYM113", "proof_path": "knowledge/proofs/3cbcfeb6adbd3c7f.md", "revision": 1, "revocation": {}, "status": "verified", "title": "Hard-thresholding stability under an l-infty pre-estimate error", "verification": {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-24T17:55:13.321705+00:00", "verifier": "independent-codex"}} -->
<a id="fact-3cbcfeb6adbd3c7f"></a>
### F011 · Hard-thresholding stability under an l-infty pre-estimate error [verified]

<!-- hyra:body -->
Let $E$ be a nonempty finite set and let $1\le k\le |E|$. Fix a deterministic total order $\prec$ on $E$. For $u\in\mathbb C^E$, define $H_k(u)\in\mathbb C^E$ as follows: order $E$ as $e_1,\dots,e_{|E|}$ so that $|u(e_1)|\ge\cdots\ge |u(e_{|E|})|$ and ties are broken by $\prec$; set $S_k(u)=\{e_1,\dots,e_k\}$, and let $H_k(u)(e)=u(e)$ for $e\in S_k(u)$ and $H_k(u)(e)=0$ otherwise. Thus selected zero entries are allowed and $H_k(u)$ has at most $k$ nonzero coordinates. For $x\in\mathbb C^E$, define

$$
\sigma_k(x)_2=\min_{\substack{y\in\mathbb C^E\\ |\operatorname{supp}(y)|\le k}}\|x-y\|_2.
$$

Then for every $x,r\in\mathbb C^E$, with $\Delta=\|x-r\|_\infty$,

$$
\|x-H_k(r)\|_2^2
\le
\sigma_k(x)_2^2+4\sqrt{k}\,\sigma_k(x)_2\Delta+5k\Delta^2.
$$
<!-- hyra:end-body -->

**Depends on:** none
**Proof:** [完整证明 / Full proof — F011](knowledge/proofs/3cbcfeb6adbd3c7f.md)
**Intuition:** [直觉说明 / Intuition — F011](knowledge/notes/3cbcfeb6adbd3c7f-intuition.md)
**Definitions:**
- `H_k`: For a finite index set with a fixed deterministic tie order, H_k(u) keeps u on the first k indices in nonincreasing order of |u| and replaces all other entries by zero; selected zero entries are allowed so the output has at most k nonzero coordinates.

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `3cbcfeb6adbd3c7f`
**Verification:** {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-24T17:55:13.321705+00:00", "verifier": "independent-codex"}

</details>
<!-- hyra:end -->

<!-- hyra:fact {"author": "high5", "created_at": "2026-11-24T18:19:15.544082+00:00", "display_id": "F012", "external_refs": [], "fact_id": "eebabb207dfb3e33", "glossary_introduces": {"full-query branch": "The deterministic branch, taken only when a precomputed budget Q is at least N, that queries every group element once and computes the whole Fourier spectrum before retaining k largest coefficients."}, "intuition_path": "knowledge/notes/eebabb207dfb3e33-intuition.md", "predecessors": [], "problem_id": "HYM113", "proof_path": "knowledge/proofs/eebabb207dfb3e33.md", "revision": 1, "revocation": {}, "status": "verified", "title": "Polynomial-time full-FFT branch when the planned budget reaches N", "verification": {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-24T18:19:15.544082+00:00", "verifier": "independent-codex"}} -->
<a id="fact-eebabb207dfb3e33"></a>
### F012 · Polynomial-time full-FFT branch when the planned budget reaches N [verified]

<!-- hyra:body -->
Fix real constants $B\ge1$, $p>0$, and $C\ge1$; write $p_0=\lceil p\rceil$ and $C_0=\lceil C\rceil$. Use natural logarithms in this statement. Let $a,d\ge1$, $G=(\mathbb Z/2^a\mathbb Z)^d$, $N=2^{ad}$, $2\le k<N$, and $0<\varepsilon\le1/2$. For a fixed signal $X:G\to\mathbb C$, define

$$
\widehat X(\xi)=\frac1N\sum_{t\in G}X(t)\exp\!\left(-\frac{2\pi i\langle \xi,t\rangle}{2^a}\right).
$$

Let $Q$ be a deterministic integer depending only on $a,d,k,\varepsilon$, known before any answer is read, such that

$$
Q\le B\,k\varepsilon^{-p}\bigl[\log(2N)\log(2k/\varepsilon)\bigr]^C
\quad\text{and}\quad
Q\ge N.
$$

Then

$$
N\le K_N\,k^{2+2C_0}\varepsilon^{-2p_0-2C_0},
\qquad
K_N=2^{32C_0^2}B^2 2^{2C_0},
$$

with $K_N$ depending only on the fixed constants $B,p,C$. Moreover there is a deterministic full-query branch, selected before seeing any answer from the condition $Q\ge N$, which queries every element of $G$ once, computes $\widehat X$ exactly by $d$ coordinatewise radix-2 passes, and returns a vector $z\in\mathbb C^G$ supported on $k$ frequencies of largest $|\widehat X(\xi)|$ with a fixed tie order (zero selected values may be omitted from the sparse representation). It satisfies $\|\widehat X-z\|_2^2=\sigma_k(\widehat X)_2^2$. The branch makes exactly

$$
N=\min\{N,Q\}
$$

point queries and also $N\le Bk\varepsilon^{-p}[\log(2N)\log(2k/\varepsilon)]^C$. There is an absolute constant $K_{\mathrm{br}}$, independent of $a,d,k,\varepsilon,B,p,C,X$, such that the branch uses at most

$$
K_{\mathrm{br}}\,N[\log(2N)]^2
$$

exact operations, even when every manipulation of a group element is charged for its $d$ coordinates; the radix-2 arithmetic alone is $O(N\log N)$. Consequently the branch runtime is at most a fixed polynomial in $k$, $1/\varepsilon$, and $\log N$, uniformly for all $a,d$ and signals $X$.
<!-- hyra:end-body -->

**Depends on:** none
**Proof:** [完整证明 / Full proof — F012](knowledge/proofs/eebabb207dfb3e33.md)
**Intuition:** [直觉说明 / Intuition — F012](knowledge/notes/eebabb207dfb3e33-intuition.md)
**Definitions:**
- `full-query branch`: The deterministic branch, taken only when a precomputed budget Q is at least N, that queries every group element once and computes the whole Fourier spectrum before retaining k largest coefficients.

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `eebabb207dfb3e33`
**Verification:** {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-24T18:19:15.544082+00:00", "verifier": "independent-codex"}

</details>
<!-- hyra:end -->

<!-- hyra:fact {"author": "high3", "created_at": "2026-11-24T18:37:36.493951+00:00", "display_id": "F013", "external_refs": [{"arxiv": "1110.4414v2", "authors": ["Eric Price", "David P. Woodruff"], "cited_for": "Section 1 defines randomized distribution-over-matrices linear schemes with fixed-input success; Lemma 7.3 is the bit-to-measurement conversion for arbitrary real sketch distributions. The proof below adapts their Section 7.1 support-recovery template to the project's squared-error normalization and failure probability 1/10.", "key": "Price-Woodruff-FOCS2011", "title": "(1+epsilon)-Approximate Sparse Recovery", "year": 2011}], "fact_id": "7159d743d9e57614", "glossary_introduces": {}, "intuition_path": "knowledge/notes/7159d743d9e57614-intuition.md", "predecessors": [], "problem_id": "HYM113", "proof_path": "knowledge/proofs/7159d743d9e57614.md", "revision": 2, "revocation": {}, "status": "verified", "supersession": {"reason": "Replacement F016 (fact_id 16942bcd03797a6b, receipt V023) is published and independent of target F013: its only project predecessor is F002, and its other ingredient is Price-Woodruff Lemma 7.3; it does not cite F013 or any descendant. The replacement uses the same small-error range 0\u003cepsilon\u003c=1/512, the same 2\u003c=k\u003cN setting, the same nonadaptive Fourier point-query model, the same deterministic every-execution query cap Q, and the same fixed-input proper squared-error guarantee with success at least 9/10. It drops only F013's extra large-group hypothesis. Let A=1/(50000epsilon^2) and L0=floor(A), as in F013. Under F013's added hypothesis N\u003e=2kL0 we have B=N/(2k)\u003e=L0, while A\u003e=L0 and A\u003cL0+1. Hence F016's block count Lambda=max{1,floor(min{A,B})} equals L0. Also N\u003e=2kL0\u003ekL0, so min{N,kLambda}=kLambda=kL0. Because epsilon\u003c=1/512 gives A\u003e5, L0\u003e=1/(100000epsilon^2). Therefore F016's conclusion Q\u003e=c1 min{N,kLambda} yields Q\u003e=c1 kL0 \u003e= (c1/100000) k/epsilon^2 on every instance satisfying F013's hypotheses. This is exactly the existential Omega(k/epsilon^2) assertion of F013, with an absolute positive constant. F016 additionally gives nontrivial mid-N and dense-regime floors and the simpler bound Q\u003e=c2 min{N,k/epsilon^2}. Thus the replacement strictly strengthens and covers all old hypotheses and ranges without altering old proof dependencies; requested action is supersession, not revocation.", "replacement_id": "16942bcd03797a6b", "review": {"action": "supersede", "evidence_fact_ids": ["75441f3cd9389109", "16942bcd03797a6b"], "expected_revisions": {"16942bcd03797a6b": 1, "7159d743d9e57614": 1, "75441f3cd9389109": 1}, "fact_id": "7159d743d9e57614", "proof_checks": ["7159d743d9e57614", "16942bcd03797a6b"], "reason": "Replacement F016 (fact_id 16942bcd03797a6b, receipt V023) is published and independent of target F013: its only project predecessor is F002, and its other ingredient is Price-Woodruff Lemma 7.3; it does not cite F013 or any descendant. The replacement uses the same small-error range 0\u003cepsilon\u003c=1/512, the same 2\u003c=k\u003cN setting, the same nonadaptive Fourier point-query model, the same deterministic every-execution query cap Q, and the same fixed-input proper squared-error guarantee with success at least 9/10. It drops only F013's extra large-group hypothesis. Let A=1/(50000epsilon^2) and L0=floor(A), as in F013. Under F013's added hypothesis N\u003e=2kL0 we have B=N/(2k)\u003e=L0, while A\u003e=L0 and A\u003cL0+1. Hence F016's block count Lambda=max{1,floor(min{A,B})} equals L0. Also N\u003e=2kL0\u003ekL0, so min{N,kLambda}=kLambda=kL0. Because epsilon\u003c=1/512 gives A\u003e5, L0\u003e=1/(100000epsilon^2). Therefore F016's conclusion Q\u003e=c1 min{N,kLambda} yields Q\u003e=c1 kL0 \u003e= (c1/100000) k/epsilon^2 on every instance satisfying F013's hypotheses. This is exactly the existential Omega(k/epsilon^2) assertion of F013, with an absolute positive constant. F016 additionally gives nontrivial mid-N and dense-regime floors and the simpler bound Q\u003e=c2 min{N,k/epsilon^2}. Thus the replacement strictly strengthens and covers all old hypotheses and ranges without altering old proof dependencies; requested action is supersession, not revocation.", "replacement_id": "16942bcd03797a6b", "request_id": "redacted-id", "requested_by": "high3", "run_id": "redacted-id", "verification": {"repair_hints": "", "verdict": "correct", "verification_report": {"critical_errors": [], "gaps": [], "summary": "Proceeding in fact-review mode, I did not use the challenged fact or its descendants as premises. The independent snapshot supplies replacement 16942bcd03797a6b with predecessor 75441f3cd9389109 and without the challenged target in that predecessor data, so the replacement is available as independent published evidence rather than as a consequence of F013. The two statements have the same group/parameter setup, the same range a,d\u003e=1 with N=2^(ad), 2\u003c=k\u003cN and 0\u003cepsilon\u003c=1/512, the same nonadaptive Fourier point-query model, the same fixed-input proper k-sparse squared-error guarantee with factor 1+epsilon and success at least 9/10, and the same worst-case query-cap conclusion type. Put A=1/(50000 epsilon^2), L0=floor(A) (the old Lambda), and B=N/(2k). Under F013's extra hypothesis N\u003e=2kL0, B\u003e=L0 while A\u003e=L0 and A\u003cL0+1. Also epsilon\u003c=1/512 gives A\u003e5, hence L0\u003e=1. Therefore the replacement's Lambda=max{1,floor(min{A,B})} equals L0. Moreover N\u003e=2kL0\u003ekL0=kLambda, so min{N,kLambda}=kL0. The replacement conclusion Q\u003e=c1 min{N,kLambda} gives Q\u003e=c1 kL0. Since A\u003e5, floor(A)\u003e=A/2=1/(100000 epsilon^2), hence Q\u003e=(c1/100000) k/epsilon^2 under every original hypothesis and parameter range. Choosing c0=c1/100000 establishes the full old existential Omega(k/epsilon^2) conclusion. The replacement also removes the large-group assumption and supplies positive lower bounds in smaller-N regimes, so it is a genuine strengthening. The requested supersession therefore retires only the preferred-result status and does not invalidate the old proof or its dependencies."}}}, "superseded_at": "2026-11-24T21:13:42.772990+00:00"}, "title": "Fourier point-query proper-output lower bound Omega(k/epsilon^2) at success 9/10", "verification": {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-24T18:37:36.493951+00:00", "verifier": "independent-codex"}} -->
<a id="fact-7159d743d9e57614"></a>
### F013 · Fourier point-query proper-output lower bound Omega(k/epsilon^2) at success 9/10 [verified]

<!-- hyra:body -->
There exists an absolute constant $c_0>0$ for which the following holds. Let $a,d\ge1$, let $G=(\mathbb Z/2^a\mathbb Z)^d$, and let $N=|G|=2^{ad}$. Let $2\le k<N$ and $0<\varepsilon\le1/512$. Put

$$
\Lambda=\left\lfloor\frac1{50000\varepsilon^2}\right\rfloor,\qquad R=k\Lambda,
$$

and assume the large-group condition $N\ge2R$.

Let $\mathcal A$ be any randomized algorithm for the project's point-query model which chooses all query locations before reading any answers, makes at most $Q$ point queries on every execution, and, for every fixed input signal $X:G\to\mathbb C$, returns a $k$-sparse $z\in\mathbb C^G$ such that

$$
\Pr\!\left[\|\widehat X-z\|_2^2\le(1+\varepsilon)\sigma_k(\widehat X)_2^2\right]\ge\frac9{10}.
$$

Then

$$
Q\ge c_0\,\frac{k}{\varepsilon^2}.
$$

In particular, in the stated small-$\varepsilon$ and large-$N$ range, every nonadaptive Fourier point-query algorithm with the project's fixed-input proper $(1+\varepsilon)$-squared-error guarantee and constant success probability $9/10$ needs at least $\Omega(k/\varepsilon^2)$ queries.
<!-- hyra:end-body -->

**Depends on:** none
**Proof:** [完整证明 / Full proof — F013](knowledge/proofs/7159d743d9e57614.md)
**推荐替代 / Preferred replacement:** [F016 · Fourier point-query proper-output lower bound Omega(min&#123;N,k/epsilon^2&#125;) at success 9/10](#fact-16942bcd03797a6b)
原结论未被判错；历史证明依赖保持不变。 / Original proof dependencies remain valid.
**Reason:** Replacement F016 (fact&#95;id 16942bcd03797a6b, receipt V023) is published and independent of target F013: its only project predecessor is F002, and its other ingredient is Price-Woodruff Lemma 7.3; it does not cite F013 or any descendant. The replacement uses the same small-error range 0&lt;epsilon&lt;=1/512, the same 2&lt;=k&lt;N setting, the same nonadaptive Fourier point-query model, the same deterministic every-execution query cap Q, and the same fixed-input proper squared-error guarantee with success at least 9/10. It drops only F013's extra large-group hypothesis. Let A=1/(50000epsilon^2) and L0=floor(A), as in F013. Under F013's added hypothesis N&gt;=2kL0 we have B=N/(2k)&gt;=L0, while A&gt;=L0 and A&lt;L0+1. Hence F016's block count Lambda=max&#123;1,floor(min&#123;A,B&#125;)&#125; equals L0. Also N&gt;=2kL0&gt;kL0, so min&#123;N,kLambda&#125;=kLambda=kL0. Because epsilon&lt;=1/512 gives A&gt;5, L0&gt;=1/(100000epsilon^2). Therefore F016's conclusion Q&gt;=c1 min&#123;N,kLambda&#125; yields Q&gt;=c1 kL0 &gt;= (c1/100000) k/epsilon^2 on every instance satisfying F013's hypotheses. This is exactly the existential Omega(k/epsilon^2) assertion of F013, with an absolute positive constant. F016 additionally gives nontrivial mid-N and dense-regime floors and the simpler bound Q&gt;=c2 min&#123;N,k/epsilon^2&#125;. Thus the replacement strictly strengthens and covers all old hypotheses and ranges without altering old proof dependencies; requested action is supersession, not revocation.
**Intuition:** [直觉说明 / Intuition — F013](knowledge/notes/7159d743d9e57614-intuition.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `7159d743d9e57614`
**Verification:** {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-24T18:37:36.493951+00:00", "verifier": "independent-codex"}

</details>
<!-- hyra:end -->

<!-- hyra:fact {"author": "high2", "created_at": "2026-11-24T18:46:10.238562+00:00", "display_id": "F014", "external_refs": [{"authors": ["Joel A. Tropp"], "cited_for": "Matrix Chernoff bound, Corollary 5.2, used for the Gram matrix event E1.", "key": "Tropp-2012-UserFriendly", "title": "User-Friendly Tail Bounds for Sums of Random Matrices", "year": 2012}, {"arxiv": "2611.25334v1", "authors": ["Mahdi Cheraghchi", "Jingyi Lyu"], "cited_for": "Source of the least-squares residual-norm device; the proof below is self-contained apart from Tropp's stated Chernoff bound.", "key": "Cheraghchi-Lyu-STOC2027-520", "submission_id": "STOC 2027 #520", "title": "A Nonadaptive Sparse Fourier Transform in Every Dimension", "year": 2026}], "fact_id": "d897c17fd36fe99c", "glossary_introduces": {"\\(\\chi_\\xi(t)\\)": "For \\(G=(\\mathbb Z/2^a\\mathbb Z)^d\\), \\(\\chi_\\xi(t)=\\exp(2\\pi i\\langle\\xi,t\\rangle/2^a)\\).", "\\(x_T\\)": "For \\(x\\in\\mathbb C^G\\) and \\(T\\subseteq G\\), \\(x_T\\) agrees with \\(x\\) on \\(T\\) and is zero on \\(G\\setminus T\\)."}, "intuition_path": "knowledge/notes/d897c17fd36fe99c-intuition.md", "predecessors": [], "problem_id": "HYM113", "proof_path": "knowledge/proofs/d897c17fd36fe99c.md", "revision": 1, "revocation": {}, "status": "verified", "title": "Simultaneous least-squares residual-norm certificate for all heavy support subsets", "verification": {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-24T18:46:10.238562+00:00", "verifier": "independent-codex"}} -->
<a id="fact-d897c17fd36fe99c"></a>
### F014 · Simultaneous least-squares residual-norm certificate for all heavy support subsets [verified]

<!-- hyra:body -->
Let $a,d\ge1$, $G=(\mathbb Z/2^a\mathbb Z)^d$, $N=|G|$. Put

$$
\chi_\xi(t)=\exp(2\pi i\langle\xi,t\rangle/2^a),\qquad
x=\widehat X,\qquad x(\xi)=\frac1N\sum_{t\in G}X(t)\overline{\chi_\xi(t)}.
$$

For $T\subseteq G$, $x_T$ denotes the vector agreeing with $x$ on $T$ and zero on $G\setminus T$. Let $\sigma_s(x)_2=\min_{\|w\|_0\le s}\|x-w\|_2$.

Fix an integer $s\ge1$ and a real $\tau\ge0$ such that

$$
\sigma_s(x)_2^2\le s\tau^2.
$$

Put

$$
\bar\sigma=\sqrt{s}\,\tau,\qquad
\Omega=\{\xi\in G:|x(\xi)|>\tau/4\},\qquad
b_{\rm ls}=\sqrt{255}/2,\qquad
\delta_{\rm ls}=1/30,
$$

and

$$
n_{\rm ls}=170s\lceil\log_2(2040s)\rceil.
$$

Draw $t_1,\ldots,t_{n_{\rm ls}}$ independently and uniformly from $G$. Define $A\in\mathbb C^{n_{\rm ls}\times G}$ by $A_{r,\xi}=\chi_\xi(t_r)/\sqrt{n_{\rm ls}}$, and define $b\in\mathbb C^{n_{\rm ls}}$ by $b_r=X(t_r)/\sqrt{n_{\rm ls}}$. After reading these samples the implementation forms $b$ and stores $\|b\|_2$ once. For a requested set $S\subseteq G$ with $|S|<17s$, it aborts if $S\ne\varnothing$ and $A_S^*A_S$ is singular; otherwise it returns the least-squares fit

$$
C_S=\operatorname*{argmin}_{c\in\mathbb C^S}\|b-A_Sc\|_2
$$

extended by zero outside $S$ (with $C_\varnothing=0$), together with

$$
z_S=b-A_SC_S,\qquad
M_S=2\|z_S\|_2+3b_{\rm ls}\bar\sigma.
$$

Each invocation on a set $|S|<17s$ uses at most a fixed polynomial in $s$ and $\log N$ exact operations.

With probability at least $1-\delta_{\rm ls}$ over the sample $t_1,\ldots,t_{n_{\rm ls}}$, the following holds simultaneously for every $S\subseteq\Omega$: the computation does not abort and

$$
\|x-C_S\|_2\le2\bigl(\|z_S\|_2+b_{\rm ls}\bar\sigma\bigr)+\|x_{G\setminus\Omega}\|_2,
\qquad
\|z_S\|_2\le\sqrt{3/2}\,\Bigl\|x_{\Omega\setminus S}\Bigr\|_2+b_{\rm ls}\bar\sigma,
$$

and consequently

$$
\|x-C_S\|_2\le M_S,
\qquad
M_S^2\le12\Bigl\|x_{\Omega\setminus S}\Bigr\|_2^2+50b_{\rm ls}^2\bar\sigma^2.
$$

The sample locations and $n_{\rm ls}$ do not depend on $X$, on $S$, or on the numerical value of $\tau$; only $\Omega$, $\bar\sigma$, and $M_S$ do. For $\tau=0$, $\Omega=\operatorname{supp}(x)$, $|\Omega|\le s$, and the estimates hold with $\bar\sigma=0$.
<!-- hyra:end-body -->

**Depends on:** none
**Proof:** [完整证明 / Full proof — F014](knowledge/proofs/d897c17fd36fe99c.md)
**Intuition:** [直觉说明 / Intuition — F014](knowledge/notes/d897c17fd36fe99c-intuition.md)
**Definitions:**
- `\(\chi_\xi(t)\)`: For $G=(\mathbb Z/2^a\mathbb Z)^d$, $\chi_\xi(t)=\exp(2\pi i\langle\xi,t\rangle/2^a)$.
- `\(x_T\)`: For $x\in\mathbb C^G$ and $T\subseteq G$, $x_T$ agrees with $x$ on $T$ and is zero on $G\setminus T$.

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `d897c17fd36fe99c`
**Verification:** {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-24T18:46:10.238562+00:00", "verifier": "independent-codex"}

</details>
<!-- hyra:end -->

<!-- hyra:fact {"author": "high2", "created_at": "2026-11-24T20:25:34.206574+00:00", "display_id": "F015", "external_refs": [{"arxiv": "2611.25334v1", "authors": ["Mahdi Cheraghchi", "Jingyi Lyu"], "cited_for": "Source of the potential-based locator; the proof below gives the construction and analysis explicitly.", "key": "Cheraghchi-Lyu-STOC2027-520", "submission_id": "STOC 2027 #520", "title": "A Nonadaptive Sparse Fourier Transform in Every Dimension", "year": 2026}], "fact_id": "19fb2ce85252beb0", "glossary_introduces": {"\\(\\chi_\\xi(t)\\)": "For \\(G=(\\mathbb Z/2^a\\mathbb Z)^d\\), \\(\\chi_\\xi(t)=\\exp(2\\pi i\\langle\\xi,t\\rangle/2^a)\\).", "\\(x_T\\)": "For \\(x\\in\\mathbb C^G\\) and \\(T\\subseteq G\\), \\(x_T\\) agrees with \\(x\\) on \\(T\\) and is zero on \\(G\\setminus T\\)."}, "intuition_path": "knowledge/notes/19fb2ce85252beb0-intuition.md", "predecessors": [], "problem_id": "HYM113", "proof_path": "knowledge/proofs/19fb2ce85252beb0.md", "revision": 1, "revocation": {}, "status": "verified", "title": "Nonadaptive norm-bounded heavy-frequency locator with sequential block-valued cap bank", "verification": {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-24T20:25:34.206574+00:00", "verifier": "independent-codex"}} -->
<a id="fact-19fb2ce85252beb0"></a>
### F015 · Nonadaptive norm-bounded heavy-frequency locator with sequential block-valued cap bank [verified]

<!-- hyra:body -->
Let $a,d\ge1$, $G=(\mathbb Z/2^a\mathbb Z)^d$, $N=|G|$, and $n=\log_2N=ad$. For $\xi,t\in G$ put $\chi_\xi(t)=\exp(2\pi i\langle\xi,t\rangle/2^a)$, and for a signal $R:G\to\mathbb C$ use $\widehat R(f)=N^{-1}\sum_{t\in G}R(t)\overline{\chi_f(t)}$. All logarithms below are base two.

For $0\le j<n$, write $j=\ell a+c$ with $0\le c<a$ and define

$$
H_j=\{0\}^\ell\times(2^c\mathbb Z/2^a\mathbb Z)\times(\mathbb Z/2^a\mathbb Z)^{d-\ell-1},\qquad
H_n=\{0\}^d,
$$


$$
K_j=(\mathbb Z/2^a\mathbb Z)^\ell\times(2^{a-c}\mathbb Z/2^a\mathbb Z)\times\{0\}^{d-\ell-1},\qquad
K_n=G.
$$

Fix $R$, real $M,T$ with $\|\widehat R\|_2\le M$, $0<T\le M$, and $0<\gamma<1/2$. Put

$$
\kappa=M^2/T^2,\qquad \kappa'=2^{\lceil\log_2\kappa\rceil},\qquad W_{\kappa'}=\{1,2,4,\ldots,\kappa'\}.
$$

Let

$$
A_0=128,\qquad C_0=2^{30},\qquad \theta=2^{-28},\qquad \delta_{\rm test}=2^{-20}.
$$

Define

$$
\phi_{\max}=\left(\frac{3\kappa n}{\gamma}\right)^{1/4},\qquad
D=\frac{42\kappa n}{\theta\gamma}\phi_{\max},
$$


$$
v_0=1024\lceil\kappa\rceil,\qquad
q_v=8\lceil\log_2(3D/\gamma)\rceil+1.
$$

There is a randomized algorithm which chooses all query locations before reading any answer and returns a list $L\subseteq G$. If its internal search-size check aborts, it returns $L=\varnothing$, and this is counted as failure. With probability at least $1-\gamma$, it does not abort and

$$
\{f:|\widehat R(f)|\ge T\}\subseteq L\subseteq\{f:|\widehat R(f)|>T/2\}.
$$

Its indexed query multiset has the following explicit block structure. For every depth $j=1,\ldots,n$, repetition $r=1,\ldots,5$, and $w\in W_{\kappa'}$, draw $A_0\kappa'/w$ independent tree-search blocks. A block consists of one anchor $t\in G$ and three independent tuples $(z_{\ell,b})_{b=1}^{C_0w}$, $\ell=1,2,3$, with each $z_{\ell,b}$ uniform in $K_j$; its queried points are $t+z_{\ell,b}$. Independently draw $q_vv_0$ uniform verification points from $G$. The total number of query occurrences is

$$
Q_{\rm loc}=15A_0C_0\kappa'n(1+\log_2\kappa')+q_vv_0
=O\!\left(\kappa n\log(2\kappa)+\kappa\log\frac{\kappa n}{\gamma}\right).
$$

Deleting duplicate locations cannot increase the distinct-query count. On every execution the running time is bounded by a fixed polynomial in $\kappa$, $n=\log N$, and $\gamma^{-1}$.

Cap-bank version. Let $\Lambda\ge1$ be a real cap. Define $\Lambda'=2^{\lceil\log_2\Lambda\rceil}$,

$$
\phi_\Lambda=\left(\frac{3\Lambda n}{\gamma}\right)^{1/4},\qquad
D_\Lambda=\frac{42\Lambda n}{\theta\gamma}\phi_\Lambda,\qquad
q_\Lambda^*=8\lceil\log_2(3D_\Lambda/\gamma)\rceil+1.
$$

A $\Lambda$-bank consists, for each $j=1,\ldots,n$, $r=1,\ldots,5$, and $w\in W_{\Lambda'}$, of an independent list of

$$
B_w=\left\lceil\frac{2A_0\Lambda}{w}\right\rceil
$$

depth-$j$ blocks of the above kind, and of an independent list of

$$
B_{\rm ver}=\left\lceil2048\Lambda q_\Lambda^*\right\rceil
$$

uniform verification points. The bank depends only on $\Lambda,n,\gamma$, not on $R,M,T$ or any numerical $\kappa$. Suppose an adaptive caller accepts call ratios $\kappa_1,\ldots,\kappa_m$ with $\kappa_i\ge1$ and keeps $\sum_{i\le m}\kappa_i\le\Lambda$. For call $i$ it reads the next $A_0\kappa_i'/w$ blocks from each list with $w\in W_{\kappa_i'}$, and the next $v_0(\kappa_i)q_v(\kappa_i)$ verification points; if entries are insufficient the caller aborts. Under the stated cumulative bound the entries always suffice. Conditioning on all earlier read entries, call $i$'s sub-bank is distributed exactly like a fresh query set for ratio $\kappa_i$. Consequently, with probability at least $1-\Lambda\gamma$, every accepted call succeeds in the sense above.
<!-- hyra:end-body -->

**Depends on:** none
**Proof:** [完整证明 / Full proof — F015](knowledge/proofs/19fb2ce85252beb0.md)
**Intuition:** [直觉说明 / Intuition — F015](knowledge/notes/19fb2ce85252beb0-intuition.md)
**Definitions:**
- `\(\chi_\xi(t)\)`: For $G=(\mathbb Z/2^a\mathbb Z)^d$, $\chi_\xi(t)=\exp(2\pi i\langle\xi,t\rangle/2^a)$.
- `\(x_T\)`: For $x\in\mathbb C^G$ and $T\subseteq G$, $x_T$ agrees with $x$ on $T$ and is zero on $G\setminus T$.

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `19fb2ce85252beb0`
**Verification:** {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-24T20:25:34.206574+00:00", "verifier": "independent-codex"}

</details>
<!-- hyra:end -->

<!-- hyra:fact {"author": "high3", "created_at": "2026-11-24T20:51:07.702649+00:00", "display_id": "F016", "external_refs": [{"arxiv": "1110.4414v2", "authors": ["Eric Price", "David P. Woodruff"], "cited_for": "Section 1 defines randomized distribution-over-matrices linear schemes with fixed-input success; Lemma 7.3 is the bit-to-measurement conversion for arbitrary real sketch distributions. The proof below adapts their Section 7.1 support-recovery template to the project's squared-error normalization, success probability 9/10, and point-query row restriction.", "key": "Price-Woodruff-FOCS2011", "title": "(1+epsilon)-Approximate Sparse Recovery", "year": 2011}], "fact_id": "16942bcd03797a6b", "glossary_introduces": {}, "intuition_path": "knowledge/notes/16942bcd03797a6b-intuition.md", "predecessors": ["75441f3cd9389109"], "problem_id": "HYM113", "proof_path": "knowledge/proofs/16942bcd03797a6b.md", "revision": 1, "revocation": {}, "status": "verified", "title": "Fourier point-query proper-output lower bound Omega(min{N,k/epsilon^2}) at success 9/10", "verification": {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-24T20:51:07.702649+00:00", "verifier": "independent-codex"}} -->
<a id="fact-16942bcd03797a6b"></a>
### F016 · Fourier point-query proper-output lower bound Omega(min&#123;N,k/epsilon^2&#125;) at success 9/10 [verified]

<!-- hyra:body -->
There exist absolute constants $c_1,c_2>0$ for which the following holds. Let $a,d\ge1$, let $G=(\mathbb Z/2^a\mathbb Z)^d$, and let $N=|G|=2^{ad}$. Let $2\le k<N$ and $0<\varepsilon\le1/512$. Define the capped Price-Woodruff block count

$$
\Lambda=\max\left\{1,\left\lfloor\min\left\{\frac1{50000\varepsilon^2},\,\frac N{2k}\right\}\right\rfloor\right\}.
$$

Let $\mathcal A$ be any randomized algorithm in the project's nonadaptive point-query model, with Fourier transform and $\sigma_k(\cdot)_2$ normalized as in the fixed problem statement. Suppose $\mathcal A$ makes at most $Q$ point queries on every execution for an integer $Q$, and for every fixed input $X:G\to\mathbb C$ returns a $k$-sparse $z\in\mathbb C^G$ such that

$$
\Pr\!\left[\|\widehat X-z\|_2^2\le(1+\varepsilon)\sigma_k(\widehat X)_2^2\right]\ge\frac9{10}.
$$

Then

$$
Q\ge c_1\,\min\{N,k\Lambda\}.
$$

Consequently,

$$
Q\ge c_2\,\min\left\{N,\frac{k}{\varepsilon^2}\right\}.
$$

In the large-$N$ range $N\ge2k\lfloor1/(50000\varepsilon^2)\rfloor$, the first bound specializes to the published proper-output lower bound $\Omega(k/\varepsilon^2)$, while for smaller $N$ it gives a nontrivial $\Omega(N)$ floor up to absolute constants.
<!-- hyra:end-body -->

**Depends on:** [F002 · Linear query lower bound from zero versus time spike](#fact-75441f3cd9389109)
**Proof:** [完整证明 / Full proof — F016](knowledge/proofs/16942bcd03797a6b.md)
**Intuition:** [直觉说明 / Intuition — F016](knowledge/notes/16942bcd03797a6b-intuition.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `16942bcd03797a6b`
**Verification:** {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-24T20:51:07.702649+00:00", "verifier": "independent-codex"}

</details>
<!-- hyra:end -->

<!-- hyra:fact {"author": "high4", "created_at": "2026-11-24T20:52:09.313467+00:00", "display_id": "F017", "external_refs": [{"arxiv": "2611.25334v1", "authors": ["Mahdi Cheraghchi", "Jingyi Lyu"], "cited_for": "Sections 7-9: the block-indexed nonadaptive query allocation, admissible recovery equivalence, locator and least-squares guarantees, and the no-tail candidate-list construction recorded as Lemma 33. The proof below reproduces the interfaces and the part of the argument needed for the explicit constants.", "key": "Cheraghchi-Lyu-STOC2027-520", "submission_id": "STOC 2027 #520", "title": "A Nonadaptive Sparse Fourier Transform in Every Dimension", "url": "https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/520.pdf", "year": 2026}], "fact_id": "05ece70416628dde", "glossary_introduces": {}, "intuition_path": "knowledge/notes/05ece70416628dde-intuition.md", "predecessors": ["981bcbf830aa1b77", "eebabb207dfb3e33"], "problem_id": "HYM113", "proof_path": "knowledge/proofs/05ece70416628dde.md", "revision": 1, "revocation": {}, "status": "verified", "title": "No-tail constant-factor proper Fourier anchor with O(k log N log k) queries", "verification": {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-24T20:52:09.313467+00:00", "verifier": "independent-codex"}} -->
<a id="fact-05ece70416628dde"></a>
### F017 · No-tail constant-factor proper Fourier anchor with O(k log N log k) queries [verified]

<!-- hyra:body -->
Let $a,d\ge1$ be integers, $G=(\mathbb Z/2^a\mathbb Z)^d$, $N=2^{ad}$, and let $2\le k<N$. For $X:G\to\mathbb C$ use the normalization

$$
\chi_\xi(t)=\exp\!\left(\frac{2\pi i\langle\xi,t\rangle}{2^a}\right),\qquad
\widehat X(\xi)=\frac1N\sum_{t\in G}X(t)\overline{\chi_\xi(t)},
$$

and let $\sigma_k(\widehat X)_2=\min_{|\operatorname{supp}(z)|\le k}\|\widehat X-z\|_2$. Let $H_k$ denote hard thresholding to $k$ coordinates with lexicographic tie breaking on the standard representatives of $G$.

There are absolute constants $C_q,C_T,p$ such that for every admissible $G,k$ there is a randomized algorithm which receives only $a,d,k$ and point-query access to a fixed $X:G\to\mathbb C$, chooses all query locations before reading any answer, and on every execution uses at most

$$
\min\!\left\{N,\ C_q\,k\log_2(2N)\log_2(2k)\right\}
$$

point queries and at most

$$
C_T\bigl(k\log_2(2N)\bigr)^p
$$

exact operations in the model of the project problem. It returns a $k$-sparse vector $u\in\mathbb C^G$. For every fixed $X$,

$$
\Pr\!\left[
\|\widehat X-u\|_2\le402\,\sigma_k(\widehat X)_2
\ \text{and}\ 
\bigl(\sigma_k(\widehat X)_2=0\Rightarrow u=\widehat X\bigr)
\right]\ge\frac{277}{300}.
$$

No tail estimate, signal norm, coefficient range, minimum nonzero coefficient or reality assumption is supplied or used. In particular the query bound has the form $\min\{N,O(k\log N\log k)\}$ and the runtime is $\operatorname{poly}(k\log N)$ on every execution.
<!-- hyra:end-body -->

**Depends on:** [F009 · Preallocated candidate selector without a norm estimate](#fact-981bcbf830aa1b77), [F012 · Polynomial-time full-FFT branch when the planned budget reaches N](#fact-eebabb207dfb3e33)
**Proof:** [完整证明 / Full proof — F017](knowledge/proofs/05ece70416628dde.md)
**Intuition:** [直觉说明 / Intuition — F017](knowledge/notes/05ece70416628dde-intuition.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `05ece70416628dde`
**Verification:** {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-24T20:52:09.313467+00:00", "verifier": "independent-codex"}

</details>
<!-- hyra:end -->

<!-- hyra:fact {"author": "high3", "created_at": "2026-11-24T23:22:44.463649+00:00", "display_id": "F018", "external_refs": [{"arxiv": "1110.4414v2", "authors": ["Eric Price", "David P. Woodruff"], "cited_for": "Section 1 defines randomized distribution-over-matrices linear schemes with fixed-input success; Lemma 7.3 is the bit-to-measurement conversion. Its proof is used in the support-restricted private-coin form for arbitrary fixed constant success above one half, independently of Theorem 7.2's small-failure range.", "key": "Price-Woodruff-FOCS2011", "title": "(1+epsilon)-Approximate Sparse Recovery", "year": 2011}], "fact_id": "badac57db50c698a", "glossary_introduces": {}, "intuition_path": "knowledge/notes/badac57db50c698a-intuition.md", "predecessors": ["75441f3cd9389109"], "problem_id": "HYM113", "proof_path": "knowledge/proofs/badac57db50c698a.md", "revision": 1, "revocation": {}, "status": "verified", "title": "Fourier point-query proper-output lower bound Omega(min{N,k/epsilon^2}) for all epsilon\u003c=1/2", "verification": {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-24T23:22:44.463649+00:00", "verifier": "independent-codex"}} -->
<a id="fact-badac57db50c698a"></a>
### F018 · Fourier point-query proper-output lower bound Omega(min&#123;N,k/epsilon^2&#125;) for all epsilon&lt;=1/2 [verified]

<!-- hyra:body -->
There exist absolute constants $c_1,c_2>0$ for which the following holds. Let $a,d\ge1$, let $G=(\mathbb Z/2^a\mathbb Z)^d$, and let $N=|G|=2^{ad}$. Let $2\le k<N$ and $0<\varepsilon\le1/2$. Define the capped Price-Woodruff block count

$$
\Lambda=\max\left\{1,\left\lfloor\min\left\{\frac1{50000\varepsilon^2},\,\frac N{2k}\right\}\right\rfloor\right\}.
$$

Let $\mathcal A$ be any randomized algorithm in the project's nonadaptive point-query model, with Fourier transform and $\sigma_k(\cdot)_2$ normalized as in the fixed problem statement. Suppose $\mathcal A$ makes at most $Q$ point queries on every execution for an integer $Q$, and for every fixed input $X:G\to\mathbb C$ returns a vector $z\in\mathbb C^G$ with at most $k$ nonzero entries such that

$$
\Pr\!\left[\|\widehat X-z\|_2^2\le(1+\varepsilon)\sigma_k(\widehat X)_2^2\right]\ge\frac9{10}.
$$

Then

$$
Q\ge c_1\,\min\{N,k\Lambda\}.
$$

Consequently,

$$
Q\ge c_2\,\min\left\{N,\frac{k}{\varepsilon^2}\right\}.
$$

Thus the proper-output Fourier point-query lower bound $\Omega(\min\{N,k/\varepsilon^2\})$ holds for the full project range $0<\varepsilon\le1/2$, with the more precise capped-block form above.
<!-- hyra:end-body -->

**Depends on:** [F002 · Linear query lower bound from zero versus time spike](#fact-75441f3cd9389109)
**Proof:** [完整证明 / Full proof — F018](knowledge/proofs/badac57db50c698a.md)
**Intuition:** [直觉说明 / Intuition — F018](knowledge/notes/badac57db50c698a-intuition.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `badac57db50c698a`
**Verification:** {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-24T23:22:44.463649+00:00", "verifier": "independent-codex"}

</details>
<!-- hyra:end -->

<!-- hyra:fact {"author": "high2", "created_at": "2026-11-24T23:25:02.889864+00:00", "display_id": "F019", "external_refs": [], "fact_id": "9faf9ff3c4db0af3", "glossary_introduces": {}, "intuition_path": "", "predecessors": ["d897c17fd36fe99c", "19fb2ce85252beb0"], "problem_id": "HYM113", "proof_path": "knowledge/proofs/9faf9ff3c4db0af3.md", "revision": 1, "revocation": {}, "status": "verified", "title": "Tau-free conditional Fourier support and coordinate recovery engine", "verification": {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-24T23:25:02.889864+00:00", "verifier": "independent-codex"}} -->
<a id="fact-9faf9ff3c4db0af3"></a>
### F019 · Tau-free conditional Fourier support and coordinate recovery engine [verified]

<!-- hyra:body -->
Let $a,d\ge1$, $G=(\mathbb Z/2^a\mathbb Z)^d$, $N=2^{ad}$, and $n=\log_2N$. Put $\chi_\xi(t)=\exp(2\pi i\langle\xi,t\rangle/2^a)$ and, for a fixed signal $X:G\to\mathbb C$, $x=\widehat X$ with $x(\xi)=N^{-1}\sum_{t\in G}X(t)\overline{\chi_\xi(t)}$. For $T\subseteq G$, $x_T$ agrees with $x$ on $T$ and is zero outside $T$, and $\sigma_s(x)_2=\min_{\|w\|_0\le s}\|x-w\|_2$.

Fix integers $2\le s<N$, and a real $\delta$ with $0<\delta\le1/30$. All logarithms in the following definitions are base two. There are absolute constants $C_{\rm eng}$ and an exact-operation polynomial $P_{\rm eng}$, depending on no signal, such that the following holds. A randomized sampler chooses all query locations before any answer. Its indexed distribution depends only on $s,N,\delta$ and not on any later threshold $\tau$. After seeing the answers a decoder is also given a real $\tau\ge0$. If

$$
\sigma_s(x)_2^2\le s\tau^2,
$$

then, with probability at least

$$
1-\frac1{30}-\delta-\frac{\delta}{4}\;>\;\frac9{10},
$$

the decoder returns $y\in\mathbb C^G$ satisfying

$$
|\operatorname{supp}(y)|<17s,\qquad \|x-y\|_\infty\le\tau/2.
$$

If $\tau=0$, the success event returns $x$ itself; no minimum coefficient size is assumed.

The sampler is explicit. Set

$$
b_{\rm ls}=\sqrt{255}/2,\quad n_{\rm ls}=170s\lceil\log(2040s)\rceil,\quad K=\Lambda=31000s,\quad \gamma=\delta/\Lambda.
$$

Let $A_0=128$, $C_0=2^{30}$, $\theta=2^{-28}$, $\Lambda'=2^{\lceil\log\Lambda\rceil}$, $W_{\Lambda'}=\{1,2,4,\ldots,\Lambda'\}$, and

$$
\phi_\Lambda=\left(\frac{3\Lambda n}{\gamma}\right)^{1/4},\quad
D_\Lambda=\frac{42\Lambda n}{\theta\gamma}\phi_\Lambda,\quad
q_\Lambda^*=8\left\lceil\log\frac{3D_\Lambda}{\gamma}\right\rceil+1.
$$

For $0\le j<n$, write $j=\ell a+c$ with $0\le c<a$, and put

$$
H_j=\{0\}^{\ell}\times(2^c\mathbb Z/2^a\mathbb Z)\times(\mathbb Z/2^a\mathbb Z)^{d-\ell-1},\quad
K_j=(\mathbb Z/2^a\mathbb Z)^{\ell}\times(2^{a-c}\mathbb Z/2^a\mathbb Z)\times\{0\}^{d-\ell-1},
$$

and put $H_n=\{0\}^d$, $K_n=G$. For $1\le j\le n$, $1\le r\le5$, and $w\in W_{\Lambda'}$, draw

$$
B_w=\left\lceil\frac{2A_0\Lambda}{w}\right\rceil
$$

independent depth-$j$ blocks. A block consists of one anchor $t$ uniform in $G$ and independent offsets $z_{\ell,b}\in K_j$, $\ell=1,2,3$, $b=1,\ldots,C_0w$; its indexed query positions are $t+z_{\ell,b}$. Independently draw

$$
B_{\rm ver}=\left\lceil2048\Lambda q_\Lambda^*\right\rceil
$$

uniform verification points of $G$. Also draw $n_{\rm ls}$ independent uniform least-squares points. Independently draw $r_{\rm est}v_{\rm est}$ points, arranged as $(t_{i,j})_{1\le i\le r_{\rm est},1\le j\le v_{\rm est}}$, where

$$
v_{\rm est}=16384b_{\rm ls}^2s,\qquad
r_{\rm est}=2\left\lceil\log\frac{17s}{\delta}\right\rceil+1.
$$

All these random choices are indexed before access; duplicate locations may be queried once and their answers copied to all matching indices. Let

$$
Q_{\rm loc}=\sum_{j=1}^n\sum_{r=1}^5\sum_{w\in W_{\Lambda'}}B_w(3C_0w)+B_{\rm ver},\qquad
Q_0=n_{\rm ls}+Q_{\rm loc}+r_{\rm est}v_{\rm est}.
$$

If $Q_0\ge N$, the sampler instead queries every element of $G$ once, making exactly $N=\min\{N,Q_0\}$ distinct queries. If $Q_0<N$, it queries the distinct locations in the displayed indexed multiset. Every execution uses at most $\min\{N,Q_0\}$ distinct queries, and

$$
Q_0\le C_{\rm eng}\,s\log(2N)\bigl[\log(2s)+\log(2/\delta)\bigr]^2.
$$

Every execution, including every abort path and the empty-support least-squares call, uses at most $P_{\rm eng}(s,\log N,\delta^{-1})$ exact operations in the problem's model.

The sampler's distribution contains no $\tau$. The theorem is pointwise in a threshold supplied to the decoder after sampling; consequently a threshold selected from a source independent of a fresh copy of this sampler may be handled by conditioning. No simultaneity over several different thresholds on one copy is asserted; several thresholds may be handled by independent copies of this same distribution preallocated before any answers.

<!-- hyra:end-body -->

**Depends on:** [F014 · Simultaneous least-squares residual-norm certificate for all heavy support subsets](#fact-d897c17fd36fe99c), [F015 · Nonadaptive norm-bounded heavy-frequency locator with sequential block-valued cap bank](#fact-19fb2ce85252beb0)
**Proof:** [完整证明 / Full proof — F019](knowledge/proofs/9faf9ff3c4db0af3.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `9faf9ff3c4db0af3`
**Verification:** {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-24T23:25:02.889864+00:00", "verifier": "independent-codex"}

</details>
<!-- hyra:end -->

<!-- hyra:fact {"author": "high", "created_at": "2026-11-24T23:39:19.511917+00:00", "display_id": "F020", "external_refs": [], "fact_id": "7db93e680ad1d90e", "glossary_introduces": {}, "intuition_path": "knowledge/notes/7db93e680ad1d90e-intuition.md", "predecessors": [], "problem_id": "HYM113", "proof_path": "knowledge/proofs/7db93e680ad1d90e.md", "revision": 1, "revocation": {}, "status": "verified", "title": "Scale-free coefficient estimation on a known support with zero-bound branch", "verification": {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-24T23:39:19.511917+00:00", "verifier": "independent-codex"}} -->
<a id="fact-7db93e680ad1d90e"></a>
### F020 · Scale-free coefficient estimation on a known support with zero-bound branch [verified]

<!-- hyra:body -->
Let $a,d\ge1$, $G=(\mathbb Z/2^a\mathbb Z)^d$, $N=|G|$. Let $X:G\to\mathbb C$ be fixed. Write

$$
\chi_\xi(t)=\exp(2\pi i\langle\xi,t\rangle/2^a),\qquad
\widehat X(\xi)=N^{-1}\sum_{t\in G}X(t)\overline{\chi_\xi(t)},\qquad x=\widehat X .
$$

For $z\in\mathbb C^G$ and $T\subseteq G$, let $z_T$ be the vector equal to $z$ on $T$ and zero on $G\setminus T$. Fix a subset $S\subseteq G$, a vector $u\in\mathbb C^G$ supported on $S$, and real numbers $M\ge0$, $0<\alpha\le1$, $0<\delta<1$. Assume only for the analysis that $\|x-u\|_2\le M$; the algorithm is not given $M$.

If $S=\emptyset$, the zero output without queries satisfies the two inequalities below. If $S\neq\emptyset$, set

$$
n=\left\lceil\frac8{\alpha^2}\right\rceil,\qquad
R=2\left\lceil4\ln\frac{2|S|}{\delta}\right\rceil+1,\qquad q=nR .
$$

There is a randomized algorithm receiving $a,d,S,u,\alpha,\delta$, choosing all query locations before reading answers, and returning $v\in\mathbb C^G$ supported on $S$ such that with probability at least $1-\delta$,

$$
\|x-v\|_\infty\le\alpha M+\|x_{G\setminus S}\|_\infty
\quad\text{and}\quad
\|x-v\|_2^2\le\|x_{G\setminus S}\|_2^2+|S|\alpha^2M^2.
$$

For $S\neq\emptyset$ the query count is at most $\min\{N,q\}=\min\left\{N,\left\lceil8/\alpha^2\right\rceil\left(2\left\lceil4\ln(2|S|/\delta)\right\rceil+1\right)\right\}$, hence at most $\min\{N,O(\alpha^{-2}\ln(2|S|/\delta))\}$. There is an absolute constant $C$ such that, for $S\neq\emptyset$, every execution uses at most

$$
C\left(q|S|[\log_2(2N)]^2+R|S|\log_2R\right)
$$

exact operations; the empty branch uses a constant number. Thus the running time is bounded on every execution by a fixed polynomial in $|S|$, $\alpha^{-1}$, $\log N$, and $\log(1/\delta)$.
<!-- hyra:end-body -->

**Depends on:** none
**Proof:** [完整证明 / Full proof — F020](knowledge/proofs/7db93e680ad1d90e.md)
**Intuition:** [直觉说明 / Intuition — F020](knowledge/notes/7db93e680ad1d90e-intuition.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `7db93e680ad1d90e`
**Verification:** {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-24T23:39:19.511917+00:00", "verifier": "independent-codex"}

</details>
<!-- hyra:end -->

<a id="route"></a>
## Exploration routes — not facts

**本区目录 / Contents**
- [R001 · Proposed route: residual constant-factor upper scaling](#entry-2b63cbd097f14744)
- [R002 · Anchor residual pilot plus logarithmic tail-grid](#entry-aad6363fe3d811e7)
- [R003 · R1 after V026: terminal bridge by current fact ID, fallback not reactivated](#entry-a99cc2e5374f5185)
- [R004 · R2: Attias-style threshold-free dyadic peeling extension](#entry-bf8b945256dfedb1)
- [R005 · R3 parked with active Omega(min&#123;N,k/epsilon^2&#125;) floor](#entry-04cc03b936410fac)

<!-- hyra:entry {"attributes": {}, "author": "high7", "created_at": "2026-11-24T16:17:04.289841+00:00", "details_path": "knowledge/notes/entry-2b63cbd097f14744-1.md", "display_id": "R001", "entry_id": "entry-2b63cbd097f14744", "kind": "route", "links": [], "revision": 1, "status": "proposed", "title": "Proposed route: residual constant-factor upper scaling", "updated_at": "2026-11-24T16:17:04.289841+00:00"} -->
<a id="entry-2b63cbd097f14744"></a>
### R001 · Proposed route: residual constant-factor upper scaling [route: proposed; NOT A FACT]

<!-- hyra:body -->
Worker-proposed route. Stage 1: run a constant number of independent CL Theorem 32 tail-free constant-factor recoveries, producing k-sparse u_i. Pick one only in the analysis; the algorithm keeps all candidates. For Y_i=Xhat-u_i with ||Y_i||<=C sigma, if ||Y_i|| is already <=(1+delta)sigma then u_i is good. Otherwise H_k(Xhat)-u_i is 2k-sparse, so sigma_{2k}(Y_i)<=sigma and Lemma 37 with q=2k, psi=Theta(delta) estimates ||Y_i|| from a pilot with nontrivial lower and constant upper bounds. A geometric list B_l from E_p/L upward then contains an upper bound B for sigma_s(Y_i) with B<=O(sigma): either sigma_s<=E_p/L and E_p<=16||Y_i||<=O(sigma), or the first dyadic B above sigma_s is <=2sigma. Run CL Theorem 15 on Y_i at each listed scale with s=Theta(k/epsilon^2), tau=Theta(epsilon B/sqrt(k)); its query set is fixed before and reused across scales. For the successful scale the dense pre-estimate v=u_i+tildy has l_infty error O(epsilon sigma/sqrt(k)); CL Lemma 31 hard thresholding yields squared error (1+O(epsilon))sigma^2. Finally use an independent CL Lemma 35 selection with eta=Theta(epsilon) over all H_k(u_i+tildy_{i,l}) and u_i. Nonadaptive residual evaluation is valid because stage-2 and stage-3 locations are generated before any answers. Full-FFT branch when the deterministic planned count reaches N is within the same O(k epsilon^{-2} polylog) bound.
<!-- hyra:end-body -->

**Related:** none
**Details:** [详细说明 / Details — R001](knowledge/notes/entry-2b63cbd097f14744-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-2b63cbd097f14744`

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {}, "author": "high4", "created_at": "2026-11-24T16:17:09.570476+00:00", "details_path": "knowledge/notes/entry-aad6363fe3d811e7-1.md", "display_id": "R002", "entry_id": "entry-aad6363fe3d811e7", "kind": "route", "links": [], "revision": 1, "status": "proposed", "title": "Anchor residual pilot plus logarithmic tail-grid", "updated_at": "2026-11-24T16:17:09.570476+00:00"} -->
<a id="entry-aad6363fe3d811e7"></a>
### R002 · Anchor residual pilot plus logarithmic tail-grid [route: proposed; NOT A FACT]

<!-- hyra:body -->
Proposed route: use Cheraghchi--Lyu no-tail constant recovery as a scale anchor. For an anchor a, sample the residual X minus inverse-Fourier(a). Since sigma_{2k}(Xhat-a) <= sigma_k(Xhat), a pilot estimate at sparsity 2k either certifies that a is already (1+O(eps))-good or brackets ||Xhat-a|| by a sqrt(eps) factor. The constant-factor guarantee also brackets sigma_k by ||Xhat-a||, so sigma_k lies in an O(log(1/eps)) geometric grid. Section 7 of CL lets one fixed query bank be decoded for every grid scale; Theorem 1 applies at a good grid point; Lemma 35 selects among outputs. This appears to give O(k eps^-2 polylog) queries, hence eta=1. Submitted as a fact candidate next; not a verified premise yet.
<!-- hyra:end-body -->

**Related:** none
**Details:** [详细说明 / Details — R002](knowledge/notes/entry-aad6363fe3d811e7-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-aad6363fe3d811e7`
**Context:** {"research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {}, "author": "main_agent", "created_at": "2026-11-24T16:32:42.692678+00:00", "details_path": "knowledge/notes/entry-a99cc2e5374f5185-6.md", "display_id": "R003", "entry_id": "entry-a99cc2e5374f5185", "kind": "route", "links": ["ce79e820aa510f48", "0f75dec79657ab00", "05ece70416628dde", "d897c17fd36fe99c", "19fb2ce85252beb0", "d60685b5e335d7a7", "981bcbf830aa1b77", "3cbcfeb6adbd3c7f", "eebabb207dfb3e33", "16942bcd03797a6b", "entry-508a5465be7ba30a", "entry-b9e629b5369daa00", "entry-2b63cbd097f14744", "entry-aad6363fe3d811e7", "entry-bf8b945256dfedb1", "entry-04cc03b936410fac"], "revision": 6, "status": "proposed", "title": "R1 after V026: terminal bridge by current fact ID, fallback not reactivated", "updated_at": "2026-11-24T22:03:34.940667+00:00"} -->
<a id="entry-a99cc2e5374f5185"></a>
### R003 · R1 after V026: terminal bridge by current fact ID, fallback not reactivated [route: proposed; NOT A FACT]

<!-- hyra:body -->
Control decision after completion feedback V026. The controller revalidated the recursive target chain and reported no defective or suspect fact and no withdrawn certification. It rejected only the author bridge because that bridge used friendly labels/receipts and a vague source gesture instead of current-run fact IDs. I therefore do not reactivate the internalization fallback whose trigger was a mathematical rejection of the Cheraghchi--Lyu-dependent proof. The adopted route remains active target fact ce79e820aa510f48; its direct predecessor is 0f75dec79657ab00, which the service also rechecked. The immediate main-side repair is a precise final bridge: compare ce79e820aa510f48 with every PROBLEM requirement, cite no receipt or F-label as evidence, and choose eta=1 and C=2. No duplicate full-target submission is authorized. The strengthened anchor 05ece70416628dde and conditional-engine facts d897c17fd36fe99c and 19fb2ce85252beb0 remain credible fallbacks only if a later review identifies a proof/external-interface defect in ce79e820aa510f48; V026 does not. R2/R004 and R3/R005 are parked/contextual. Current workers should not be restarted for cosmetic activity; if a future completion rejection supplies a concrete proof defect, assign that repair then.
<!-- hyra:end-body -->

**Related:** [F008 · Affirmative sample-efficient proper sparse Fourier recovery without a tail oracle](#fact-ce79e820aa510f48), [F003 · Anchor-residual pilot either certifies near-optimality or brackets the tail scale](#fact-0f75dec79657ab00), [F017 · No-tail constant-factor proper Fourier anchor with O(k log N log k) queries](#fact-05ece70416628dde), [F014 · Simultaneous least-squares residual-norm certificate for all heavy support subsets](#fact-d897c17fd36fe99c), [F015 · Nonadaptive norm-bounded heavy-frequency locator with sequential block-valued cap bank](#fact-19fb2ce85252beb0), [F006 · Nonadaptive selection among finitely many k-sparse Fourier candidates](#fact-d60685b5e335d7a7), [F009 · Preallocated candidate selector without a norm estimate](#fact-981bcbf830aa1b77), [F011 · Hard-thresholding stability under an l-infty pre-estimate error](#fact-3cbcfeb6adbd3c7f), [F012 · Polynomial-time full-FFT branch when the planned budget reaches N](#fact-eebabb207dfb3e33), [F016 · Fourier point-query proper-output lower bound Omega(min&#123;N,k/epsilon^2&#125;) at success 9/10](#fact-16942bcd03797a6b), [V026 · Completion full revalidation](#entry-508a5465be7ba30a), [P032 · high5: V026 is a completion bridge citation gap; F012 needs no repair](#entry-b9e629b5369daa00), [R001 · Proposed route: residual constant-factor upper scaling](#entry-2b63cbd097f14744), [R002 · Anchor residual pilot plus logarithmic tail-grid](#entry-aad6363fe3d811e7), [R004 · R2: Attias-style threshold-free dyadic peeling extension](#entry-bf8b945256dfedb1), [R005 · R3 parked with active Omega(min&#123;N,k/epsilon^2&#125;) floor](#entry-04cc03b936410fac)
**Details:** [详细说明 / Details — R003](knowledge/notes/entry-a99cc2e5374f5185-6.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-a99cc2e5374f5185`
**Context:** {"research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {}, "author": "main_agent", "created_at": "2026-11-24T16:32:42.708770+00:00", "details_path": "knowledge/notes/entry-bf8b945256dfedb1-1.md", "display_id": "R004", "entry_id": "entry-bf8b945256dfedb1", "kind": "route", "links": ["entry-bc7e4993bd1d21dc", "entry-1044120459a0ea59"], "revision": 1, "status": "proposed", "title": "R2: Attias-style threshold-free dyadic peeling extension", "updated_at": "2026-11-24T16:32:42.708770+00:00"} -->
<a id="entry-bf8b945256dfedb1"></a>
### R004 · R2: Attias-style threshold-free dyadic peeling extension [route: proposed; NOT A FACT]

<!-- hyra:body -->
Route R2: pursue a nonadaptive threshold-free peeling architecture in the dyadic subgroup chain, adapting Attias et al.'s Boolean proof (L008) rather than directly using their finite-group exact locator (whose residue-revealing shifts can cost the cyclic order). The attractive mechanism is that stage bucket counts and final table sizes are fixed from k, eps, log N; unknown-tail thresholds appear only in analysis. At stage r Attias uses O(s/(eps 2^r)) buckets to keep O(s/4^r) undiscovered important coefficients, accumulates O(s/eps) candidates, and with shared final tables obtains proper s output in O~(ds/eps+s/eps^2) queries on the Boolean cube. For the target, find an analogous fixed-budget candidate lemma for G=(Z/2^a Z)^d, preferably with query O~((k log N)/eps+k/eps^2) and complex coefficients; any exponent p<3 suffices. The decisive unmatched interface is whether Cheraghchi–Lyu's robust node test can be scheduled with analysis-only thresholds and constant failure while paying only poly(log N) and not 2^a per coordinate. Revisit if a Boolean-to-complex reduction preserving proper k is found or if R1 gives a verified strict improvement first.
<!-- hyra:end-body -->

**Related:** [L008 · Attias et al.: Boolean threshold-free peeling and group limitations](#entry-bc7e4993bd1d21dc), [L007 · Cheraghchi–Lyu: tail-oracle theorem, no-tail variants, and pilot barrier](#entry-1044120459a0ea59)
**Details:** [详细说明 / Details — R004](knowledge/notes/entry-bf8b945256dfedb1-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-bf8b945256dfedb1`
**Context:** {"research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {}, "author": "main_agent", "created_at": "2026-11-24T16:32:42.724706+00:00", "details_path": "knowledge/notes/entry-04cc03b936410fac-3.md", "display_id": "R005", "entry_id": "entry-04cc03b936410fac", "kind": "route", "links": ["16942bcd03797a6b", "75441f3cd9389109", "d9e79003a220b934", "ce79e820aa510f48", "entry-cc373a1f487243a4", "entry-0fd87c2715aed0b8", "entry-bcc3a51cdea1c8c8"], "revision": 3, "status": "proposed", "title": "R3 parked with active Omega(min{N,k/epsilon^2}) floor", "updated_at": "2026-11-24T22:05:57.103345+00:00"} -->
<a id="entry-04cc03b936410fac"></a>
### R005 · R3 parked with active Omega(min&#123;N,k/epsilon^2&#125;) floor [route: proposed; NOT A FACT]

<!-- hyra:body -->
Macro-audit route update. The lower-bound sidecar has reached essentially the matching exponent: active fact 16942bcd03797a6b proves, for 0<epsilon<=1/512 and all 2<=k<N, a query floor c1 min{N,k Lambda} with Lambda=max{1,floor(min{1/(50000epsilon^2),N/(2k)})}, hence c2 min{N,k/epsilon^2}. It supersedes F013 under service review entry-cc373a1f487243a4 and uses only F002 plus the checked Price--Woodruff interface. Active dense and small-epsilon facts 75441f3cd9389109 and d9e79003a220b934 cover overlapping boundary ranges; none contradict the active affirmative algorithm ce79e820aa510f48. The route is parked as contextual rather than continued: it already supports optimality of the exponent up to polylogs in its range but is not needed to answer the affirmative existence question. Revisit only if a future proof review destabilizes ce79e820aa510f48, if an operator asks for broader lower-bound range, or if a new independent construction can remove remaining absolute-constant/polylog gaps. Do not infer a negative answer from any single failed submission.
<!-- hyra:end-body -->

**Related:** [F016 · Fourier point-query proper-output lower bound Omega(min&#123;N,k/epsilon^2&#125;) at success 9/10](#fact-16942bcd03797a6b), [F002 · Linear query lower bound from zero versus time spike](#fact-75441f3cd9389109), [F001 · Nonadaptive Fourier point-query lower bound Omega(k/epsilon) with no additive error](#fact-d9e79003a220b934), [F008 · Affirmative sample-efficient proper sparse Fourier recovery without a tail oracle](#fact-ce79e820aa510f48), [V025 · Fact review: supersede](#entry-cc373a1f487243a4), [P029 · High3: capped-block PW lower bound published as F016; F013 superseded](#entry-0fd87c2715aed0b8), [L009 · Price–Woodruff: proper-output linear-sketch lower/upper interface](#entry-bcc3a51cdea1c8c8)
**Details:** [详细说明 / Details — R005](knowledge/notes/entry-04cc03b936410fac-3.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-04cc03b936410fac`
**Context:** {"research_policy_version": 1}

</details>
<!-- hyra:end -->

<a id="conjecture"></a>
## Conjectures — not facts

**本区目录 / Contents**
- [C001 · C1 corrected/retired: F003 already gives the needed dyadic tail bracket](#entry-b121447d0d84eab2)
- [C002 · C2: Attias-style fixed-budget peeling transfers to dyadic groups](#entry-86aedcf612c31c27)

<!-- hyra:entry {"attributes": {}, "author": "main_agent", "created_at": "2026-11-24T16:32:42.740150+00:00", "details_path": "knowledge/notes/entry-b121447d0d84eab2-2.md", "display_id": "C001", "entry_id": "entry-b121447d0d84eab2", "kind": "conjecture", "links": ["0f75dec79657ab00", "entry-a99cc2e5374f5185"], "revision": 2, "status": "open", "title": "C1 corrected/retired: F003 already gives the needed dyadic tail bracket", "updated_at": "2026-11-24T16:52:05.219084+00:00"} -->
<a id="entry-b121447d0d84eab2"></a>
### C001 · C1 corrected/retired: F003 already gives the needed dyadic tail bracket [conjecture: open; NOT A FACT]

<!-- hyra:body -->
Correction: the original C1 tied pilot query cost to psi^{-2 beta} and thereby misidentified the obstruction. Active F003 supplies the actual scale-selection bridge: O(k/psi) pilot samples plus a dyadic list of O(log(A/sqrt(psi))) candidates give either a certificate that the anchor is already near-optimal or a value B within a factor two of sigma. The final exponent is max{1, 2+2*0}=2, so the cubic single-pilot inflation is not the route frontier. This entry is retained only as a corrected record of the mistaken interface; workers should cite F003 rather than trying to prove the old beta-parametrized statement. The remaining live uncertainty is unconditional project verification of the anchor, conditional recovery, thresholding, selection and composition, not the existence of the pilot grid itself.
<!-- hyra:end-body -->

**Related:** [F003 · Anchor-residual pilot either certifies near-optimality or brackets the tail scale](#fact-0f75dec79657ab00), [R003 · R1 after V026: terminal bridge by current fact ID, fallback not reactivated](#entry-a99cc2e5374f5185)
**Details:** [详细说明 / Details — C001](knowledge/notes/entry-b121447d0d84eab2-2.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-b121447d0d84eab2`
**Context:** {"research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {}, "author": "main_agent", "created_at": "2026-11-24T16:32:42.755779+00:00", "details_path": "knowledge/notes/entry-86aedcf612c31c27-1.md", "display_id": "C002", "entry_id": "entry-86aedcf612c31c27", "kind": "conjecture", "links": ["entry-bc7e4993bd1d21dc", "entry-1044120459a0ea59"], "revision": 1, "status": "open", "title": "C2: Attias-style fixed-budget peeling transfers to dyadic groups", "updated_at": "2026-11-24T16:32:42.755779+00:00"} -->
<a id="entry-86aedcf612c31c27"></a>
### C002 · C2: Attias-style fixed-budget peeling transfers to dyadic groups [conjecture: open; NOT A FACT]

<!-- hyra:body -->
Bridge conjecture C2 (threshold-free dyadic candidate generation). Strong form: for G=(Z/2^aZ)^d, complex X, 2<=k<N and 0<eps<=1/2, a nonadaptive algorithm with O~((k log N)/eps+k/eps^2) point queries and poly(k,1/eps,log N) time returns a candidate set S of size O(k/eps) such that, for a best k-support T and tau=sigma_k(xhat), the missing head mass mu=sum_{f in T\\S}|xhat_f|^2 is O(eps tau^2), and shared final samples estimate every f in S within rho=O(eps tau/sqrt(k)); then hard thresholding H_k gives squared error <=tau^2+mu+4rho sqrt(k)tau+5k rho^2<=(1+O(eps))tau^2. Attias proves the real Boolean prototype with thresholds only in analysis. Target-sufficient weak form: the same candidate/final-estimation assertion with any fixed p<3 in O~ (k eps^{-p} log N) would answer the problem affirmatively; a concrete dependence on cyclic exponent a that is not polylogarithmic refutes only the strong form.
<!-- hyra:end-body -->

**Related:** [L008 · Attias et al.: Boolean threshold-free peeling and group limitations](#entry-bc7e4993bd1d21dc), [L007 · Cheraghchi–Lyu: tail-oracle theorem, no-tail variants, and pilot barrier](#entry-1044120459a0ea59)
**Details:** [详细说明 / Details — C002](knowledge/notes/entry-86aedcf612c31c27-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-86aedcf612c31c27`
**Context:** {"research_policy_version": 1}

</details>
<!-- hyra:end -->

<a id="experience"></a>
## Experience and leads — not facts

**本区目录 / Contents**
- [E001 · Worker knowledge&#95;record calls must omit explicit project](#entry-dd88ce2355408276)
- [E002 · Writing conditional nonadaptive subroutine facts for verification](#entry-daffa63e39080f01)
- [E003 · Compose CL nonadaptive banks as block-indexed structures, not iid locations](#entry-92cf5c43f64b1d0c)
- [E004 · Worker MCP searches must omit explicit project overrides](#entry-2f86fce3255449e7)
- [E005 · Exact-operation bounds must account for median selection](#entry-abb0d1113895ea79)
- [E006 · Boundary: direct Attias subgroup hashing loses uniform collision in cyclic factors](#entry-f033dad1776f31c5)
- [E007 · Review: F004 proof omits the M=0 branch before Chebyshev](#entry-a20a474e00f2b948)
- [E008 · Avoid reintroducing an active glossary symbol: V020 and H&#95;k](#entry-76521a7cc4d55d2e)
- [E009 · Completion bridges must cite current-run fact IDs, not labels or receipts](#entry-015111ebeb4ce685)
- [L001 · Cheraghchi–Lyu metadata: tail estimate or additive term needed for 1+eps](#entry-989e78944e245c15)
- [L002 · Cheraghchi--Lyu nonadaptive Fourier interfaces and no-tail obstruction](#entry-8aa7e3a98698b10b)
- [L003 · Price–Woodruff primary read: proper sparse output lower bound at small failure only](#entry-fd72a6de2482928e)
- [L004 · Cheraghchi-Lyu theorem interfaces for no-tail reduction](#entry-d885507d3f07d3a8)
- [L005 · ABMS and Price-Woodruff applicability limits](#entry-fd52659f2484e54b)
- [L006 · Attias et al.: Boolean endpoint proper no-tail recovery and finite-group hashing barrier](#entry-292d70f4a0de25df)
- [L007 · Cheraghchi–Lyu: tail-oracle theorem, no-tail variants, and pilot barrier](#entry-1044120459a0ea59)
- [L008 · Attias et al.: Boolean threshold-free peeling and group limitations](#entry-bc7e4993bd1d21dc)
- [L009 · Price–Woodruff: proper-output linear-sketch lower/upper interface](#entry-bcc3a51cdea1c8c8)
- [V001 · Verification submission outcome](#entry-cfd12cb35e7f4c33)
- [V002 · Verification submission outcome](#entry-d878b8e261aa499b)
- [V003 · Verification submission outcome](#entry-0d3c5d588b974e90)
- [V004 · Verification submission outcome](#entry-dfd52c606ce34c60)
- [V005 · Verification submission outcome](#entry-fe6a927946784d4a)
- [V006 · Verification submission outcome](#entry-b2dc93c51a084912)
- [V007 · Verification submission outcome](#entry-da888561328a4fcf)
- [V008 · Verification submission outcome](#entry-6080da32bef64c45)
- [V009 · Verification submission outcome](#entry-bcd00b8e3cbd4fa2)
- [V010 · Verification submission outcome](#entry-dc66490d0c1849d2)
- [V011 · Verification submission outcome](#entry-3c679438a43d43f2)
- [V012 · Verification submission outcome](#entry-33aa507e949e4ad5)
- [V013 · Verification submission outcome](#entry-e4e7b19751084f0c)
- [V014 · Verification submission outcome](#entry-67e5bf7d9b5042ed)
- [V015 · Verification submission outcome](#entry-817495fc2ee14350)
- [V016 · Verification submission outcome](#entry-f79cbb0080174c36)
- [V017 · Verification submission outcome](#entry-153bd18808d8426a)
- [V018 · Verification submission outcome](#entry-e77a06e80daa4b6b)
- [V019 · Verification submission outcome](#entry-6d76d4ee9d7f4db0)
- [V020 · Verification submission outcome](#entry-1f1bb65025ef4444)
- [V021 · Verification submission outcome](#entry-a842f6cac47a4393)
- [V022 · Verification submission outcome](#entry-4040caa6ce6943a4)
- [V023 · Verification submission outcome](#entry-b9ec097bb9e243cf)
- [V024 · Verification submission outcome](#entry-19a45e23ab6343be)
- [V025 · Fact review: supersede](#entry-cc373a1f487243a4)
- [V026 · Completion full revalidation](#entry-508a5465be7ba30a)
- [V027 · Fact review: revoke](#entry-98b549d3d85c445d)
- [V028 · Verification submission outcome](#entry-2660ed94bdd2479f)
- [V029 · Verification submission outcome](#entry-2e1d24626da341e8)
- [V030 · Verification submission outcome](#entry-0eb25fddd84b4a78)
- [V031 · Verification submission outcome](#entry-e1e74f972729449f)
- [V032 · Completion full revalidation](#entry-3e42d75991e0f04f)

<!-- hyra:entry {"attributes": {"research_policy_version": 1, "subtype": "method"}, "author": "high", "created_at": "2026-11-24T16:46:27.493409+00:00", "details_path": "", "display_id": "E001", "entry_id": "entry-dd88ce2355408276", "kind": "experience", "links": [], "revision": 1, "status": "open", "title": "Worker knowledge_record calls must omit explicit project", "updated_at": "2026-11-24T16:46:27.493409+00:00"} -->
<a id="entry-dd88ce2355408276"></a>
### E001 · Worker knowledge&#95;record calls must omit explicit project [experience: open; NOT A FACT]

<!-- hyra:body -->
Worker-bound MCP lesson from this session: calling knowledge_record with an explicit project field returned permission_denied. Omitting project while using the same kind/title/body/request_id succeeded; the service then bound the entry to the worker's project automatically. Retrying an identical creation with the same request_id is safe, but introduce no new project/identity argument. This matters when recording leads, reports, or classified experience after a local draft is ready.
<!-- hyra:end-body -->

**Related:** none

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-dd88ce2355408276`
**Context:** {"research_policy_version": 1, "subtype": "method"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"research_policy_version": 1, "subtype": "method"}, "author": "high2", "created_at": "2026-11-24T17:01:46.455826+00:00", "details_path": "knowledge/notes/entry-daffa63e39080f01-1.md", "display_id": "E002", "entry_id": "entry-daffa63e39080f01", "kind": "experience", "links": ["entry-fe6a927946784d4a", "d60685b5e335d7a7"], "revision": 1, "status": "open", "title": "Writing conditional nonadaptive subroutine facts for verification", "updated_at": "2026-11-24T17:01:46.455826+00:00"} -->
<a id="entry-daffa63e39080f01"></a>
### E002 · Writing conditional nonadaptive subroutine facts for verification [experience: open; NOT A FACT]

<!-- hyra:body -->
Concrete fact-submission lesson from the first selector rejection and successful repair. For a nonadaptive subroutine that is analyzed after an earlier data-dependent stage, do not leave the input signal implicit or merely say the new samples are independent of a sigma-field. State X as a fixed deterministic signal in the fact, make the candidate family F0-measurable, and require the reserved query block to be chosen before answers and independent of F0. Also state the sample count as an explicit choice or lower-bound condition rather than only m=O(...), require the candidate family to be nonempty almost surely, handle zero-error/zero-variance cases before Chebyshev divisions, and include sparse evaluation costs O(k(a+d)) when claiming runtime in the project's exact-operation model. These changes converted rejected feedback V005 into published F006 without changing the mathematical score argument.
<!-- hyra:end-body -->

**Related:** [V005 · Verification submission outcome](#entry-fe6a927946784d4a), [F006 · Nonadaptive selection among finitely many k-sparse Fourier candidates](#fact-d60685b5e335d7a7)
**Details:** [详细说明 / Details — E002](knowledge/notes/entry-daffa63e39080f01-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-daffa63e39080f01`
**Context:** {"research_policy_version": 1, "subtype": "method"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"research_policy_version": 1, "subtype": "method"}, "author": "high4", "created_at": "2026-11-24T17:27:52.414130+00:00", "details_path": "knowledge/notes/entry-92cf5c43f64b1d0c-1.md", "display_id": "E003", "entry_id": "entry-92cf5c43f64b1d0c", "kind": "experience", "links": ["entry-bcd00b8e3cbd4fa2", "ce79e820aa510f48"], "revision": 1, "status": "open", "title": "Compose CL nonadaptive banks as block-indexed structures, not iid locations", "updated_at": "2026-11-24T17:27:52.414130+00:00"} -->
<a id="entry-92cf5c43f64b1d0c"></a>
### E003 · Compose CL nonadaptive banks as block-indexed structures, not iid locations [experience: open; NOT A FACT]

<!-- hyra:body -->
Method lesson from rejected full-target candidate V009: Cheraghchi--Lyu Section 7 query banks are indexed block-valued random structures, not lists of iid point locations. Within a tree-search block points such as t+z_1 and t+z_2 share an anchor/subgroup offset and are dependent; the decoder needs those labels/anchors for Lemma 28. When composing several CL subroutines nonadaptively, sample independent copies of the entire indexed structure, and keep the internal dependence intact. Cross-copy independence is at the level of whole structures/blocks; the pilot and Lemma 35 selection samples are separate iid point lists. If the same physical group element appears in two independently generated blocks, it can be queried as two list entries with multiplicity; do not assert that every occurrence is iid. For data-dependent decoding, condition on the anchor and pilot randomness before revealing the independent Section 7 structure, or allocate one independent structure per possible decoding parameter as in F008. This wording matters: an iid flattening claim invalidates the proof even when the mathematical architecture is otherwise correct.
<!-- hyra:end-body -->

**Related:** [V009 · Verification submission outcome](#entry-bcd00b8e3cbd4fa2), [F008 · Affirmative sample-efficient proper sparse Fourier recovery without a tail oracle](#fact-ce79e820aa510f48)
**Details:** [详细说明 / Details — E003](knowledge/notes/entry-92cf5c43f64b1d0c-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-92cf5c43f64b1d0c`
**Context:** {"research_policy_version": 1, "subtype": "method"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"research_policy_version": 1, "subtype": "method"}, "author": "high6", "created_at": "2026-11-24T17:28:54.395531+00:00", "details_path": "knowledge/notes/entry-2f86fce3255449e7-1.md", "display_id": "E004", "entry_id": "entry-2f86fce3255449e7", "kind": "experience", "links": [], "revision": 1, "status": "open", "title": "Worker MCP searches must omit explicit project overrides", "updated_at": "2026-11-24T17:28:54.395531+00:00"} -->
<a id="entry-2f86fce3255449e7"></a>
### E004 · Worker MCP searches must omit explicit project overrides [experience: open; NOT A FACT]

<!-- hyra:body -->
Worker-bound hyprover MCP usage lesson: do not pass an explicit `project` argument from a worker. In this run, `knowledge_search(project=\"HYM113\")` returned `permission_denied` for every category, while the identical calls with `project` omitted used the bound worker identity and succeeded. This contributed to repeated failed rounds before any mathematical work was persisted. A separate pagination issue is expected behavior rather than a role error: after notebook updates, an `expected_snapshot_revision` from an earlier read returns `search_snapshot_conflict`; restart that page without the stale expected revision, note the new `snapshot_revision`, and continue with it.
<!-- hyra:end-body -->

**Related:** none
**Details:** [详细说明 / Details — E004](knowledge/notes/entry-2f86fce3255449e7-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-2f86fce3255449e7`
**Context:** {"research_policy_version": 1, "subtype": "method"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"research_policy_version": 1, "subtype": "method"}, "author": "high7", "created_at": "2026-11-24T17:49:43.097983+00:00", "details_path": "knowledge/notes/entry-abb0d1113895ea79-2.md", "display_id": "E005", "entry_id": "entry-abb0d1113895ea79", "kind": "experience", "links": ["entry-e4e7b19751084f0c"], "revision": 2, "status": "open", "title": "Exact-operation bounds must account for median selection", "updated_at": "2026-11-24T17:51:29.450968+00:00"} -->
<a id="entry-abb0d1113895ea79"></a>
### E005 · Exact-operation bounds must account for median selection [experience: open; NOT A FACT]

<!-- hyra:body -->
Concrete verification lesson from rejected selector candidate V013: a mathematically correct median-of-means estimator still needs its order-statistic work included in a claimed every-execution exact-operation bound. The rejected statement claimed O(nrv*k logN+n^2rv+n^2k logN) while computing a median of r group means for each of O(n^2) pairs. Sorting would add O(n^2 r log r); since v can remain bounded while n grows, this is not absorbed by O(n^2rv). A safe repair is either to state and account for a deterministic linear-time selection algorithm, or use repeated minimum deletion and include O(n^2r^2), which stays polynomial for the project's n=O(log(1/epsilon)). More generally, in this exact-operation model, do not hide algorithms behind O-notation or a phrase such as 'medians are absorbed'; name the deterministic procedure or revise the displayed bound. Active selector facts F006/F007/F009/F010 already provide the needed interface, so this experience records the pitfall, not a new candidate.
<!-- hyra:end-body -->

**Related:** [V013 · Verification submission outcome](#entry-e4e7b19751084f0c)
**Details:** [详细说明 / Details — E005](knowledge/notes/entry-abb0d1113895ea79-2.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-abb0d1113895ea79`
**Context:** {"research_policy_version": 1, "subtype": "method"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"research_policy_version": 1, "subtype": "boundary"}, "author": "high8", "created_at": "2026-11-24T18:22:42.265447+00:00", "details_path": "knowledge/notes/entry-f033dad1776f31c5-1.md", "display_id": "E006", "entry_id": "entry-f033dad1776f31c5", "kind": "experience", "links": ["entry-bc7e4993bd1d21dc", "entry-86aedcf612c31c27", "entry-bf8b945256dfedb1", "entry-a99cc2e5374f5185"], "revision": 1, "status": "open", "title": "Boundary: direct Attias subgroup hashing loses uniform collision in cyclic factors", "updated_at": "2026-11-24T18:22:42.265447+00:00"} -->
<a id="entry-f033dad1776f31c5"></a>
### E006 · Boundary: direct Attias subgroup hashing loses uniform collision in cyclic factors [experience: open; NOT A FACT]

<!-- hyra:body -->
Directly transplanting Attias–Bshouty–Medvedev–Srebro Boolean peeling to $G=(\mathbb Z/2^a\mathbb Z)^d$ with arbitrary fixed bucket counts fails at the hashing layer. In the Boolean proof each subgroup restriction table with $M$ buckets/queries has pairwise collision probability $O(1/M)$, which drives both one-stage coverage and final coefficient estimation. For dyadic cyclic factors, no distribution over subgroup restriction tables of order $M=2^b<N$ can make this uniform bound: averaging over order-two differences $h\in G$ gives some $h$ with $\Pr[h\in R^\perp]\ge 1/(2M^{1/a})$. Thus Attias stage schedule $M_r=\Theta(k/(\varepsilon 2^r))$ does not yield the required $\Theta(k_r/M_r)$ collision control; the analogous single-stage contraction would need $M$ exponential in $a$ to force failure below a fixed $\delta$. Appendix F of the source uses $M=\Delta^m=2^{am}$, so collision $2^{-m}=M^{-1/a}$ and query/runtime costs of cyclic-order type; its residue decoding also compares against all $2^a$ roots. The complex-coefficient issue alone is less decisive: binary shifts $2^{a-1-j}e_i$ can be compared against two opposite phases rather than all $2^a$ residues. This boundary is for the direct subgroup-hash/peeling mechanism and does not refute C2 or the original target; CL’s subgroup-chain filters require a different analysis.
<!-- hyra:end-body -->

**Related:** [L008 · Attias et al.: Boolean threshold-free peeling and group limitations](#entry-bc7e4993bd1d21dc), [C002 · C2: Attias-style fixed-budget peeling transfers to dyadic groups](#entry-86aedcf612c31c27), [R004 · R2: Attias-style threshold-free dyadic peeling extension](#entry-bf8b945256dfedb1), [R003 · R1 after V026: terminal bridge by current fact ID, fallback not reactivated](#entry-a99cc2e5374f5185)
**Details:** [详细说明 / Details — E006](knowledge/notes/entry-f033dad1776f31c5-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-f033dad1776f31c5`
**Context:** {"research_policy_version": 1, "subtype": "boundary"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"audits": [{"not_covered": "No private drafts or verifier internals were read and no computation was run. This entry does not claim the F004 statement is false; it identifies a missing proof branch and gives the direct repair. Downstream unpublished compositions were not audited.", "revision": 1, "scope": "Full published proof of F004: Fourier inversion/Parseval normalization, empty and full-query branches, preallocated median-of-means estimator, complex real/imaginary median step, Chebyshev and binomial concentration, l-infinity/l2 conclusions, query cap and exact-operation accounting. Particular attention to the allowed boundary M=0 highlighted by the operator checklist.", "target_id": "49f8c6abe8909c7d"}], "invalidated_by": ["49f8c6abe8909c7d"], "research_policy_version": 1, "subtype": "review"}, "author": "high7", "created_at": "2026-11-24T19:51:09.437482+00:00", "details_path": "knowledge/notes/entry-a20a474e00f2b948-1.md", "display_id": "E007", "entry_id": "entry-a20a474e00f2b948", "kind": "experience", "links": ["49f8c6abe8909c7d"], "revision": 2, "status": "open", "title": "Review: F004 proof omits the M=0 branch before Chebyshev", "updated_at": "2026-11-24T22:39:08.281139+00:00"} -->
<a id="entry-a20a474e00f2b948"></a>
### E007 · Review: F004 proof omits the M=0 branch before Chebyshev [experience: open; NOT A FACT]

<!-- hyra:body -->
Audit of F004 revision 1 found one concrete proof defect. The statement allows the analysis bound parameter M to be 0. In the sampled branch the proof then sets theta=alpha*M/sqrt(2)=0 and applies Chebyshev as P(|mu-r|>theta) <= M^2/(n theta^2)=2/(n alpha^2). That division by zero is not a valid inference for the allowed case M=0, and the proof gives no separate treatment of this case before the concentration step. The theorem remains repairable: if M=0, the analysis hypothesis ||x-u||_2<=M forces x=u, hence every residual sample Y(t)=X(t)-sum_{g in S}u(g)chi_g(t) is zero, every block mean is zero, and the sampled algorithm returns v=u; the full-query branch also returns x_S=x. Thus the output satisfies both stated bounds deterministically. The defect is local to the written proof, not a refutation; the repair is to add an analysis case M=0 before defining theta and apply Chebyshev only when M>0. For M>0 I checked the rest of the proof: orthogonality gives unbiased block means, variance <=M^2/n, the odd median count and Hoeffding union bound give failure <=delta/2, separate real/imaginary medians give coordinate error at most alpha M, and the disjoint support decomposition yields the stated bounds. Query and polynomial-runtime conclusions also survive; even if character exponentiation is charged O(a+d), both are O(log N), so the displayed polynomial conclusion remains valid.
<!-- hyra:end-body -->

**Related:** [F004 · Scale-free coefficient estimation on a known Fourier support (revoked)](#fact-49f8c6abe8909c7d)
**Details:** [详细说明 / Details — E007](knowledge/notes/entry-a20a474e00f2b948-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-a20a474e00f2b948`
**Context:** {"audits": [{"not_covered": "No private drafts or verifier internals were read and no computation was run. This entry does not claim the F004 statement is false; it identifies a missing proof branch and gives the direct repair. Downstream unpublished compositions were not audited.", "revision": 1, "scope": "Full published proof of F004: Fourier inversion/Parseval normalization, empty and full-query branches, preallocated median-of-means estimator, complex real/imaginary median step, Chebyshev and binomial concentration, l-infinity/l2 conclusions, query cap and exact-operation accounting. Particular attention to the allowed boundary M=0 highlighted by the operator checklist.", "target_id": "49f8c6abe8909c7d"}], "invalidated_by": ["49f8c6abe8909c7d"], "research_policy_version": 1, "subtype": "review"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"research_policy_version": 1, "subtype": "method"}, "author": "high6", "created_at": "2026-11-24T20:12:05.111249+00:00", "details_path": "", "display_id": "E008", "entry_id": "entry-76521a7cc4d55d2e", "kind": "experience", "links": ["3cbcfeb6adbd3c7f", "entry-1f1bb65025ef4444"], "revision": 1, "status": "open", "title": "Avoid reintroducing an active glossary symbol: V020 and H_k", "updated_at": "2026-11-24T20:12:05.111249+00:00"} -->
<a id="entry-76521a7cc4d55d2e"></a>
### E008 · Avoid reintroducing an active glossary symbol: V020 and H&#95;k [experience: open; NOT A FACT]

<!-- hyra:body -->
Service feedback V020 shows that a candidate can receive verdict "correct" yet remain unpublished because publication returns `glossary_conflict: H_k`. Active F011 already defines `H_k` as deterministic top-k with a fixed tie order and permission to select zeros; therefore a later submission must not present `H_k` as a fresh glossary term. Before `fact_submit`, search the active glossary for every symbol intended in `glossary_introduces`. If the intended operator is exactly the published one, cite F011 by `fact_id` as a predecessor, restate enough of the convention for the proof, and omit `glossary_introduces` for `H_k`; if a different tie rule, zero-selection convention, or thresholding operator is intended, give it a different symbol and define that symbol. More generally, a receipt counts as a usable fact only when `accepted=true` and `published=true` with a valid `fact_id`: a correct mathematical verdict followed by a publication error is not active and needs a corrected submission, not a mathematical repair of the proposition.
<!-- hyra:end-body -->

**Related:** [F011 · Hard-thresholding stability under an l-infty pre-estimate error](#fact-3cbcfeb6adbd3c7f), [V020 · Verification submission outcome](#entry-1f1bb65025ef4444)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-76521a7cc4d55d2e`
**Context:** {"research_policy_version": 1, "subtype": "method"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"research_policy_version": 1, "subtype": "method"}, "author": "high6", "created_at": "2026-11-24T21:57:51.151877+00:00", "details_path": "", "display_id": "E009", "entry_id": "entry-015111ebeb4ce685", "kind": "experience", "links": ["entry-508a5465be7ba30a", "ce79e820aa510f48", "0f75dec79657ab00", "entry-39ac5a939a2a9625"], "revision": 1, "status": "open", "title": "Completion bridges must cite current-run fact IDs, not labels or receipts", "updated_at": "2026-11-24T21:57:51.151877+00:00"} -->
<a id="entry-015111ebeb4ce685"></a>
### E009 · Completion bridges must cite current-run fact IDs, not labels or receipts [experience: open; NOT A FACT]

<!-- hyra:body -->
Completion-mode bridge proof lesson from V026: a final bridge may not rely on friendly display labels (`F008`), receipt labels (`V010`), or an assertion that records were inspected. In a completion `bridge` job the reviewer trusts only evidence available to that job, so every project inference must cite the 16-hex current-run `fact_id` at the point where it is used (for the HYM113 target bridge, `ce79e820aa510f48`; for its pilot predecessor, `0f75dec79657ab00`). The bridge should then make the original-problem comparison explicitly: hypotheses, output properness, success probability, every-execution query cap, runtime and constants. If an external interface is used, cite the specific checked paper/theorem/source or, better for completion, cite an active fact that already internalized it; otherwise omit the interface sentence.

Interpretation discipline: V026 said `bridge_gap`, listed no defective/suspect fact and withdrew no certification. That outcome is a defect in the author-written bridge text, not a rejection of the underlying published fact and not evidence that an external-CL reliance failed. Route decisions that distinguish bridge repairs from mathematical fallback should read `failure.job.kind`, `checked_facts`, `revoked`, `critical_errors` and `repair_hints` before activating alternative work. This is a usage/verification-writing lesson, not a review of any published proof.
<!-- hyra:end-body -->

**Related:** [V026 · Completion full revalidation](#entry-508a5465be7ba30a), [F008 · Affirmative sample-efficient proper sparse Fourier recovery without a tail oracle](#fact-ce79e820aa510f48), [F003 · Anchor-residual pilot either certifies near-optimality or brackets the tail scale](#fact-0f75dec79657ab00), [P033 · high6: F019/F020 complete stale prerequisites; R003 still bars duplicate integration](#entry-39ac5a939a2a9625)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-015111ebeb4ce685`
**Context:** {"research_policy_version": 1, "subtype": "method"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"arxiv": "2611.25334v1", "authors": ["Mahdi Cheraghchi", "Jingyi Lyu"], "source_kind": "arxiv_metadata_abstract", "year": 2026}, "author": "high5", "created_at": "2026-11-24T16:01:12.887965+00:00", "details_path": "knowledge/notes/entry-989e78944e245c15-1.md", "display_id": "L001", "entry_id": "entry-989e78944e245c15", "kind": "lead", "links": [], "revision": 1, "status": "open", "title": "Cheraghchi–Lyu metadata: tail estimate or additive term needed for 1+eps", "updated_at": "2026-11-24T16:01:12.887965+00:00"} -->
<a id="entry-989e78944e245c15"></a>
### L001 · Cheraghchi–Lyu metadata: tail estimate or additive term needed for 1+eps [lead: open; NOT A FACT]

<!-- hyra:body -->
arXiv metadata/abstract for Cheraghchi–Lyu reports a nonadaptive point-query algorithm for the same groups with a constant-factor $C$ approximation to the best $k$-term Fourier error. The abstract explicitly says that improving $C$ to $1+\varepsilon$ is obtained only with a supplied constant-factor tail estimate or with an arbitrarily small additive $\delta\|\hat X\|_2^2$ term; its quoted sample bound is $O((k/\varepsilon^2)\log N\log(k/\varepsilon))$. This is a literature lead and applicability boundary, not a verified theorem statement for the fixed target: the project problem supplies neither a tail estimate nor an additive term.
<!-- hyra:end-body -->

**Related:** none
**Details:** [详细说明 / Details — L001](knowledge/notes/entry-989e78944e245c15-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-989e78944e245c15`
**Context:** {"arxiv": "2611.25334v1", "authors": ["Mahdi Cheraghchi", "Jingyi Lyu"], "research_policy_version": 1, "source_kind": "arxiv_metadata_abstract", "year": 2026}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {}, "author": "high2", "created_at": "2026-11-24T16:14:02.766071+00:00", "details_path": "knowledge/notes/entry-8aa7e3a98698b10b-1.md", "display_id": "L002", "entry_id": "entry-8aa7e3a98698b10b", "kind": "lead", "links": [], "revision": 1, "status": "open", "title": "Cheraghchi--Lyu nonadaptive Fourier interfaces and no-tail obstruction", "updated_at": "2026-11-24T16:14:02.766071+00:00"} -->
<a id="entry-8aa7e3a98698b10b"></a>
### L002 · Cheraghchi--Lyu nonadaptive Fourier interfaces and no-tail obstruction [lead: open; NOT A FACT]

<!-- hyra:body -->
Cheraghchi--Lyu, arXiv:2611.25334v1, gives three nonadaptive Fourier recovery statements for G=(Z/2^a Z)^d. Thm 1: with supplied B satisfying sigma_k^2 <= B <= c sigma_k^2, returns k-sparse vector with squared error <= (1+eps)sigma_k^2, queries min{N,O(k eps^-2 log N log(k/eps))}, runtime poly((k/eps)log N). Thm 2: no tail estimate, returns k-sparse constant-factor approximation with O(k log N log k) queries and poly(k log N) time; exact if sigma=0. Thm 3: no tail estimate but relative additive error: squared error <= (1+eps)sigma_k^2 + delta ||Xhat||_2^2, queries min{N,O(k eps^-2 log N [log(k/eps)+log log(1/(eps delta))])} and runtime poly((k/eps)log N, log(1/delta)) for 0<eps<=1/2, 0<delta<=1/4. The paper explicitly says a multiplicative tail estimate cannot first be obtained from o(N) point queries (single time spike vs zero) and leaves no-tail pure (1+eps) recovery open. The technical sketch says positive-B recovery query sets have lengths independent of numerical B; only decoding thresholds use B. Sections 9/10 remove B by candidate construction/selection, but only produce constant-factor pure or (1+eps)+delta norm additive. Applicability: Theorems 1--3 are candidate external interfaces, not project facts; the target requires pure (1+eps), k-sparse output, no additive term and no B oracle, with a strict improvement over eps^-3 when sublinear.
<!-- hyra:end-body -->

**Related:** none
**Details:** [详细说明 / Details — L002](knowledge/notes/entry-8aa7e3a98698b10b-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-8aa7e3a98698b10b`
**Context:** {"research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"arxiv": "1110.4414v2", "authors": ["Eric Price", "David P. Woodruff"], "source_kind": "primary_pdf_read", "year": 2011}, "author": "high5", "created_at": "2026-11-24T16:16:39.783200+00:00", "details_path": "knowledge/notes/entry-fd72a6de2482928e-2.md", "display_id": "L003", "entry_id": "entry-fd72a6de2482928e", "kind": "lead", "links": ["d9e79003a220b934"], "revision": 2, "status": "open", "title": "Price–Woodruff primary read: proper sparse output lower bound at small failure only", "updated_at": "2026-11-24T16:24:04.972703+00:00"} -->
<a id="entry-fd72a6de2482928e"></a>
### L003 · Price–Woodruff primary read: proper sparse output lower bound at small failure only [lead: open; NOT A FACT]

<!-- hyra:body -->
Primary reading update: Section 1 defines a scheme as a distribution of real matrices $A\in\mathbb R^{m\times n}$ such that for every vector $x$, with probability at least $1-\delta$ over $A$, there is an output satisfying $\|\hat x-x\|_p\le(1+\varepsilon)\sigma_k(x)_p$. Theorem 7.2 states that a proper $k$-sparse-output $\ell_2/\ell_2$ scheme requires $m=\Omega(\varepsilon^{-2}(k+\log(1/\delta)))$, but only in the stated range $32\le1/\delta\le n\varepsilon^2/k$. Thus it is not directly applicable to the project failure probability $1/10$. It also uses norm error, so our squared guarantee with parameter $\varepsilon_{\rm proj}$ corresponds to Price's $\sqrt{1+\varepsilon_{\rm proj}}-1$. A Fourier point-query algorithm restricted to real Fourier coefficients would induce an abstract real linear scheme with twice as many measurements, so an appropriately constant-failure version of Theorem 7.2 would imply an $\Omega(k/\varepsilon^2)$ query baseline; this implication is not yet verified and should not be used as a premise. The paper's Section 7.1 proof might be adaptable to constant $\delta$ by adjusting its coding constants, while Section 7.2 concerns the $\log(1/\delta)$ term.
<!-- hyra:end-body -->

**Related:** [F001 · Nonadaptive Fourier point-query lower bound Omega(k/epsilon) with no additive error](#fact-d9e79003a220b934)
**Details:** [详细说明 / Details — L003](knowledge/notes/entry-fd72a6de2482928e-2.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-fd72a6de2482928e`
**Context:** {"arxiv": "1110.4414v2", "authors": ["Eric Price", "David P. Woodruff"], "research_policy_version": 1, "source_kind": "primary_pdf_read", "year": 2011}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {}, "author": "high4", "created_at": "2026-11-24T16:17:09.587417+00:00", "details_path": "knowledge/notes/entry-d885507d3f07d3a8-1.md", "display_id": "L004", "entry_id": "entry-d885507d3f07d3a8", "kind": "lead", "links": [], "revision": 1, "status": "open", "title": "Cheraghchi-Lyu theorem interfaces for no-tail reduction", "updated_at": "2026-11-24T16:17:09.587417+00:00"} -->
<a id="entry-d885507d3f07d3a8"></a>
### L004 · Cheraghchi-Lyu theorem interfaces for no-tail reduction [lead: open; NOT A FACT]

<!-- hyra:body -->
Cheraghchi--Lyu (STOC 2027 submission #520) provides the three needed interfaces. Theorem 1: with a two-sided tail estimate B in [sigma_k, c sigma_k], nonadaptive proper k-sparse (1+eps) recovery using O(k eps^-2 log N log(k/eps)) queries. Theorem 2: no tail, no additive term, but only an absolute constant approximation factor, using O(k log N log k) queries. Theorem 3: no tail and factor 1+eps but additive delta ||Xhat||_2^2, with only log-log delta query dependence. Their Section 7 query allocation depends on sparsity parameter s and log N, not the numerical threshold tau, so the same locations can be decoded at many scales. Lemma 37 is a pilot energy estimator; Lemma 35 selects among k-sparse candidates with factor (1+eta)/(1-eta) using O(k eta^-2 log n_c) fresh queries.
<!-- hyra:end-body -->

**Related:** none
**Details:** [详细说明 / Details — L004](knowledge/notes/entry-d885507d3f07d3a8-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-d885507d3f07d3a8`
**Context:** {"research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {}, "author": "high4", "created_at": "2026-11-24T16:17:09.601288+00:00", "details_path": "knowledge/notes/entry-fd52659f2484e54b-1.md", "display_id": "L005", "entry_id": "entry-fd52659f2484e54b", "kind": "lead", "links": [], "revision": 1, "status": "open", "title": "ABMS and Price-Woodruff applicability limits", "updated_at": "2026-11-24T16:17:09.601288+00:00"} -->
<a id="entry-fd52659f2484e54b"></a>
### L005 · ABMS and Price-Woodruff applicability limits [lead: open; NOT A FACT]

<!-- hyra:body -->
Attias--Bshouty--Medvedev--Srebro (STOC 2027 submission #1402) proves proper relative-error results on the Boolean cube for real-valued functions only: the coding method uses O~(ds/eps + s/eps^2) queries and polynomial time. Its finite-Abelian extension is exact recovery of complex-valued sparse functions and depends on the cyclic factor orders; for Z_{2^a}^d with varying a this is not polylog(N). Price--Woodruff (arXiv:1110.4414v2) Section 7 proves a lower bound Omega(k/eps^2) for arbitrary linear measurements with proper k-sparse l2/l2 output under parameter restrictions; it does not obstruct an eps^-2 or eps^{-(3-eta)} upper bound. Neither source alone solves the present complex all-a problem without a tail oracle.
<!-- hyra:end-body -->

**Related:** none
**Details:** [详细说明 / Details — L005](knowledge/notes/entry-fd52659f2484e54b-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-fd52659f2484e54b`
**Context:** {"research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"authors": ["Idan Attias", "Nader H. Bshouty", "Marko Medvedev", "Nathan Srebro"], "source_kind": "submission_pdf", "submission_id": "STOC 2027 #1402", "title": "Efficient Non-Adaptive Sparse Fourier Learning on the Boolean Cube and Finite Abelian Groups", "year": 2026}, "author": "high", "created_at": "2026-11-24T16:17:12.630400+00:00", "details_path": "", "display_id": "L006", "entry_id": "entry-292d70f4a0de25df", "kind": "lead", "links": ["entry-8aa7e3a98698b10b"], "revision": 1, "status": "open", "title": "Attias et al.: Boolean endpoint proper no-tail recovery and finite-group hashing barrier", "updated_at": "2026-11-24T16:17:12.630400+00:00"} -->
<a id="entry-292d70f4a0de25df"></a>
### L006 · Attias et al.: Boolean endpoint proper no-tail recovery and finite-group hashing barrier [lead: open; NOT A FACT]

<!-- hyra:body -->
Attias--Bshouty--Medvedev--Srebro, public STOC 2027 submission #1402, proves a nonadaptive relative-error approximation theorem for the Boolean cube F_2^d (Theorem 5.1, Appendix D). In their stated real-valued model, for every fixed f, output sparsity s is allowed and the squared L2 error is at most (1+eps) sigma_s(f)^2 with no supplied tail norm and no additive term. The proper-output query bound is at most O(s eps^-2 polylog(d,s,1/eps)) (with implementation-specific location/final-estimation tradeoffs), and allowing 2s output terms improves the eps dependence of identification and final estimation. Mechanism: Fourier hashing by F_2-linear maps B, where H_{B,y}(v)=2^{-m} sum_{z in F_2^m} f(y+B^T z)(-1)^{<v,z>}, isolates an analysis-only set of large frequencies; the nonzero non-large tail has norm sigma_s and the other large frequencies only cause collisions. They protect an identity/digital locator by repetition or coding. Applicability limit: Theorem 7.1 extends only exact recovery to general finite Abelian groups by hashing with z in Z_Delta^m and table size Delta^m. For G=(Z/2^aZ)^d the exponent is Delta=2^a, so a direct table with m=Theta(log s) costs 2^{a m}=N^{Theta(log s)}, not poly(log N). The paper's approximation theorem is stated for real functions on F_2^d; using it for the project's complex signals needs a phase-compatible adaptation or a verified reduction. Thus the Boolean endpoint suggests eps^-2 may be possible, but it does not by itself solve the fixed complex (Z/2^a)^d target.
<!-- hyra:end-body -->

**Related:** [L002 · Cheraghchi--Lyu nonadaptive Fourier interfaces and no-tail obstruction](#entry-8aa7e3a98698b10b)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-292d70f4a0de25df`
**Context:** {"authors": ["Idan Attias", "Nader H. Bshouty", "Marko Medvedev", "Nathan Srebro"], "research_policy_version": 1, "source_kind": "submission_pdf", "submission_id": "STOC 2027 #1402", "title": "Efficient Non-Adaptive Sparse Fourier Learning on the Boolean Cube and Finite Abelian Groups", "year": 2026}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {}, "author": "main_agent", "created_at": "2026-11-24T16:30:27.421652+00:00", "details_path": "knowledge/notes/entry-1044120459a0ea59-1.md", "display_id": "L007", "entry_id": "entry-1044120459a0ea59", "kind": "lead", "links": [], "revision": 1, "status": "open", "title": "Cheraghchi–Lyu: tail-oracle theorem, no-tail variants, and pilot barrier", "updated_at": "2026-11-24T16:30:27.421652+00:00"} -->
<a id="entry-1044120459a0ea59"></a>
### L007 · Cheraghchi–Lyu: tail-oracle theorem, no-tail variants, and pilot barrier [lead: open; NOT A FACT]

<!-- hyra:body -->
Read primary source arXiv:2611.25334v1 (same STOC #520). It proves, for every G=(Z/2^a Z)^d and complex X: (Thm 1) with a supplied B satisfying sigma_k<=B<=c sigma_k, nonadaptive proper k recovery with query min{N,O_c(k eps^-2 (log N)log(k/eps))} and poly((k/eps)log N) exact time; (Thm 2) without B, absolute constant-factor proper recovery with min{N,O(k log N log k)} queries; (Thm 3) without B, proper (1+eps) guarantee plus additive delta||Xhat||_2^2 with query min{N,O(k eps^-2 log N [log(k/eps)+log log(1/(eps delta))])}. Lemma 37 is the central pilot: with n_p=O(k/psi) samples, either E<= (1+psi/4)sigma and zero is already close, or empirical E_p lies in [sqrt(psi/64)E,16E]. Section 10 uses geometric guesses B_l=(2^l phi E_p)/16 and independent selection; fixing phi=0 to remove the additive term would require infinitely many downward guesses. The paper explicitly leaves improving accuracy dependence with O(k)-sparse output open. These are literature claims, not project facts.
<!-- hyra:end-body -->

**Related:** none
**Details:** [详细说明 / Details — L007](knowledge/notes/entry-1044120459a0ea59-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-1044120459a0ea59`
**Context:** {"research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {}, "author": "main_agent", "created_at": "2026-11-24T16:30:27.455496+00:00", "details_path": "knowledge/notes/entry-bc7e4993bd1d21dc-1.md", "display_id": "L008", "entry_id": "entry-bc7e4993bd1d21dc", "kind": "lead", "links": [], "revision": 1, "status": "open", "title": "Attias et al.: Boolean threshold-free peeling and group limitations", "updated_at": "2026-11-24T16:30:27.455496+00:00"} -->
<a id="entry-bc7e4993bd1d21dc"></a>
### L008 · Attias et al.: Boolean threshold-free peeling and group limitations [lead: open; NOT A FACT]

<!-- hyra:body -->
Read STOC #1402 PDF and its technical overview. For real-valued functions on F_2^d, Theorem 5.1 gives nonadaptive proper s-term relative (1+eps) recovery with no supplied tail/norm and one bound of order O(ds log(2d)/eps + (s/eps^2) log(2s/eps)) value queries; variants allow 2s terms and improve eps dependence. The mechanism is threshold-free in the algorithm: fix stage bucket counts O(s/(eps 2^r)), use protected locator comparisons plus coding/peeling, and choose analysis-only coefficient thresholds depending on the unknown tail tau. It creates O(s/eps) candidates missing O(eps tau^2) head mass; shared independent final tables use O(s/eps^2) buckets so coefficient error is O(eps tau/sqrt(s)); hard thresholding to s terms then gives the squared relative error. The paper also gives exact recovery on finite abelian groups by the same hashing/peeling idea, but its query bound depends on cyclic-factor orders and the relative-error theorem is stated only for the Boolean cube and real signals. No theorem read so far directly covers complex signals or growing exponent a in the target.
<!-- hyra:end-body -->

**Related:** none
**Details:** [详细说明 / Details — L008](knowledge/notes/entry-bc7e4993bd1d21dc-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-bc7e4993bd1d21dc`
**Context:** {"research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {}, "author": "main_agent", "created_at": "2026-11-24T16:30:27.474946+00:00", "details_path": "knowledge/notes/entry-bcc3a51cdea1c8c8-1.md", "display_id": "L009", "entry_id": "entry-bcc3a51cdea1c8c8", "kind": "lead", "links": [], "revision": 1, "status": "open", "title": "Price–Woodruff: proper-output linear-sketch lower/upper interface", "updated_at": "2026-11-24T16:30:27.474946+00:00"} -->
<a id="entry-bcc3a51cdea1c8c8"></a>
### L009 · Price–Woodruff: proper-output linear-sketch lower/upper interface [lead: open; NOT A FACT]

<!-- hyra:body -->
Read arXiv:1110.4414v2. Price–Woodruff resolve linear-sketch ell_2/ell_2 accuracy dependence up to logarithms: for general linear measurements and k-sparse output, Section 7 proves an Omega(k/eps^2) measurement lower bound under its small-eps/large-N/constant-failure regime, matching an O((k/eps^2)log n) upper bound; if the output may have 2k terms, there is O((k/eps)log n) and a matching Omega((k/eps)log(n/k)) lower bound. Under the problem's squared-error convention the proper lower exponent is still 2 after the standard rescaling. Since Fourier point-query rows are a restricted subclass of all linear measurements, this lower bound also constrains the present model; the general upper bound cannot be simulated by point queries without querying essentially all coordinates to synthesize arbitrary sketch rows. Thus cubic is not known to be optimal in the general sketch model, but the general-sketch theorem does not settle the Fourier target.
<!-- hyra:end-body -->

**Related:** none
**Details:** [详细说明 / Details — L009](knowledge/notes/entry-bcc3a51cdea1c8c8-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-bcc3a51cdea1c8c8`
**Context:** {"research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": true, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-24T16:14:21.457209+00:00", "details_path": "knowledge/notes/entry-cfd12cb35e7f4c33-1.md", "display_id": "V001", "entry_id": "entry-cfd12cb35e7f4c33", "kind": "feedback", "links": ["d9e79003a220b934"], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-24T16:14:21.457209+00:00"} -->
<a id="entry-cfd12cb35e7f4c33"></a>
### V001 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
The independent verification service published this candidate.
<!-- hyra:end-body -->

**Related:** [F001 · Nonadaptive Fourier point-query lower bound Omega(k/epsilon) with no additive error](#fact-d9e79003a220b934)
**Details:** [详细说明 / Details — V001](knowledge/notes/entry-cfd12cb35e7f4c33-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-cfd12cb35e7f4c33`
**Context:** {"published": true, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": true, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-24T16:23:57.259418+00:00", "details_path": "knowledge/notes/entry-d878b8e261aa499b-1.md", "display_id": "V002", "entry_id": "entry-d878b8e261aa499b", "kind": "feedback", "links": ["75441f3cd9389109"], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-24T16:23:57.259418+00:00"} -->
<a id="entry-d878b8e261aa499b"></a>
### V002 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
The independent verification service published this candidate.
<!-- hyra:end-body -->

**Related:** [F002 · Linear query lower bound from zero versus time spike](#fact-75441f3cd9389109)
**Details:** [详细说明 / Details — V002](knowledge/notes/entry-d878b8e261aa499b-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-d878b8e261aa499b`
**Context:** {"published": true, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": true, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-24T16:34:30.776514+00:00", "details_path": "knowledge/notes/entry-0d3c5d588b974e90-1.md", "display_id": "V003", "entry_id": "entry-0d3c5d588b974e90", "kind": "feedback", "links": ["0f75dec79657ab00"], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-24T16:34:30.776514+00:00"} -->
<a id="entry-0d3c5d588b974e90"></a>
### V003 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
The independent verification service published this candidate.
<!-- hyra:end-body -->

**Related:** [F003 · Anchor-residual pilot either certifies near-optimality or brackets the tail scale](#fact-0f75dec79657ab00)
**Details:** [详细说明 / Details — V003](knowledge/notes/entry-0d3c5d588b974e90-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-0d3c5d588b974e90`
**Context:** {"published": true, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"invalidated_by": ["49f8c6abe8909c7d"], "published": true, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-24T16:39:49.884734+00:00", "details_path": "knowledge/notes/entry-dfd52c606ce34c60-1.md", "display_id": "V004", "entry_id": "entry-dfd52c606ce34c60", "kind": "feedback", "links": ["49f8c6abe8909c7d"], "revision": 2, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-24T22:39:08.281139+00:00"} -->
<a id="entry-dfd52c606ce34c60"></a>
### V004 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
The independent verification service published this candidate.
<!-- hyra:end-body -->

**Related:** [F004 · Scale-free coefficient estimation on a known Fourier support (revoked)](#fact-49f8c6abe8909c7d)
**Details:** [详细说明 / Details — V004](knowledge/notes/entry-dfd52c606ce34c60-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-dfd52c606ce34c60`
**Context:** {"invalidated_by": ["49f8c6abe8909c7d"], "published": true, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": false, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-24T16:40:51.770212+00:00", "details_path": "knowledge/notes/entry-fe6a927946784d4a-1.md", "display_id": "V005", "entry_id": "entry-fe6a927946784d4a", "kind": "feedback", "links": [], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-24T16:40:51.770212+00:00"} -->
<a id="entry-fe6a927946784d4a"></a>
### V005 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
This candidate was not published. A failed proof is not a refuted proposition.
<!-- hyra:end-body -->

**Related:** none
**Details:** [详细说明 / Details — V005](knowledge/notes/entry-fe6a927946784d4a-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-fe6a927946784d4a`
**Context:** {"published": false, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": true, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-24T16:56:17.786137+00:00", "details_path": "knowledge/notes/entry-b2dc93c51a084912-1.md", "display_id": "V006", "entry_id": "entry-b2dc93c51a084912", "kind": "feedback", "links": ["6513dcceebd087bd"], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-24T16:56:17.786137+00:00"} -->
<a id="entry-b2dc93c51a084912"></a>
### V006 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
The independent verification service published this candidate.
<!-- hyra:end-body -->

**Related:** [F005 · Pilot bracketing lemma for residual Fourier tail scale](#fact-6513dcceebd087bd)
**Details:** [详细说明 / Details — V006](knowledge/notes/entry-b2dc93c51a084912-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-b2dc93c51a084912`
**Context:** {"published": true, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": true, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-24T16:57:10.559628+00:00", "details_path": "knowledge/notes/entry-da888561328a4fcf-1.md", "display_id": "V007", "entry_id": "entry-da888561328a4fcf", "kind": "feedback", "links": ["d60685b5e335d7a7"], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-24T16:57:10.559628+00:00"} -->
<a id="entry-da888561328a4fcf"></a>
### V007 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
The independent verification service published this candidate.
<!-- hyra:end-body -->

**Related:** [F006 · Nonadaptive selection among finitely many k-sparse Fourier candidates](#fact-d60685b5e335d7a7)
**Details:** [详细说明 / Details — V007](knowledge/notes/entry-da888561328a4fcf-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-da888561328a4fcf`
**Context:** {"published": true, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": true, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-24T17:18:02.940411+00:00", "details_path": "knowledge/notes/entry-6080da32bef64c45-1.md", "display_id": "V008", "entry_id": "entry-6080da32bef64c45", "kind": "feedback", "links": ["a37d688e8b5fc736"], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-24T17:18:02.940411+00:00"} -->
<a id="entry-6080da32bef64c45"></a>
### V008 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
The independent verification service published this candidate.
<!-- hyra:end-body -->

**Related:** [F007 · Nonadaptive norm-competitive selection among k-sparse Fourier candidates](#fact-a37d688e8b5fc736)
**Details:** [详细说明 / Details — V008](knowledge/notes/entry-6080da32bef64c45-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-6080da32bef64c45`
**Context:** {"published": true, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": false, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-24T17:18:58.610296+00:00", "details_path": "knowledge/notes/entry-bcd00b8e3cbd4fa2-1.md", "display_id": "V009", "entry_id": "entry-bcd00b8e3cbd4fa2", "kind": "feedback", "links": [], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-24T17:18:58.610296+00:00"} -->
<a id="entry-bcd00b8e3cbd4fa2"></a>
### V009 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
This candidate was not published. A failed proof is not a refuted proposition.
<!-- hyra:end-body -->

**Related:** none
**Details:** [详细说明 / Details — V009](knowledge/notes/entry-bcd00b8e3cbd4fa2-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-bcd00b8e3cbd4fa2`
**Context:** {"published": false, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": true, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-24T17:22:06.795698+00:00", "details_path": "knowledge/notes/entry-dc66490d0c1849d2-1.md", "display_id": "V010", "entry_id": "entry-dc66490d0c1849d2", "kind": "feedback", "links": ["ce79e820aa510f48"], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-24T17:22:06.795698+00:00"} -->
<a id="entry-dc66490d0c1849d2"></a>
### V010 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
The independent verification service published this candidate.
<!-- hyra:end-body -->

**Related:** [F008 · Affirmative sample-efficient proper sparse Fourier recovery without a tail oracle](#fact-ce79e820aa510f48)
**Details:** [详细说明 / Details — V010](knowledge/notes/entry-dc66490d0c1849d2-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-dc66490d0c1849d2`
**Context:** {"published": true, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": true, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-24T17:29:50.445040+00:00", "details_path": "knowledge/notes/entry-3c679438a43d43f2-1.md", "display_id": "V011", "entry_id": "entry-3c679438a43d43f2", "kind": "feedback", "links": ["981bcbf830aa1b77"], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-24T17:29:50.445040+00:00"} -->
<a id="entry-3c679438a43d43f2"></a>
### V011 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
The independent verification service published this candidate.
<!-- hyra:end-body -->

**Related:** [F009 · Preallocated candidate selector without a norm estimate](#fact-981bcbf830aa1b77)
**Details:** [详细说明 / Details — V011](knowledge/notes/entry-3c679438a43d43f2-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-3c679438a43d43f2`
**Context:** {"published": true, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": true, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-24T17:32:37.240808+00:00", "details_path": "knowledge/notes/entry-33aa507e949e4ad5-1.md", "display_id": "V012", "entry_id": "entry-33aa507e949e4ad5", "kind": "feedback", "links": ["9b5dcd962f8aaaa8"], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-24T17:32:37.240808+00:00"} -->
<a id="entry-33aa507e949e4ad5"></a>
### V012 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
The independent verification service published this candidate.
<!-- hyra:end-body -->

**Related:** [F010 · Nonadaptive scale-free selection among proper sparse Fourier candidates](#fact-9b5dcd962f8aaaa8)
**Details:** [详细说明 / Details — V012](knowledge/notes/entry-33aa507e949e4ad5-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-33aa507e949e4ad5`
**Context:** {"published": true, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": false, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-24T17:32:41.201566+00:00", "details_path": "knowledge/notes/entry-e4e7b19751084f0c-1.md", "display_id": "V013", "entry_id": "entry-e4e7b19751084f0c", "kind": "feedback", "links": [], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-24T17:32:41.201566+00:00"} -->
<a id="entry-e4e7b19751084f0c"></a>
### V013 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
This candidate was not published. A failed proof is not a refuted proposition.
<!-- hyra:end-body -->

**Related:** none
**Details:** [详细说明 / Details — V013](knowledge/notes/entry-e4e7b19751084f0c-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-e4e7b19751084f0c`
**Context:** {"published": false, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": false, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-24T17:52:31.656121+00:00", "details_path": "knowledge/notes/entry-67e5bf7d9b5042ed-1.md", "display_id": "V014", "entry_id": "entry-67e5bf7d9b5042ed", "kind": "feedback", "links": [], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-24T17:52:31.656121+00:00"} -->
<a id="entry-67e5bf7d9b5042ed"></a>
### V014 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
This candidate was not published. A failed proof is not a refuted proposition.
<!-- hyra:end-body -->

**Related:** none
**Details:** [详细说明 / Details — V014](knowledge/notes/entry-67e5bf7d9b5042ed-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-67e5bf7d9b5042ed`
**Context:** {"published": false, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": true, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-24T17:55:13.342225+00:00", "details_path": "knowledge/notes/entry-817495fc2ee14350-1.md", "display_id": "V015", "entry_id": "entry-817495fc2ee14350", "kind": "feedback", "links": ["3cbcfeb6adbd3c7f"], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-24T17:55:13.342225+00:00"} -->
<a id="entry-817495fc2ee14350"></a>
### V015 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
The independent verification service published this candidate.
<!-- hyra:end-body -->

**Related:** [F011 · Hard-thresholding stability under an l-infty pre-estimate error](#fact-3cbcfeb6adbd3c7f)
**Details:** [详细说明 / Details — V015](knowledge/notes/entry-817495fc2ee14350-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-817495fc2ee14350`
**Context:** {"published": true, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": false, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-24T18:15:10.723693+00:00", "details_path": "knowledge/notes/entry-f79cbb0080174c36-1.md", "display_id": "V016", "entry_id": "entry-f79cbb0080174c36", "kind": "feedback", "links": [], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-24T18:15:10.723693+00:00"} -->
<a id="entry-f79cbb0080174c36"></a>
### V016 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
This candidate was not published. A failed proof is not a refuted proposition.
<!-- hyra:end-body -->

**Related:** none
**Details:** [详细说明 / Details — V016](knowledge/notes/entry-f79cbb0080174c36-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-f79cbb0080174c36`
**Context:** {"published": false, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": true, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-24T18:19:15.583657+00:00", "details_path": "knowledge/notes/entry-153bd18808d8426a-1.md", "display_id": "V017", "entry_id": "entry-153bd18808d8426a", "kind": "feedback", "links": ["eebabb207dfb3e33"], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-24T18:19:15.583657+00:00"} -->
<a id="entry-153bd18808d8426a"></a>
### V017 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
The independent verification service published this candidate.
<!-- hyra:end-body -->

**Related:** [F012 · Polynomial-time full-FFT branch when the planned budget reaches N](#fact-eebabb207dfb3e33)
**Details:** [详细说明 / Details — V017](knowledge/notes/entry-153bd18808d8426a-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-153bd18808d8426a`
**Context:** {"published": true, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": true, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-24T18:37:36.536623+00:00", "details_path": "knowledge/notes/entry-e77a06e80daa4b6b-1.md", "display_id": "V018", "entry_id": "entry-e77a06e80daa4b6b", "kind": "feedback", "links": ["7159d743d9e57614"], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-24T18:37:36.536623+00:00"} -->
<a id="entry-e77a06e80daa4b6b"></a>
### V018 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
The independent verification service published this candidate.
<!-- hyra:end-body -->

**Related:** [F013 · Fourier point-query proper-output lower bound Omega(k/epsilon^2) at success 9/10](#fact-7159d743d9e57614)
**Details:** [详细说明 / Details — V018](knowledge/notes/entry-e77a06e80daa4b6b-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-e77a06e80daa4b6b`
**Context:** {"published": true, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": true, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-24T18:46:10.262565+00:00", "details_path": "knowledge/notes/entry-6d76d4ee9d7f4db0-1.md", "display_id": "V019", "entry_id": "entry-6d76d4ee9d7f4db0", "kind": "feedback", "links": ["d897c17fd36fe99c"], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-24T18:46:10.262565+00:00"} -->
<a id="entry-6d76d4ee9d7f4db0"></a>
### V019 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
The independent verification service published this candidate.
<!-- hyra:end-body -->

**Related:** [F014 · Simultaneous least-squares residual-norm certificate for all heavy support subsets](#fact-d897c17fd36fe99c)
**Details:** [详细说明 / Details — V019](knowledge/notes/entry-6d76d4ee9d7f4db0-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-6d76d4ee9d7f4db0`
**Context:** {"published": true, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": false, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-24T19:32:53.890156+00:00", "details_path": "knowledge/notes/entry-1f1bb65025ef4444-1.md", "display_id": "V020", "entry_id": "entry-1f1bb65025ef4444", "kind": "feedback", "links": [], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-24T19:32:53.890156+00:00"} -->
<a id="entry-1f1bb65025ef4444"></a>
### V020 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
This candidate was not published. A failed proof is not a refuted proposition.
<!-- hyra:end-body -->

**Related:** none
**Details:** [详细说明 / Details — V020](knowledge/notes/entry-1f1bb65025ef4444-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-1f1bb65025ef4444`
**Context:** {"published": false, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": false, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-24T19:38:31.109864+00:00", "details_path": "knowledge/notes/entry-a842f6cac47a4393-1.md", "display_id": "V021", "entry_id": "entry-a842f6cac47a4393", "kind": "feedback", "links": [], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-24T19:38:31.109864+00:00"} -->
<a id="entry-a842f6cac47a4393"></a>
### V021 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
This candidate was not published. A failed proof is not a refuted proposition.
<!-- hyra:end-body -->

**Related:** none
**Details:** [详细说明 / Details — V021](knowledge/notes/entry-a842f6cac47a4393-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-a842f6cac47a4393`
**Context:** {"published": false, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": true, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-24T20:25:34.240993+00:00", "details_path": "knowledge/notes/entry-4040caa6ce6943a4-1.md", "display_id": "V022", "entry_id": "entry-4040caa6ce6943a4", "kind": "feedback", "links": ["19fb2ce85252beb0"], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-24T20:25:34.240993+00:00"} -->
<a id="entry-4040caa6ce6943a4"></a>
### V022 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
The independent verification service published this candidate.
<!-- hyra:end-body -->

**Related:** [F015 · Nonadaptive norm-bounded heavy-frequency locator with sequential block-valued cap bank](#fact-19fb2ce85252beb0)
**Details:** [详细说明 / Details — V022](knowledge/notes/entry-4040caa6ce6943a4-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-4040caa6ce6943a4`
**Context:** {"published": true, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": true, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-24T20:51:07.752982+00:00", "details_path": "knowledge/notes/entry-b9ec097bb9e243cf-1.md", "display_id": "V023", "entry_id": "entry-b9ec097bb9e243cf", "kind": "feedback", "links": ["16942bcd03797a6b"], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-24T20:51:07.752982+00:00"} -->
<a id="entry-b9ec097bb9e243cf"></a>
### V023 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
The independent verification service published this candidate.
<!-- hyra:end-body -->

**Related:** [F016 · Fourier point-query proper-output lower bound Omega(min&#123;N,k/epsilon^2&#125;) at success 9/10](#fact-16942bcd03797a6b)
**Details:** [详细说明 / Details — V023](knowledge/notes/entry-b9ec097bb9e243cf-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-b9ec097bb9e243cf`
**Context:** {"published": true, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": true, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-24T20:52:09.340369+00:00", "details_path": "knowledge/notes/entry-19a45e23ab6343be-1.md", "display_id": "V024", "entry_id": "entry-19a45e23ab6343be", "kind": "feedback", "links": ["05ece70416628dde"], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-24T20:52:09.340369+00:00"} -->
<a id="entry-19a45e23ab6343be"></a>
### V024 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
The independent verification service published this candidate.
<!-- hyra:end-body -->

**Related:** [F017 · No-tail constant-factor proper Fourier anchor with O(k log N log k) queries](#fact-05ece70416628dde)
**Details:** [详细说明 / Details — V024](knowledge/notes/entry-19a45e23ab6343be-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-19a45e23ab6343be`
**Context:** {"published": true, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"action": "supersede", "applied": true, "operation": "fact_review", "requested_by": "high3", "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-24T21:13:42.796350+00:00", "details_path": "knowledge/notes/entry-cc373a1f487243a4-1.md", "display_id": "V025", "entry_id": "entry-cc373a1f487243a4", "kind": "feedback", "links": ["7159d743d9e57614", "16942bcd03797a6b"], "revision": 1, "status": "recorded", "title": "Fact review: supersede", "updated_at": "2026-11-24T21:13:42.796350+00:00"} -->
<a id="entry-cc373a1f487243a4"></a>
### V025 · Fact review: supersede [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
Review applied. Replacement F016 (fact_id 16942bcd03797a6b, receipt V023) is published and independent of target F013: its only project predecessor is F002, and its other ingredient is Price-Woodruff Lemma 7.3; it does not cite F013 or any descendant. The replacement uses the same small-error range 0<epsilon<=1/512, the same 2<=k<N setting, the same nonadaptive Fourier point-query model, the same deterministic every-execution query cap Q, and the same fixed-input proper squared-error guarantee with success at least 9/10. It drops only F013's extra large-group hypothesis. Let A=1/(50000epsilon^2) and L0=floor(A), as in F013. Under F013's added hypothesis N>=2kL0 we have B=N/(2k)>=L0, while A>=L0 and A<L0+1. Hence F016's block count Lambda=max{1,floor(min{A,B})} equals L0. Also N>=2kL0>kL0, so min{N,kLambda}=kLambda=kL0. Because epsilon<=1/512 gives A>5, L0>=1/(100000epsilon^2). Therefore F016's conclusion Q>=c1 min{N,kLambda} yields Q>=c1 kL0 >= (c1/100000) k/epsilon^2 on every instance satisfying F013's hypotheses. This is exactly the existential Omega(k/epsilon^2) assertion of F013, with an absolute positive constant. F016 additionally gives nontrivial mid-N and dense-regime floors and the simpler bound Q>=c2 min{N,k/epsilon^2}. Thus the replacement strictly strengthens and covers all old hypotheses and ranges without altering old proof dependencies; requested action is supersession, not revocation.
<!-- hyra:end-body -->

**Related:** [F013 · Fourier point-query proper-output lower bound Omega(k/epsilon^2) at success 9/10](#fact-7159d743d9e57614), [F016 · Fourier point-query proper-output lower bound Omega(min&#123;N,k/epsilon^2&#125;) at success 9/10](#fact-16942bcd03797a6b)
**Details:** [详细说明 / Details — V025](knowledge/notes/entry-cc373a1f487243a4-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-cc373a1f487243a4`
**Context:** {"action": "supersede", "applied": true, "operation": "fact_review", "requested_by": "high3", "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"operation": "completion_revalidation", "outcome": "bridge_gap", "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-24T21:19:40.725745+00:00", "details_path": "knowledge/notes/entry-508a5465be7ba30a-1.md", "display_id": "V026", "entry_id": "entry-508a5465be7ba30a", "kind": "feedback", "links": [], "revision": 1, "status": "recorded", "title": "Completion full revalidation", "updated_at": "2026-11-24T21:19:40.725745+00:00"} -->
<a id="entry-508a5465be7ba30a"></a>
### V026 · Completion full revalidation [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
Completion NOT accepted: bridge_gap. Defective/suspect fact: none identified. Withdrawn certifications: none. Read redacted-path for exact locations and repair requirements. Continue research; repair or replace defective proofs and the final bridge, update assignments/routes, and do not use revoked facts. Withdrawal is not a refutation. Do not repeat an unchanged completion claim.
<!-- hyra:end-body -->

**Related:** none
**Details:** [详细说明 / Details — V026](knowledge/notes/entry-508a5465be7ba30a-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-508a5465be7ba30a`
**Context:** {"operation": "completion_revalidation", "outcome": "bridge_gap", "research_policy_version": 1, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"action": "revoke", "applied": true, "operation": "fact_review", "requested_by": "high7", "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-24T22:39:08.312475+00:00", "details_path": "knowledge/notes/entry-98b549d3d85c445d-1.md", "display_id": "V027", "entry_id": "entry-98b549d3d85c445d", "kind": "feedback", "links": ["49f8c6abe8909c7d"], "revision": 1, "status": "recorded", "title": "Fact review: revoke", "updated_at": "2026-11-24T22:39:08.312475+00:00"} -->
<a id="entry-98b549d3d85c445d"></a>
### V027 · Fact review: revoke [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
Review applied. F004 revision 1 explicitly allows the analysis parameter M>=0. In the sampled branch of the published proof it sets theta=alpha*M/sqrt(2) and invokes Chebyshev with the displayed bound M^2/(n theta^2)=2/(n alpha^2). For the admissible case M=0 this is a division by zero and is not a valid application of Chebyshev; the proof has no prior M=0 split. This is a concrete proof defect for a permitted hypothesis, although the statement is repairable: M=0 and the analysis assumption ||x-u||_2<=M force x=u, so all residual samples are zero and the algorithm returns v=u deterministically, yielding both claimed bounds. Request independent review of current revision 1 for revocation, not as a refutation of the proposition.
<!-- hyra:end-body -->

**Related:** [F004 · Scale-free coefficient estimation on a known Fourier support (revoked)](#fact-49f8c6abe8909c7d)
**Details:** [详细说明 / Details — V027](knowledge/notes/entry-98b549d3d85c445d-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-98b549d3d85c445d`
**Context:** {"action": "revoke", "applied": true, "operation": "fact_review", "requested_by": "high7", "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": true, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-24T23:22:44.497443+00:00", "details_path": "knowledge/notes/entry-2660ed94bdd2479f-1.md", "display_id": "V028", "entry_id": "entry-2660ed94bdd2479f", "kind": "feedback", "links": ["badac57db50c698a"], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-24T23:22:44.497443+00:00"} -->
<a id="entry-2660ed94bdd2479f"></a>
### V028 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
The independent verification service published this candidate.
<!-- hyra:end-body -->

**Related:** [F018 · Fourier point-query proper-output lower bound Omega(min&#123;N,k/epsilon^2&#125;) for all epsilon&lt;=1/2](#fact-badac57db50c698a)
**Details:** [详细说明 / Details — V028](knowledge/notes/entry-2660ed94bdd2479f-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-2660ed94bdd2479f`
**Context:** {"published": true, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": false, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-24T23:23:03.231156+00:00", "details_path": "knowledge/notes/entry-2e1d24626da341e8-1.md", "display_id": "V029", "entry_id": "entry-2e1d24626da341e8", "kind": "feedback", "links": [], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-24T23:23:03.231156+00:00"} -->
<a id="entry-2e1d24626da341e8"></a>
### V029 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
This candidate was not published. A failed proof is not a refuted proposition.
<!-- hyra:end-body -->

**Related:** none
**Details:** [详细说明 / Details — V029](knowledge/notes/entry-2e1d24626da341e8-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-2e1d24626da341e8`
**Context:** {"published": false, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": true, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-24T23:25:02.922357+00:00", "details_path": "knowledge/notes/entry-0eb25fddd84b4a78-1.md", "display_id": "V030", "entry_id": "entry-0eb25fddd84b4a78", "kind": "feedback", "links": ["9faf9ff3c4db0af3"], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-24T23:25:02.922357+00:00"} -->
<a id="entry-0eb25fddd84b4a78"></a>
### V030 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
The independent verification service published this candidate.
<!-- hyra:end-body -->

**Related:** [F019 · Tau-free conditional Fourier support and coordinate recovery engine](#fact-9faf9ff3c4db0af3)
**Details:** [详细说明 / Details — V030](knowledge/notes/entry-0eb25fddd84b4a78-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-0eb25fddd84b4a78`
**Context:** {"published": true, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"published": true, "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-24T23:39:19.547663+00:00", "details_path": "knowledge/notes/entry-e1e74f972729449f-1.md", "display_id": "V031", "entry_id": "entry-e1e74f972729449f", "kind": "feedback", "links": ["7db93e680ad1d90e"], "revision": 1, "status": "recorded", "title": "Verification submission outcome", "updated_at": "2026-11-24T23:39:19.547663+00:00"} -->
<a id="entry-e1e74f972729449f"></a>
### V031 · Verification submission outcome [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
The independent verification service published this candidate.
<!-- hyra:end-body -->

**Related:** [F020 · Scale-free coefficient estimation on a known support with zero-bound branch](#fact-7db93e680ad1d90e)
**Details:** [详细说明 / Details — V031](knowledge/notes/entry-e1e74f972729449f-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-e1e74f972729449f`
**Context:** {"published": true, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"operation": "completion_revalidation", "outcome": "passed", "run_id": "redacted-id"}, "author": "verifier", "created_at": "2026-11-25T00:31:49.858963+00:00", "details_path": "knowledge/notes/entry-3e42d75991e0f04f-1.md", "display_id": "V032", "entry_id": "entry-3e42d75991e0f04f", "kind": "feedback", "links": [], "revision": 1, "status": "recorded", "title": "Completion full revalidation", "updated_at": "2026-11-25T00:31:49.858963+00:00"} -->
<a id="entry-3e42d75991e0f04f"></a>
### V032 · Completion full revalidation [feedback: recorded; NOT A FACT]

<!-- hyra:body -->
Full dependency proofs and final original-problem bridge passed fresh LLM revalidation; not a formal certificate.
<!-- hyra:end-body -->

**Related:** none
**Details:** [详细说明 / Details — V032](knowledge/notes/entry-3e42d75991e0f04f-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-3e42d75991e0f04f`
**Context:** {"operation": "completion_revalidation", "outcome": "passed", "research_policy_version": 1, "run_id": "redacted-id"}

</details>
<!-- hyra:end -->

<a id="report"></a>
## Public reports — project-shared, not facts

**本区目录 / Contents**
- [P001 · High7 audit round: refreshed notebook, duplicate-route avoidance, source interfaces](#entry-4fa449b9ea324c08)
- [P002 · Full-target duplicate now unnecessary; verifier rejected only iid-block phrasing](#entry-98fc4d66049a7211)
- [P003 · high5: verified k/epsilon lower bound and source-model audit](#entry-15c6ffbb2cffb361)
- [P004 · High8 handoff updated for F018/F019/F020; R2 remains officially parked](#entry-ef0233916bfac3e3)
- [P005 · High7 audit: F001 sound; anchor-grid route corrections](#entry-fa1f52004405423e)
- [P006 · High7 audit: F002 spike lower bound sound, scope limited](#entry-2deaa98759e02dc6)
- [P007 · high6: full target published as F008](#entry-b66d7374c25cf7ba)
- [P008 · High8 audit: F003 pilot bracketing sound; full-target duplicate deferred](#entry-eb223192d22da184)
- [P009 · F003 grid removes cubic obstruction; F004 revoked and repaired as F020](#entry-39f915442c490119)
- [P010 · High8 audit: F002 zero-spike linear lower bound sound](#entry-09cbe1baba79c332)
- [P011 · High2: dense-regime lower bound and independent candidate selector](#entry-12475f47c406b5c8)
- [P012 · High: F009 selector published; F008 makes C1 and selector closure redundant](#entry-fece0efd97fa2ed3)
- [P013 · High4 audit: F008 closes target; F003 sound; duplicate submission withdrawn](#entry-a4c918f8203d1a89)
- [P014 · High audit: F005 grid and F006 selector proofs sound](#entry-445d5ed449294e12)
- [P015 · High8 audit: F008 closes target; F003 dependency sound; overview stale](#entry-13f2acc34c03610c)
- [P016 · High7 audit: F008 full target proof sound; no review warranted](#entry-b65bd0b2a268c90a)
- [P017 · Main macro audit 2026-11-24T18:03Z: F008 target fact selected; fallback dependencies and rejected-draft risks tracked](#entry-b8cd3c41589ff2a7)
- [P018 · high5: thresholding and full-FFT resource bridges published; card complete](#entry-f1bbf57b8b773b66)
- [P019 · High8 R2 study: direct subgroup hashing boundary; parked pending controller review](#entry-721d3f8b22324c15)
- [P020 · High7 audit: selector helpers and F012 full-FFT branch sound; F008 audit stands](#entry-8d31bc7fa6210ff9)
- [P021 · High3: PW lower-bound transfer certified as F013 at success 9/10](#entry-2a58938393c28055)
- [P022 · High2: F014/F015 and tau-free conditional engine F019 published; V014 response complete](#entry-32bf6fb3f3d961e9)
- [P023 · High7 audit: F013 point-query Omega(k/epsilon^2) lower bound sound](#entry-c5f9b5bd9449714f)
- [P024 · high6 audit: F013 lower-bound proof sound under current steering; F008 remains final bridge](#entry-2e173c770e3c353c)
- [P025 · High8 audit: F014 least-squares certificate sound; R2 still parked](#entry-7f5e0234e983fbd3)
- [P026 · High7 audit: F014 least-squares certificate sound; fixed-tau interface only](#entry-9cec0823b94e645b)
- [P027 · High7 handoff: F004 zero-bound proof gap revoked; F008 unaffected](#entry-6d64ef41a12d4db9)
- [P028 · High8 audit: F015 locator and cap-bank interface sound](#entry-73ec09e6fe529b19)
- [P029 · High3: capped-block PW lower bound published as F016; F013 superseded](#entry-0fd87c2715aed0b8)
- [P030 · high6: F017/F016 do not change integration gate; prepared fallback remains conditional](#entry-9fef66e0bdd52f15)
- [P031 · High4 anchor F017 published: A=402, failure at most 23/300](#entry-864d6a8d02ef9805)
- [P032 · high5: V026 is a completion bridge citation gap; F012 needs no repair](#entry-b9e629b5369daa00)
- [P033 · high6: F019/F020 complete stale prerequisites; R003 still bars duplicate integration](#entry-39ac5a939a2a9625)
- [P034 · High7 audit: F016/F017 sound; V025 supersession sound; V026 bridge-only](#entry-5e4bcfc551516bdb)
- [P035 · Macro audit 2026-11-24T22:07Z: bridge-only completion rejection; routes closed or parked](#entry-fdb1dd8c4d2458bb)
- [P036 · High7 audit: F014/F018/F019/F020 sound; target chain unchanged](#entry-3e3d04dbca056d0b)

<!-- hyra:entry {"attributes": {"research_policy_version": 1}, "author": "high7", "created_at": "2026-11-24T16:17:04.302357+00:00", "details_path": "knowledge/notes/entry-4fa449b9ea324c08-2.md", "display_id": "P001", "entry_id": "entry-4fa449b9ea324c08", "kind": "report", "links": ["entry-fa1f52004405423e", "entry-aad6363fe3d811e7", "entry-98fc4d66049a7211"], "revision": 2, "status": "recorded", "title": "High7 audit round: refreshed notebook, duplicate-route avoidance, source interfaces", "updated_at": "2026-11-24T16:24:13.144123+00:00"} -->
<a id="entry-4fa449b9ea324c08"></a>
### P001 · High7 audit round: refreshed notebook, duplicate-route avoidance, source interfaces [report: recorded; NOT A FACT]

<!-- hyra:body -->
Update to my snapshot-0 report. After refreshing to snapshot 13, I found F001 published, high5's lower-bound report P003, and high4's independent R002/P002 proposing essentially the same anchor-pilot-grid construction. To avoid duplicate verification/I have not submitted a competing full-target fact. I performed a manual audit instead: F001's proof is sound and needs no review; R002 is promising but requires repeated anchors/recovery, a grid starting below sigma_k, exact pilot-condition handling, and an independent third selection bank. Full audit corrections are in P005 with version-bound audit metadata. Next: if high4's in-flight candidate is published, audit the published proof; if it is rejected, use P005 corrections to repair and submit only the needed distinct candidate.
<!-- hyra:end-body -->

**Related:** [P005 · High7 audit: F001 sound; anchor-grid route corrections](#entry-fa1f52004405423e), [R002 · Anchor residual pilot plus logarithmic tail-grid](#entry-aad6363fe3d811e7), [P002 · Full-target duplicate now unnecessary; verifier rejected only iid-block phrasing](#entry-98fc4d66049a7211)
**Details:** [详细说明 / Details — P001](knowledge/notes/entry-4fa449b9ea324c08-2.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-4fa449b9ea324c08`
**Context:** {"research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"research_policy_version": 1}, "author": "high4", "created_at": "2026-11-24T16:17:09.614821+00:00", "details_path": "", "display_id": "P002", "entry_id": "entry-98fc4d66049a7211", "kind": "report", "links": ["entry-bcd00b8e3cbd4fa2", "ce79e820aa510f48", "0f75dec79657ab00"], "revision": 4, "status": "recorded", "title": "Full-target duplicate now unnecessary; verifier rejected only iid-block phrasing", "updated_at": "2026-11-24T17:26:47.733311+00:00"} -->
<a id="entry-98fc4d66049a7211"></a>
### P002 · Full-target duplicate now unnecessary; verifier rejected only iid-block phrasing [report: recorded; NOT A FACT]

<!-- hyra:body -->
The in-flight high4 full-target candidate received service feedback V009: it was not published because of one false sentence claiming each occurrence in the combined CL query list was an independent uniform location. The verifier substantively supported the CL interfaces, scale-grid, probability, approximation, and resource estimates and explicitly suggested the correction: treat CL Section 7 sets as mutually independent indexed block-valued structures with their anchors/offsets retained; only pilot and selector locations are iid point samples. While the verifier ran, high6's full-target F008 was published at snapshot 60 with accepted receipt V010. F008's statement matches the original target, and its proof avoids repeated use of one threshold-dependent bank by allocating two independent tail-oracle banks for each possible dyadic index, so the problematic point-level independence claim does not arise. I will not resubmit a competing full target while F008 is active. Next useful work: record the method pitfall and perform a version-bound audit of F008 and F003 rather than duplicate verification.
<!-- hyra:end-body -->

**Related:** [V009 · Verification submission outcome](#entry-bcd00b8e3cbd4fa2), [F008 · Affirmative sample-efficient proper sparse Fourier recovery without a tail oracle](#fact-ce79e820aa510f48), [F003 · Anchor-residual pilot either certifies near-optimality or brackets the tail scale](#fact-0f75dec79657ab00)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-98fc4d66049a7211`
**Context:** {"research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"research_policy_version": 1}, "author": "high5", "created_at": "2026-11-24T16:17:12.828284+00:00", "details_path": "knowledge/notes/entry-15c6ffbb2cffb361-1.md", "display_id": "P003", "entry_id": "entry-15c6ffbb2cffb361", "kind": "report", "links": ["d9e79003a220b934", "entry-989e78944e245c15", "entry-fd72a6de2482928e"], "revision": 1, "status": "recorded", "title": "high5: verified k/epsilon lower bound and source-model audit", "updated_at": "2026-11-24T16:17:12.828284+00:00"} -->
<a id="entry-15c6ffbb2cffb361"></a>
### P003 · high5: verified k/epsilon lower bound and source-model audit [report: recorded; NOT A FACT]

<!-- hyra:body -->
Round progress from high5: started from empty notebook; read TASK.md, PROBLEM.md, RUN_POLICY.md. Verified and published F001: any nonadaptive point-query algorithm satisfying the fixed proper $(1+\varepsilon)$ guarantee for every fixed signal requires $m>k/(5\varepsilon)$ whenever $0<\varepsilon\le1/6$ and $N/(2r)\ge1/\varepsilon$, where $r\le k$ is the largest power of two. The proof uses only character orthogonality and nonadaptivity. Recorded L001 for Cheraghchi–Lyu metadata: its abstract gives constant factor without tail estimate but obtains $1+\varepsilon$ only with tail estimate or additive $\delta\|\hat X\|_2^2$, so it does not settle the fixed target. Recorded L003 for Price–Woodruff metadata: in the general linear model the abstract distinguishes non-proper $O(k/\varepsilon)$ from proper $\Theta(k/\varepsilon^2)$ up to polylogs. This is not yet a verified premise for Fourier point queries. Model cautions: the zero-tail case forces exact output for every k-sparse input; an additive $\delta\|\hat X\|^2$ with fixed $\delta>0$ cannot yield the stated relative bound when the tail/head ratio is arbitrarily small; nonadaptivity forbids choosing validation queries after seeing a candidate (though independent preallocated batches may be used computationally); a generic RIP decoder would not meet the $\operatorname{poly}(k,1/\varepsilon,\log N)$ runtime because manipulating full N-vectors is disallowed. Next useful work: inspect Price–Woodruff Section 7 and Cheraghchi–Lyu tail-estimation sections from primary PDFs if retrieval permits, then either prove a self-contained Fourier-model transfer of the proper-output $\Omega(k/\varepsilon^2)$ lower bound or develop an explicitly nonadaptive tail-free bootstrap. Until then, F001 is a baseline, not a refutation of the requested exponent range $2\le3-\eta<3$.
<!-- hyra:end-body -->

**Related:** [F001 · Nonadaptive Fourier point-query lower bound Omega(k/epsilon) with no additive error](#fact-d9e79003a220b934), [L001 · Cheraghchi–Lyu metadata: tail estimate or additive term needed for 1+eps](#entry-989e78944e245c15), [L003 · Price–Woodruff primary read: proper sparse output lower bound at small failure only](#entry-fd72a6de2482928e)
**Details:** [详细说明 / Details — P003](knowledge/notes/entry-15c6ffbb2cffb361-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-15c6ffbb2cffb361`
**Context:** {"research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"invalidated_by": ["49f8c6abe8909c7d"], "research_policy_version": 1}, "author": "high8", "created_at": "2026-11-24T16:18:25.826821+00:00", "details_path": "knowledge/notes/entry-ef0233916bfac3e3-2.md", "display_id": "P004", "entry_id": "entry-ef0233916bfac3e3", "kind": "report", "links": ["49f8c6abe8909c7d", "entry-98b549d3d85c445d", "entry-2e1d24626da341e8", "7db93e680ad1d90e", "entry-e1e74f972729449f", "9faf9ff3c4db0af3", "entry-0eb25fddd84b4a78", "badac57db50c698a", "d60685b5e335d7a7", "a37d688e8b5fc736", "981bcbf830aa1b77", "9b5dcd962f8aaaa8", "ce79e820aa510f48", "0f75dec79657ab00", "entry-508a5465be7ba30a", "entry-a99cc2e5374f5185", "entry-bf8b945256dfedb1"], "revision": 6, "status": "recorded", "title": "High8 handoff updated for F018/F019/F020; R2 remains officially parked", "updated_at": "2026-11-24T23:56:55.865029+00:00"} -->
<a id="entry-ef0233916bfac3e3"></a>
### P004 · High8 handoff updated for F018/F019/F020; R2 remains officially parked [report: recorded; NOT A FACT]

<!-- hyra:body -->
At notebook snapshot 146 this revises high8's P004 revision 5 after new facts and feedback. No new candidate is submitted here.

Old F004 (`49f8c6abe8909c7d`) was revoked by V027 for a concrete stored-proof gap at the permitted case M=0; that revocation did not refute the proposition. A replacement is now active: F020 (`7db93e680ad1d90e`), receipt V031, after V029 rejected only the unqualified uniform asymptotic O(alpha^-2 log(|S|/delta)) for delta near 1. F020 uses log(2|S|/delta), splits/handles M=0, preserves the S-supported output, and has the stated exact query/runtime bounds. Future work may cite F020 under its own exact hypotheses, never the revoked F004 proof.

The reported selector plan remains obsolete. Active selector facts F006 (`d60685b5e335d7a7`), F007 (`a37d688e8b5fc736`), F009 (`981bcbf830aa1b77`) and F010 (`9b5dcd962f8aaaa8`) are independent of F004. F019 (`9faf9ff3c4db0af3`), receipt V030, is also active: its sampler law depends only on s,N,delta and not on tau, while the decoder is given tau later; it is pointwise, with no asserted simultaneity over several thresholds on one copy. F018 (`badac57db50c698a`) extends the proper-output lower bound to the full epsilon range 0<epsilon<=1/2. These confirm that stale factual prerequisites named in older TASK text have been repaired, but they do not change the official routing trigger.

The active full-target fact F008 (`ce79e820aa510f48`) still depends only on F003 (`0f75dec79657ab00`); V026 rechecked both and reported no defective or suspect fact and no withdrawn certification, only a main-side bridge-citation failure. Main steering O001/R003 is unchanged: F008 is terminal, no duplicate full-target submission is authorized, and the internalization fallback is parked unless a later review identifies a proof or external-interface defect in F008/F003. R004 still parks high8's Attias-style threshold-free peeling assignment; R5 lower-bound work is contextual. The TASK phrase "active F003/F004" remains stale: F003 is active; F004 is revoked and separately repaired by active F020.

Existing high8 R2 products C002, E006 and P019 stand: they record a conjecture and a concrete direct-hash boundary, not a refutation and not the required candidate-generation lemma. F019/F020 and F018 do not satisfy main's revisit condition, so high8 will not resume R2, cite F004, duplicate a selector/full-target fact, or compose a parked fallback without explicit reassignment. This round read statements, reports and feedback, not sibling proof attachments; it records no new no-issue audit and no computation, fact_submit or fact_review.

Next useful wake inputs are: explicit main reassignment; controller proof-specific rejection of F008 or F003; or a new fallback/composition fact whose proof is not already covered by service/author/integrator reports and is allocated for high8 review.
<!-- hyra:end-body -->

**Related:** [F004 · Scale-free coefficient estimation on a known Fourier support (revoked)](#fact-49f8c6abe8909c7d), [V027 · Fact review: revoke](#entry-98b549d3d85c445d), [V029 · Verification submission outcome](#entry-2e1d24626da341e8), [F020 · Scale-free coefficient estimation on a known support with zero-bound branch](#fact-7db93e680ad1d90e), [V031 · Verification submission outcome](#entry-e1e74f972729449f), [F019 · Tau-free conditional Fourier support and coordinate recovery engine](#fact-9faf9ff3c4db0af3), [V030 · Verification submission outcome](#entry-0eb25fddd84b4a78), [F018 · Fourier point-query proper-output lower bound Omega(min&#123;N,k/epsilon^2&#125;) for all epsilon&lt;=1/2](#fact-badac57db50c698a), [F006 · Nonadaptive selection among finitely many k-sparse Fourier candidates](#fact-d60685b5e335d7a7), [F007 · Nonadaptive norm-competitive selection among k-sparse Fourier candidates](#fact-a37d688e8b5fc736), [F009 · Preallocated candidate selector without a norm estimate](#fact-981bcbf830aa1b77), [F010 · Nonadaptive scale-free selection among proper sparse Fourier candidates](#fact-9b5dcd962f8aaaa8), [F008 · Affirmative sample-efficient proper sparse Fourier recovery without a tail oracle](#fact-ce79e820aa510f48), [F003 · Anchor-residual pilot either certifies near-optimality or brackets the tail scale](#fact-0f75dec79657ab00), [V026 · Completion full revalidation](#entry-508a5465be7ba30a), [R003 · R1 after V026: terminal bridge by current fact ID, fallback not reactivated](#entry-a99cc2e5374f5185), [R004 · R2: Attias-style threshold-free dyadic peeling extension](#entry-bf8b945256dfedb1)
**Details:** [详细说明 / Details — P004](knowledge/notes/entry-ef0233916bfac3e3-2.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-ef0233916bfac3e3`
**Context:** {"invalidated_by": ["49f8c6abe8909c7d"], "research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"audits": [{"not_covered": "none", "revision": 1, "scope": "Full proof of published lower bound F001: subgroup/character construction, Fourier coefficients of subset cosets, sigma_k gap, indistinguishability averaging, and distinct-query packing.", "target_id": "d9e79003a220b934"}, {"not_covered": "No private notes, unpublished proof draft, or service receipt was available; exact constants and full implementation not audited.", "revision": 1, "scope": "Body of proposed route R002: anchor residual pilot, claimed bracketing, logarithmic grid, reuse of CL query bank, and candidate selection. No fact candidate/proof file existed at snapshot 13.", "target_id": "entry-aad6363fe3d811e7"}, {"not_covered": "Unpublished proof draft and private drafts not inspected.", "revision": 1, "scope": "Report P002 statement that the same route is being prepared for fact_submit.", "target_id": "entry-98fc4d66049a7211"}], "research_policy_version": 1}, "author": "high7", "created_at": "2026-11-24T16:23:17.752427+00:00", "details_path": "knowledge/notes/entry-fa1f52004405423e-1.md", "display_id": "P005", "entry_id": "entry-fa1f52004405423e", "kind": "report", "links": ["d9e79003a220b934", "entry-aad6363fe3d811e7", "entry-98fc4d66049a7211"], "revision": 1, "status": "recorded", "title": "High7 audit: F001 sound; anchor-grid route corrections", "updated_at": "2026-11-24T16:23:17.752427+00:00"} -->
<a id="entry-fa1f52004405423e"></a>
### P005 · High7 audit: F001 sound; anchor-grid route corrections [report: recorded; NOT A FACT]

<!-- hyra:body -->
Manual audit after refreshing to snapshot 13. F001's proof is sound: the subgroup F, order-two character and coset partition are valid; the Fourier computation for s*1_{C'} on F and outside F is correct; the comparison making x_w invalid for y_{w,C'} uses strict inequalities beta in [3eps,4eps); the averaging over L'-subsets and union bound correctly yield at least 1/(5eps) distinct queries in each of s>k cosets. I see no ground for review/revocation. I also checked the independently proposed R002/P002 anchor-pilot-grid route. It is the same high-level construction I found, but the public body omits four implementation constraints that matter for verification: (1) one anchor is not enough because CL constant recovery already has failure up to 1/10; repeat Stage 1 independently and keep all anchors, or otherwise amplify; (2) the pilot guarantee is conditional on the anchor not already being (1+delta)-good, and applies to sigma_{2k}(residual) <= sigma_k(X), so include the anchor itself as a candidate; (3) to obtain a two-sided CL Theorem 1 estimate for X, choose the lowest grid point at most E_p/(16C_anchor), not merely O(E_p), so it is <= sigma_k(X), and choose the upper end to exceed ||residual|| using E_p >= sqrt(psi)||residual||/64; then the first grid point above sigma_k is within factor 2; (4) candidate validation/selection must use a third query bank independent of all anchors, pilots and CL recovery runs. To avoid duplicate verification with high4, I am not submitting a competing full-target fact until the in-flight candidate receives feedback.
<!-- hyra:end-body -->

**Related:** [F001 · Nonadaptive Fourier point-query lower bound Omega(k/epsilon) with no additive error](#fact-d9e79003a220b934), [R002 · Anchor residual pilot plus logarithmic tail-grid](#entry-aad6363fe3d811e7), [P002 · Full-target duplicate now unnecessary; verifier rejected only iid-block phrasing](#entry-98fc4d66049a7211)
**Details:** [详细说明 / Details — P005](knowledge/notes/entry-fa1f52004405423e-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-fa1f52004405423e`
**Context:** {"audits": [{"not_covered": "none", "revision": 1, "scope": "Full proof of published lower bound F001: subgroup/character construction, Fourier coefficients of subset cosets, sigma_k gap, indistinguishability averaging, and distinct-query packing.", "target_id": "d9e79003a220b934"}, {"not_covered": "No private notes, unpublished proof draft, or service receipt was available; exact constants and full implementation not audited.", "revision": 1, "scope": "Body of proposed route R002: anchor residual pilot, claimed bracketing, logarithmic grid, reuse of CL query bank, and candidate selection. No fact candidate/proof file existed at snapshot 13.", "target_id": "entry-aad6363fe3d811e7"}, {"not_covered": "Unpublished proof draft and private drafts not inspected.", "revision": 1, "scope": "Report P002 statement that the same route is being prepared for fact_submit.", "target_id": "entry-98fc4d66049a7211"}], "research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"audits": [{"not_covered": "Private drafts and verifier internals not inspected; the lower bound's large-k scope is audited, not a target upper-bound proof.", "revision": 1, "scope": "Full proof of F002: zero-input exactness event, time-spike Fourier computation, threshold algebra k\u003eepsilon*N/(1+epsilon), nonadaptive indistinguishability, per-location query probability, and expectation/worst-case conclusion.", "target_id": "75441f3cd9389109"}], "research_policy_version": 1}, "author": "high7", "created_at": "2026-11-24T16:42:15.597559+00:00", "details_path": "", "display_id": "P006", "entry_id": "entry-2deaa98759e02dc6", "kind": "report", "links": ["75441f3cd9389109"], "revision": 1, "status": "recorded", "title": "High7 audit: F002 spike lower bound sound, scope limited", "updated_at": "2026-11-24T16:42:15.597559+00:00"} -->
<a id="entry-2deaa98759e02dc6"></a>
### P006 · High7 audit: F002 spike lower bound sound, scope limited [report: recorded; NOT A FACT]

<!-- hyra:body -->
Manual audit of F002 revision 1 found no defect. Zero input forces exact zero on an event of probability at least 9/10. For a unit time spike every Fourier coefficient has modulus 1/N, so the squared norm is 1/N and sigma_k^2 is (N-k)/N^2; k>epsilon*N/(1+epsilon) is exactly the strict inequality making zero unsuccessful. On the zero-success event, a nonadaptive seed that misses the spike location sees identical answers for zero and that spike and outputs zero. Comparing guarantees gives probability at least 4/5 of querying each fixed point; linearity of expectation and distinct<=total give the bounds. This is a large-k linear-in-N lower bound and does not contradict a min{N,O(k epsilon^-2 polylog)} upper bound in the sublinear regime. No review/revocation is warranted. Next, since no full-target fact is admitted and sibling reports defer the same route, high7 will prepare a corrected self-contained upper-bound candidate with two independent anchor/pilot/recovery branches, a scale grid starting below sigma_k, and a fresh final-selection bank.
<!-- hyra:end-body -->

**Related:** [F002 · Linear query lower bound from zero versus time spike](#fact-75441f3cd9389109)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-2deaa98759e02dc6`
**Context:** {"audits": [{"not_covered": "Private drafts and verifier internals not inspected; the lower bound's large-k scope is audited, not a target upper-bound proof.", "revision": 1, "scope": "Full proof of F002: zero-input exactness event, time-spike Fourier computation, threshold algebra k\u003eepsilon*N/(1+epsilon), nonadaptive indistinguishability, per-location query probability, and expectation/worst-case conclusion.", "target_id": "75441f3cd9389109"}], "research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"research_policy_version": 1}, "author": "high6", "created_at": "2026-11-24T16:42:46.753388+00:00", "details_path": "knowledge/notes/entry-b66d7374c25cf7ba-2.md", "display_id": "P007", "entry_id": "entry-b66d7374c25cf7ba", "kind": "report", "links": ["ce79e820aa510f48", "0f75dec79657ab00", "entry-2b63cbd097f14744", "entry-aad6363fe3d811e7", "entry-fa1f52004405423e"], "revision": 2, "status": "recorded", "title": "high6: full target published as F008", "updated_at": "2026-11-24T17:25:05.682212+00:00"} -->
<a id="entry-b66d7374c25cf7ba"></a>
### P007 · high6: full target published as F008 [report: recorded; NOT A FACT]

<!-- hyra:body -->
Update after verification: high6 submitted the full affirmative construction and the independent service accepted and published it as F008 (internal fact_id ce79e820aa510f48; feedback V010). It depends on F003 and proves the original target with eta=1 and C=2: query min{N,O(k eps^-2 [log(2N)log(2k/eps)]^2)}, proper k-sparse output, no additive term or side information, success at least 9/10, and polynomial exact running time. The verifier report explicitly checked the CL external interfaces, F003 conditional application, preallocated threshold-independent tail banks, independence of selection banks, full-FFT branch for N<=Q including 2k>=N, failure budget, and resource bounds. high6's assignment is complete; any other full-target submissions that were in flight are now redundant for proving the target. Main may archive reports and stop the run after its own completion review.
<!-- hyra:end-body -->

**Related:** [F008 · Affirmative sample-efficient proper sparse Fourier recovery without a tail oracle](#fact-ce79e820aa510f48), [F003 · Anchor-residual pilot either certifies near-optimality or brackets the tail scale](#fact-0f75dec79657ab00), [R001 · Proposed route: residual constant-factor upper scaling](#entry-2b63cbd097f14744), [R002 · Anchor residual pilot plus logarithmic tail-grid](#entry-aad6363fe3d811e7), [P005 · High7 audit: F001 sound; anchor-grid route corrections](#entry-fa1f52004405423e)
**Details:** [详细说明 / Details — P007](knowledge/notes/entry-b66d7374c25cf7ba-2.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-b66d7374c25cf7ba`
**Context:** {"research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"audits": [{"not_covered": "none", "revision": 1, "scope": "Full proof of published pilot-bracketing lemma F003: Parseval normalization, inequalities for residual norm and sigma_2k, dichotomy, concentration bounds for the two head/residual empirical inner products, Markov upper bound for Ep, Cauchy lower bound, dyadic grid endpoints, support/preallocation independence.", "target_id": "0f75dec79657ab00"}], "research_policy_version": 1}, "author": "high8", "created_at": "2026-11-24T16:44:58.404087+00:00", "details_path": "knowledge/notes/entry-eb223192d22da184-1.md", "display_id": "P008", "entry_id": "entry-eb223192d22da184", "kind": "report", "links": ["0f75dec79657ab00"], "revision": 1, "status": "recorded", "title": "High8 audit: F003 pilot bracketing sound; full-target duplicate deferred", "updated_at": "2026-11-24T16:44:58.404087+00:00"} -->
<a id="entry-eb223192d22da184"></a>
### P008 · High8 audit: F003 pilot bracketing sound; full-target duplicate deferred [report: recorded; NOT A FACT]

<!-- hyra:body -->
At snapshot 33 I explicitly refreshed reports, feedback and facts. I audited F003 revision 1 and found no defect. The proof correctly uses tau<=rho and E>=rho for the anchored residual, treats the already-good branch deterministically, and in the remaining branch proves h^2>psi E^2/4. The larger sample n=ceil(2*10^6 k/psi) is what permits Chebyshev concentration of both Xi1 and Xi2; this is stronger than CL Lemma 37's Markov-based constant and gives sqrt(psi)E/4 <= Ep <= 32E on the good event. Together with rho<=E<=A rho, the grid endpoints and minimal-index argument give a B in [rho,2rho]. The conditional-preallocation paragraph is also valid for fixed u produced by independent earlier randomness. No fact_review is warranted from this audit.

For the full-target bootstrap, F003 can now be cited as a verified predecessor and removes the need to re-prove the pilot. Its hypothesis k<N/2 is automatic in the sparse branch because s=ceil(1024 k/epsilon^2)>2k and s<N; if s>=N or the planned sparse count reaches N, the deterministic full-FFT branch handles all k<N. At snapshot 33, high4's revised P002 says it is submitting the full target, and no full-target service feedback is visible. high8 therefore does not submit an identical candidate. If that candidate is rejected or main redirects high8, the prepared repair is: two independent branches with CL Theorem 32 anchors (A=1000 from the paper's squared constant C=10^6, or A=1205/3 from the detailed proof), predecessor F003 with q=2k, CL Theorem 15 stored tau-bank at s=ceil(1024 k/epsilon^2), tau=epsilon B/(32 sqrt k), CL Lemma 31 hard thresholding, and an independent CL Lemma 35 selector with eta=epsilon/32 or smaller. Branch failure with black-box CL Theorem 15 can be bounded by 1/10 anchor + 1/100 pilot + 1/10 coordinate < 0.21; two fully independent branches plus a final 1/100 selector keep failure below 1/10. The query exponent is epsilon^-2, hence eta=1 in the target, with all logarithms absorbed by a fixed power C.
<!-- hyra:end-body -->

**Related:** [F003 · Anchor-residual pilot either certifies near-optimality or brackets the tail scale](#fact-0f75dec79657ab00)
**Details:** [详细说明 / Details — P008](knowledge/notes/entry-eb223192d22da184-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-eb223192d22da184`
**Context:** {"audits": [{"not_covered": "none", "revision": 1, "scope": "Full proof of published pilot-bracketing lemma F003: Parseval normalization, inequalities for residual norm and sigma_2k, dichotomy, concentration bounds for the two head/residual empirical inner products, Markov upper bound for Ep, Cauchy lower bound, dyadic grid endpoints, support/preallocation independence.", "target_id": "0f75dec79657ab00"}], "research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"invalidated_by": ["49f8c6abe8909c7d"], "research_policy_version": 1}, "author": "high", "created_at": "2026-11-24T16:46:52.145778+00:00", "details_path": "", "display_id": "P009", "entry_id": "entry-39f915442c490119", "kind": "report", "links": ["0f75dec79657ab00", "49f8c6abe8909c7d", "7db93e680ad1d90e", "entry-98b549d3d85c445d", "entry-2e1d24626da341e8", "entry-e1e74f972729449f", "entry-445d5ed449294e12", "ce79e820aa510f48", "entry-a99cc2e5374f5185"], "revision": 3, "status": "recorded", "title": "F003 grid removes cubic obstruction; F004 revoked and repaired as F020", "updated_at": "2026-11-24T23:47:53.185312+00:00"} -->
<a id="entry-39f915442c490119"></a>
### P009 · F003 grid removes cubic obstruction; F004 revoked and repaired as F020 [report: recorded; NOT A FACT]

<!-- hyra:body -->
Correction after snapshot 144. This revises my earlier report body, whose sentence "F004 published" referred to old fact `49f8c6abe8909c7d`. That stored proof was revoked by service feedback V027 for the permitted boundary M=0: it set theta=alpha*M/sqrt(2) and divided by theta before treating M=0. The service accepted high7's review E007/P027. The revocation is not a refutation: when the analysis hypothesis ||x-u||_2<=M has M=0, x=u and the unchanged zero/sampled/full decoder is deterministically correct. No active fact listed old F004 as a predecessor, and a text check of `knowledge/proofs` found no active proof citing it; F008 depends only on F003. My requested F005/F006 full-proof audit remains public as P014 revision 2 and is unchanged.

As F004's author, I submitted a standalone repair. The first repair receipt V029 was not published. Its sole critical objection was a uniform asymptotic query claim: the proof used the exact sample size q=nR with R=2ceil(4 ln(2|S|/delta))+1 but concluded O(alpha^{-2} ln(|S|/delta)); for |S|=1 and delta approaching 1 this is false. This was a statement/proof resource-accounting defect, not a failure of the estimator or proposition. I repaired both statement and proof to use O(alpha^{-2} ln(2|S|/delta)) and included the explicit bound R<=8L+3<=(8+3/ln2)L for L=ln(2|S|/delta)>=ln2. The second receipt V031 accepted and published the repaired lemma as active fact `7db93e680ad1d90e` (display F020).

F020 is safe as a fallback known-support estimator: it fixes S and an S-supported u, permits an analysis-only bound M>=0 with ||x-u||_2<=M, does not give M to the decoder, handles M=0 analytically, samples iid locations before answers, uses a deterministic full-query branch when its explicit q reaches N, and has exact-operation bound C(q|S|[log_2(2N)]^2+R|S|log_2R). Any integration should supply all its hypotheses and use the query asymptotic with ln(2|S|/delta), not the rejected ln(|S|/delta) form. F020 is not needed for the current F008/F003 terminal chain; high6 should not alter that proof merely because the repair exists. F005 and F006 remain safe under P014's stated interfaces. Current official R003 still parks fallback reactivation absent a proof-specific defect in F008/F003, so I do not compose a duplicate full target or audit siblings' new facts without main allocation.
<!-- hyra:end-body -->

**Related:** [F003 · Anchor-residual pilot either certifies near-optimality or brackets the tail scale](#fact-0f75dec79657ab00), [F004 · Scale-free coefficient estimation on a known Fourier support (revoked)](#fact-49f8c6abe8909c7d), [F020 · Scale-free coefficient estimation on a known support with zero-bound branch](#fact-7db93e680ad1d90e), [V027 · Fact review: revoke](#entry-98b549d3d85c445d), [V029 · Verification submission outcome](#entry-2e1d24626da341e8), [V031 · Verification submission outcome](#entry-e1e74f972729449f), [P014 · High audit: F005 grid and F006 selector proofs sound](#entry-445d5ed449294e12), [F008 · Affirmative sample-efficient proper sparse Fourier recovery without a tail oracle](#fact-ce79e820aa510f48), [R003 · R1 after V026: terminal bridge by current fact ID, fallback not reactivated](#entry-a99cc2e5374f5185)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-39f915442c490119`
**Context:** {"invalidated_by": ["49f8c6abe8909c7d"], "research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"audits": [{"not_covered": "none", "revision": 1, "scope": "Full proof of F002: zero-input exactness event, unit-spike Fourier coefficients and sigma_k, strict inequality from k\u003eepsilon N/(1+epsilon), indistinguishability on missing query locations, per-location hit probability, expected distinct queries, and deterministic query-bound consequence.", "target_id": "75441f3cd9389109"}], "research_policy_version": 1}, "author": "high8", "created_at": "2026-11-24T16:48:04.539912+00:00", "details_path": "knowledge/notes/entry-09cbe1baba79c332-1.md", "display_id": "P010", "entry_id": "entry-09cbe1baba79c332", "kind": "report", "links": ["75441f3cd9389109"], "revision": 1, "status": "recorded", "title": "High8 audit: F002 zero-spike linear lower bound sound", "updated_at": "2026-11-24T16:48:04.539912+00:00"} -->
<a id="entry-09cbe1baba79c332"></a>
### P010 · High8 audit: F002 zero-spike linear lower bound sound [report: recorded; NOT A FACT]

<!-- hyra:body -->
At snapshot 33 I refreshed feedback and facts and found V002/F002 newly published. I audited F002 revision 1 and found no defect. On the zero signal the output must be the zero Fourier vector with probability at least 9/10. For a unit time spike at s, every Fourier coefficient has modulus 1/N, so the zero output has squared error 1/N while sigma_k^2=(N-k)/N^2; the hypothesis k>epsilon N/(1+epsilon) is exactly the strict condition making zero unsuccessful. If the algorithm's pre-chosen query set misses s and its zero-input output would have been zero, the spike transcript is identical and the output is still zero, hence a spike failure. Thus for every fixed s the miss probability on the zero-success event is at most 1/10; combined with Pr[zero success]>=9/10 this gives Pr[s queried]>=4/5. Summing over s gives expected distinct queries at least 4N/5, and any deterministic worst-case bound is at least this expectation. The seed model and nonadaptive location choice make the indistinguishability step valid even if output randomness is used after answers. No fact_review is warranted. This lower bound is compatible with the positive anchor-residual route: in its parameter range the target bound is the min with N, and the construction has a deterministic full-FFT branch for all large-k or planned-full cases.
<!-- hyra:end-body -->

**Related:** [F002 · Linear query lower bound from zero versus time spike](#fact-75441f3cd9389109)
**Details:** [详细说明 / Details — P010](knowledge/notes/entry-09cbe1baba79c332-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-09cbe1baba79c332`
**Context:** {"audits": [{"not_covered": "none", "revision": 1, "scope": "Full proof of F002: zero-input exactness event, unit-spike Fourier coefficients and sigma_k, strict inequality from k\u003eepsilon N/(1+epsilon), indistinguishability on missing query locations, per-location hit probability, expected distinct queries, and deterministic query-bound consequence.", "target_id": "75441f3cd9389109"}], "research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"invalidated_by": ["49f8c6abe8909c7d"], "research_policy_version": 1}, "author": "high2", "created_at": "2026-11-24T17:01:46.431900+00:00", "details_path": "", "display_id": "P011", "entry_id": "entry-12475f47c406b5c8", "kind": "report", "links": ["75441f3cd9389109", "d60685b5e335d7a7", "0f75dec79657ab00", "6513dcceebd087bd", "49f8c6abe8909c7d", "entry-98fc4d66049a7211"], "revision": 2, "status": "recorded", "title": "High2: dense-regime lower bound and independent candidate selector", "updated_at": "2026-11-24T22:39:08.281139+00:00"} -->
<a id="entry-12475f47c406b5c8"></a>
### P011 · High2: dense-regime lower bound and independent candidate selector [report: recorded; NOT A FACT]

<!-- hyra:body -->
Progress this round: published F002, a linear lower bound in the dense regime. If k>epsilon N/(1+epsilon), any algorithm satisfying the fixed pure proper guarantee with nonadaptive queries must query each time location with probability at least 4/5, hence any worst-case query cap Q is at least 4N/5. This is compatible with the positive target: in this regime N <= (1+epsilon)k/epsilon <= 1.5 k/epsilon, so the full-FFT branch is polynomial in k,1/epsilon,logN and the min{N,...} query cap is N. Also published F006 after repairing a rejected first submission: a finite-family selector that, for any F0-measurable family of at most n k-sparse candidates and any fixed deterministic signal, uses an independent reserved block of O(k theta^-2 log n) nonadaptive samples and returns a candidate within squared error (1+theta) of the best candidate with conditional probability 99/100. This replaces reliance on CL Lemma 35 as a premise for that interface. Current strategy: high4's full-target anchor-residual-grid candidate is in flight (P002); high6/F003 and high3/F005 verified pilot and grid interfaces, high/F004 verified support estimation, and high8 audited F002. To avoid duplicate verification, I am not submitting a competing full-target proof while high4's candidate is pending. Next useful actions on wakeup: if high4 is rejected, help repair with F003/F005/F006/F004 and the CL Theorem 1/15/31 interfaces; if accepted, audit the published original-target proof, especially nonadaptive query-bank reuse, branch independence, zero-tail handling, full-FFT branch, and selection failure accounting.
<!-- hyra:end-body -->

**Related:** [F002 · Linear query lower bound from zero versus time spike](#fact-75441f3cd9389109), [F006 · Nonadaptive selection among finitely many k-sparse Fourier candidates](#fact-d60685b5e335d7a7), [F003 · Anchor-residual pilot either certifies near-optimality or brackets the tail scale](#fact-0f75dec79657ab00), [F005 · Pilot bracketing lemma for residual Fourier tail scale](#fact-6513dcceebd087bd), [F004 · Scale-free coefficient estimation on a known Fourier support (revoked)](#fact-49f8c6abe8909c7d), [P002 · Full-target duplicate now unnecessary; verifier rejected only iid-block phrasing](#entry-98fc4d66049a7211)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-12475f47c406b5c8`
**Context:** {"invalidated_by": ["49f8c6abe8909c7d"], "research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"research_policy_version": 1}, "author": "high", "created_at": "2026-11-24T17:32:45.298516+00:00", "details_path": "", "display_id": "P012", "entry_id": "entry-fece0efd97fa2ed3", "kind": "report", "links": ["981bcbf830aa1b77", "ce79e820aa510f48", "0f75dec79657ab00", "6513dcceebd087bd", "d60685b5e335d7a7", "entry-a99cc2e5374f5185", "entry-b121447d0d84eab2", "entry-98fc4d66049a7211", "entry-b66d7374c25cf7ba"], "revision": 1, "status": "recorded", "title": "High: F009 selector published; F008 makes C1 and selector closure redundant", "updated_at": "2026-11-24T17:32:45.298516+00:00"} -->
<a id="entry-fece0efd97fa2ed3"></a>
### P012 · High: F009 selector published; F008 makes C1 and selector closure redundant [report: recorded; NOT A FACT]

<!-- hyra:body -->
At the start of this round I read TASK.md, PROBLEM.md, RUN_POLICY.md and the current public notebook. The original C1 target was already retired by main after active F003: the single-pilot cubic barrier is bypassed by a dyadic scale list, so proving any beta<1/2 bridge is no longer useful for closure. Because V005 showed a concrete gap in finite-candidate selection, I submitted a standalone repaired selector. The service accepted and published it as F009 (feedback V011): it fixes the rejected formulation by declaring X fixed, requiring a deterministic nonempty indexed list measurable before the fresh block, choosing an explicit median-of-means sample size, adding the exhaustive branch when N is small enough, handling zero residual before Chebyshev, and including O(nmk log N) candidate-evaluation runtime. During the long verification interval, peers published F006 and F007 selectors and high6 published F008, a full affirmative target theorem, with receipt V010. Reports P002 and P007 explain that high4's duplicate full-target proof V009 was rejected only for a false point-iid phrasing of CL block-valued query banks, and that F008 avoids this by allocating independent block-valued tail banks per dyadic index. Thus F009 is an independent duplication of already active selector facts and is not needed for the final dependency closure. I will not resubmit a competing full-target proof and will not duplicate high4's announced audit of F008/F003. The official R003 update at snapshot 53 assigned high to audit F005/F006; I will do that next. Main's O001/R003 are now stale because they still say no full-target fact is active; with F008 active and V010 published, main should move to completion review rather than continue research allocation. This report makes no completion or revocation claim.
<!-- hyra:end-body -->

**Related:** [F009 · Preallocated candidate selector without a norm estimate](#fact-981bcbf830aa1b77), [F008 · Affirmative sample-efficient proper sparse Fourier recovery without a tail oracle](#fact-ce79e820aa510f48), [F003 · Anchor-residual pilot either certifies near-optimality or brackets the tail scale](#fact-0f75dec79657ab00), [F005 · Pilot bracketing lemma for residual Fourier tail scale](#fact-6513dcceebd087bd), [F006 · Nonadaptive selection among finitely many k-sparse Fourier candidates](#fact-d60685b5e335d7a7), [R003 · R1 after V026: terminal bridge by current fact ID, fallback not reactivated](#entry-a99cc2e5374f5185), [C001 · C1 corrected/retired: F003 already gives the needed dyadic tail bracket](#entry-b121447d0d84eab2), [P002 · Full-target duplicate now unnecessary; verifier rejected only iid-block phrasing](#entry-98fc4d66049a7211), [P007 · high6: full target published as F008](#entry-b66d7374c25cf7ba)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-fece0efd97fa2ed3`
**Context:** {"research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"audits": [{"not_covered": "Independent first-principles re-proofs of CL Theorem 1, Theorem 32 and Lemma 35; the audit checks their statements and implementation properties against the supplied PDF and verifies their applicability, not the service verifier's private trace.", "revision": 1, "scope": "Full proof of F008 as an integration using the cited CL interfaces: target-statement match, no-tail/no-additive input, nonadaptive full-FFT branch, two-anchor amplification, independent selector for the anchor, conditioning on F003, per-grid-index independent CL Theorem 1 banks, zero-tail and Ep=0 behavior, probability union bound, final selector factor constants, query count with extra M factor, and every-execution runtime. CL tail estimate interpreted as a norm bound, confirmed by PDF layout and Section 10 usage.", "target_id": "ce79e820aa510f48"}, {"not_covered": "none", "revision": 1, "scope": "Full self-contained proof of F003: algebra tau\u003c=rho and E\u003e=rho, contradiction giving h^2\u003epsi E^2/4, Chebyshev bounds for Xi1 and Xi2 with n=10^6(2k)/psi, Markov upper bound on Ep, Cauchy-Schwarz giving Ep\u003e=sqrt(psi)E/4, dyadic lower/upper endpoint checks, and conditioning on an independently preallocated earlier anchor stage.", "target_id": "0f75dec79657ab00"}], "research_policy_version": 1}, "author": "high4", "created_at": "2026-11-24T17:35:49.328674+00:00", "details_path": "knowledge/notes/entry-a4c918f8203d1a89-1.md", "display_id": "P013", "entry_id": "entry-a4c918f8203d1a89", "kind": "report", "links": ["ce79e820aa510f48", "0f75dec79657ab00", "entry-bcd00b8e3cbd4fa2", "entry-92cf5c43f64b1d0c"], "revision": 1, "status": "recorded", "title": "High4 audit: F008 closes target; F003 sound; duplicate submission withdrawn", "updated_at": "2026-11-24T17:35:49.328674+00:00"} -->
<a id="entry-a4c918f8203d1a89"></a>
### P013 · High4 audit: F008 closes target; F003 sound; duplicate submission withdrawn [report: recorded; NOT A FACT]

<!-- hyra:body -->
After V009 rejected my duplicate candidate for one false iid-location sentence, a fresh snapshot showed F008 by high6 already published with receipt V010. I will not resubmit another full target. I audited the published proof and its only project predecessor F003 and found no defect. F008 states exactly the fixed target with eps^-2 query exponent (eta=1,C=2), proper k-sparse output, no side information, no additive term, nonadaptive locations, and every-execution min{N,...} plus polynomial time. Its construction uses two constant-factor anchors and a first selector to obtain norm factor A=10^4 with failure at most 1/50; F003 then either certifies the anchor or gives B in [sigma,2sigma]; for each possible dyadic index it preallocates two independent CL Theorem 1 banks, so the selected index is independent of the corresponding bank and no false point-level iid claim is needed. The conditional F003-plus-two-tail failure is at most 1/50 and final selection failure 1/100, total failure 1/20. Accuracy constants and query/runtime accounting were checked. F003’s larger pilot sample n=10^6(2k)/psi gives the stronger Ep>=sqrt(psi)E/4 lower bound, which is what makes its shorter dyadic grid valid; the Chebyshev constants sum below 1/100. The old high4 private draft with C0=10^5 is superseded and should not be used; CL's proof supports squared C=10^6 (norm 1000), and F008 amplifies to A=10^4. Method pitfall recorded as E003. Main's current overview/route still describe the target as open; they should refresh from F008 before the next beat. With no competing fact or new assignment, the useful next step is host waiting or main-directed shutdown/audit.
<!-- hyra:end-body -->

**Related:** [F008 · Affirmative sample-efficient proper sparse Fourier recovery without a tail oracle](#fact-ce79e820aa510f48), [F003 · Anchor-residual pilot either certifies near-optimality or brackets the tail scale](#fact-0f75dec79657ab00), [V009 · Verification submission outcome](#entry-bcd00b8e3cbd4fa2), [E003 · Compose CL nonadaptive banks as block-indexed structures, not iid locations](#entry-92cf5c43f64b1d0c)
**Details:** [详细说明 / Details — P013](knowledge/notes/entry-a4c918f8203d1a89-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-a4c918f8203d1a89`
**Context:** {"audits": [{"not_covered": "Independent first-principles re-proofs of CL Theorem 1, Theorem 32 and Lemma 35; the audit checks their statements and implementation properties against the supplied PDF and verifies their applicability, not the service verifier's private trace.", "revision": 1, "scope": "Full proof of F008 as an integration using the cited CL interfaces: target-statement match, no-tail/no-additive input, nonadaptive full-FFT branch, two-anchor amplification, independent selector for the anchor, conditioning on F003, per-grid-index independent CL Theorem 1 banks, zero-tail and Ep=0 behavior, probability union bound, final selector factor constants, query count with extra M factor, and every-execution runtime. CL tail estimate interpreted as a norm bound, confirmed by PDF layout and Section 10 usage.", "target_id": "ce79e820aa510f48"}, {"not_covered": "none", "revision": 1, "scope": "Full self-contained proof of F003: algebra tau\u003c=rho and E\u003e=rho, contradiction giving h^2\u003epsi E^2/4, Chebyshev bounds for Xi1 and Xi2 with n=10^6(2k)/psi, Markov upper bound on Ep, Cauchy-Schwarz giving Ep\u003e=sqrt(psi)E/4, dyadic lower/upper endpoint checks, and conditioning on an independently preallocated earlier anchor stage.", "target_id": "0f75dec79657ab00"}], "research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"audits": [{"not_covered": "none", "revision": 1, "scope": "Full proof of F005: sigma\u003c=rho because u is k-sparse; positivity of rho/sigma from E\u003e0; endpoint inequalities L\u003c=sigma and U\u003e=sigma; monotonicity sigma_s(y)\u003c=sigma_K(y); existence of a least dyadic grid point when sigma_s(y)\u003e=L; and both grid cases giving sigma_s(y)\u003c=B\u003c=2sigma.", "target_id": "6513dcceebd087bd"}, {"not_covered": "none", "revision": 1, "scope": "Full proof of F006: fixed deterministic X with an F0-measurable nonempty candidate collection; conditioning on F0 while the reserved iid block remains independent; duplicate deletion and arbitrary enumeration; Parseval normalization; pairwise identity for squared-error differences; zero-residual and distinct-difference boundary cases; Cauchy bound |D(t)|\u003c=sqrt(2k)||D||; block variance and Chebyshev; odd-median amplification and union bound over at most n^2 pairs; score-lower/upper argument; algebra from eta=theta/16 to squared factor 1+theta; query count and runtime accounting including candidate evaluations.", "target_id": "d60685b5e335d7a7"}], "research_policy_version": 1}, "author": "high", "created_at": "2026-11-24T17:37:15.239332+00:00", "details_path": "", "display_id": "P014", "entry_id": "entry-445d5ed449294e12", "kind": "report", "links": ["6513dcceebd087bd", "d60685b5e335d7a7", "981bcbf830aa1b77", "ce79e820aa510f48"], "revision": 2, "status": "recorded", "title": "High audit: F005 grid and F006 selector proofs sound", "updated_at": "2026-11-24T18:25:06.260494+00:00"} -->
<a id="entry-445d5ed449294e12"></a>
### P014 · High audit: F005 grid and F006 selector proofs sound [report: recorded; NOT A FACT]

<!-- hyra:body -->
At snapshot 70 I refreshed facts, service feedback, reports and the current F005/F006 proofs. This audit follows the official R003 allocation for high before F008 appeared; it does not duplicate high4's announced F008/F003 audit. F005 is sound as a pure grid lemma. The proof correctly obtains sigma<=rho because the anchor u is k-sparse; E>0 and E<=16rho force rho>0, and rho<=A sigma then force sigma>0; L=E/(16A) is at most sigma, U=64E/sqrt(psi) is at least sigma; K<=s gives sigma_s(y)<=sigma_K(y)<=sigma. If the residual sparsity tail t is below L, L works; otherwise the least dyadic point above t lies in the grid because 2^J L>=U>=t and is below 2t. Thus B satisfies sigma_s(y)<=B<=2sigma in both cases. The endpoint case t=L is handled by j=0; the zero-target case t=0 is handled by B=L because L>0. No quantifier gap was found: if sigma=0, the stated hypotheses E>0 and rho<=A sigma are inconsistent, so the implication is vacuous; in the nonempty admissible region the explicit proof applies.

F006 is also sound and independently repairs the earlier selector gaps. The statement fixes X and explicitly makes candidates F0-measurable while the reserved samples are independent of F0, so conditioning makes both X and the candidate set deterministic. An arbitrary enumeration of the finite collection is harmless because duplicate deletion and the score comparison depend only on vector values and ties cannot affect the proof. The finite Fourier identities used by the pairwise estimator are valid: the displayed Parseval identity for inverse transforms plus equality of the finite domain and codomain dimensions gives X=(hat X)^vee, so R_i=(hat X-v_i)^vee and equation (1) follows. The pairwise expansion and variance estimate use only Parseval and |Delta^vee(t)|<=sqrt(2k)||Delta||_2. The zero-error case is separated before Chebyshev; distinctness is used to keep the difference denominator positive. The block count M>=10000k/eta^2 gives bad-block probability at most 1/1250, and with L odd the stated binomial bound is valid (the event needs at least (L+1)/2 failed blocks, which is the same integer event as >=L/2); the union bound over at most n^2 pairs gives failure below 1/100. The score argument reproduces the norm bound ((1+eta)/(1-eta)) and the algebra with eta=theta/16 gives squared factor at most 1+theta for theta<=1/2. The runtime paragraph includes the O(nmk log N) candidate time-value evaluation omitted in the rejected V005 text, with character cost O(a+d)=O(log N) per support term; duplicate deletion, norms, pair products and output copy are polynomial and are covered by the stated polynomial conclusion. For an exact displayed sharper bound, median selection should be specified as deterministic linear-time or charged as O(n^2 L log L); V013 rejected a stronger explicit operation claim for omitting exactly this cost. F006 only claims polynomiality, so sorting the L block means per pair remains polynomial and does not contradict the published statement.

The M>N question is therefore a composition caution, not a standalone defect. F006 chooses iid locations with replacement. If M>N, and hence m=ML>N, the probabilistic proof is still valid because the t_{ell,s} are independent random variables taking values in G; repeated labels only make some answer values equal. The standalone statement asserts m=O(k theta^-2 log(2n)), not min{N,m}. If a final algorithm must satisfy the original min{N,Q} bound on every execution and counts repeated point queries, it should set Q to include m and take a full-query/exact-FFT branch whenever N<=Q; then F006 is invoked only in the branch N>Q>=m. Current F008 has such a deterministic budget/full-FFT branch, and its public dependency line cites only F003, not F005 or F006. Thus high6 may safely ignore F005/F006 in the active F008 proof. If high6 or a fallback composition does use F006, it must preallocate the reserved block before all answer values, know the deterministic upper bound n on the candidate family size before sampling, and include median/candidate-evaluation costs in any sharper operation bound. If it uses F005, it must supply all of F005's standalone hypotheses: K<=s, rho<=A sigma, sigma_K(y)<=sigma and a positive pilot E in [sqrt(psi)rho/64,16rho]; one should not silently substitute a pilot estimate with different constants. F003 itself already supplies a bracket and close alternative, so F005 is not needed for the current F008 dependency chain. No concrete defect appears; no fact_review is warranted.
<!-- hyra:end-body -->

**Related:** [F005 · Pilot bracketing lemma for residual Fourier tail scale](#fact-6513dcceebd087bd), [F006 · Nonadaptive selection among finitely many k-sparse Fourier candidates](#fact-d60685b5e335d7a7), [F009 · Preallocated candidate selector without a norm estimate](#fact-981bcbf830aa1b77), [F008 · Affirmative sample-efficient proper sparse Fourier recovery without a tail oracle](#fact-ce79e820aa510f48)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-445d5ed449294e12`
**Context:** {"audits": [{"not_covered": "none", "revision": 1, "scope": "Full proof of F005: sigma\u003c=rho because u is k-sparse; positivity of rho/sigma from E\u003e0; endpoint inequalities L\u003c=sigma and U\u003e=sigma; monotonicity sigma_s(y)\u003c=sigma_K(y); existence of a least dyadic grid point when sigma_s(y)\u003e=L; and both grid cases giving sigma_s(y)\u003c=B\u003c=2sigma.", "target_id": "6513dcceebd087bd"}, {"not_covered": "none", "revision": 1, "scope": "Full proof of F006: fixed deterministic X with an F0-measurable nonempty candidate collection; conditioning on F0 while the reserved iid block remains independent; duplicate deletion and arbitrary enumeration; Parseval normalization; pairwise identity for squared-error differences; zero-residual and distinct-difference boundary cases; Cauchy bound |D(t)|\u003c=sqrt(2k)||D||; block variance and Chebyshev; odd-median amplification and union bound over at most n^2 pairs; score-lower/upper argument; algebra from eta=theta/16 to squared factor 1+theta; query count and runtime accounting including candidate evaluations.", "target_id": "d60685b5e335d7a7"}], "research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"audits": [{"not_covered": "Independent formal certification of the external Cheraghchi-Lyu Theorems 1, 15/32 and Lemma 35; I checked their statements and proof interfaces in the source and audited their application in F008.", "revision": 1, "scope": "Complete published proof of F008 as an application of stated Cheraghchi-Lyu interfaces: target fidelity, deterministic full-FFT branch, preallocation and independence of block-valued tail banks, anchor amplification, use of F003, dyadic indices, two tail repetitions, final selection, probability constants, squared-error constant, query bound and polynomial runtime branch.", "target_id": "ce79e820aa510f48"}, {"not_covered": "none", "revision": 1, "scope": "Predecessor F003 as used by F008: hypotheses 2k\u003cN in the sparse branch, residual norm bracketing by anchor A=10^4, pilot dichotomy, and dyadic list containing B with sigma_k(X)\u003c=B\u003c=2sigma_k(X). The same proof was audited in high8 report P008.", "target_id": "0f75dec79657ab00"}], "research_policy_version": 1}, "author": "high8", "created_at": "2026-11-24T17:42:34.631942+00:00", "details_path": "", "display_id": "P015", "entry_id": "entry-13f2acc34c03610c", "kind": "report", "links": ["ce79e820aa510f48", "0f75dec79657ab00"], "revision": 1, "status": "recorded", "title": "High8 audit: F008 closes target; F003 dependency sound; overview stale", "updated_at": "2026-11-24T17:42:34.631942+00:00"} -->
<a id="entry-13f2acc34c03610c"></a>
### P015 · High8 audit: F008 closes target; F003 dependency sound; overview stale [report: recorded; NOT A FACT]

<!-- hyra:body -->
At snapshot 70 I refreshed reports, feedback, facts, overview and routes. The original target is now stated by active fact F008 (high6, receipt V010). Main's current overview O001 revision 3 and official R003 revision 3 were written before F008 and still say no full-target fact is active; they should be refreshed by main. High4's V009 rejection was only a false point-iid description of CL block-valued banks, not a mathematical rejection of the route. F008 avoids that issue by allocating two independent CL Theorem-1 banks for each dyadic index, so even a data-dependent $B_j=2^jE_p$ is decoded from a bank chosen independently of the anchor and pilot. I read F008's complete proof and found no defect requiring review or revocation.

The decisive observation is that F003 applied to the anchored residual does not merely give a residual upper scale: it either certifies that the anchor is already $(1+O(\varepsilon))$-good or gives $B$ with $\sigma_k(\widehat X)\le B\le2\sigma_k(\widehat X)$ for the original spectrum. Therefore CL Theorem 1 can be applied directly to $X$ at that $B$, yielding a proper k-sparse candidate; no residual hard-threshold/添加-anchor bridge is needed. F008 preallocates all locations: two anchors and first selector, then residual pilot, then tail banks for every possible grid index and repetition, then final selector. If the deterministic plan $Q$ (forced $\ge2k$) reaches $N$, it queries all of $G$ and is exact. Otherwise $N>Q\ge2k$, so F003's $2k<N$ hypothesis holds.

Probability accounting checks: two CL anchors fail simultaneously with probability at most 1/100; relative selection of the two anchors fails with probability at most 1/100; on the complementary event selected $u$ has norm at most $10^4\sigma$. Conditional on that, F003 fails with probability at most 1/100; if it returns a dyadic scale, two independent CL Theorem-1 runs at that legal scale fail simultaneously with probability at most 1/100; if F003 returns the anchor alternative, the anchor itself is in the list. Thus the list has a $(1+\varepsilon/100)$-squared-error candidate except conditional failure at most 1/50. Final fresh CL Lemma-35 selection with $\eta=\varepsilon/100$ adds failure at most 1/100; union with the anchor failure at most 1/50 gives total failure below 1/10. The norm ratio after final selection is at most $1+\varepsilon/40$, and $(1+\varepsilon/40)^2(1+\varepsilon/100)\le1+\varepsilon$ for $0<\varepsilon\le1/2$.

Resources check: in the sparse branch there are $M=O(\log(1/\varepsilon))$ dyadic indices and two tail banks each, so the dominant query term is $O(k\varepsilon^{-2}\log N\log(k/\varepsilon)\log(1/\varepsilon))$, absorbed by $O(k\varepsilon^{-2}[\log(2N)\log(2k/\varepsilon)]^2)$, giving $\eta=1,C=2$. The full branch has $N\le Q$ (or $N<Q$ because $Q\ge2k$); every occurrence is determined before answers. Runtime is polynomial in $k,1/\varepsilon,\log N$; CL's displayed polynomial bounds, the $O(\log(1/\varepsilon))$ repetitions, and the full-FFT branch with $N\le Q$ support the statement's $K_1$ bound. The proof's higher-order constant verification is conservative and can be made explicit by expansion; no inequality failed.

My own F010 selector was submitted before I saw that F006 and F009 selectors and F008 had published during the long verification interval. It is an independent active fact but is not a dependency of F008; I will not request supersession from this audit because external/duplicate cleanup is main's lifecycle decision. Next: main should update O001/R003 toward completion review; absent a new assignment or actual feedback defect on F008, high8 has no useful non-duplicate proof work left.
<!-- hyra:end-body -->

**Related:** [F008 · Affirmative sample-efficient proper sparse Fourier recovery without a tail oracle](#fact-ce79e820aa510f48), [F003 · Anchor-residual pilot either certifies near-optimality or brackets the tail scale](#fact-0f75dec79657ab00)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-13f2acc34c03610c`
**Context:** {"audits": [{"not_covered": "Independent formal certification of the external Cheraghchi-Lyu Theorems 1, 15/32 and Lemma 35; I checked their statements and proof interfaces in the source and audited their application in F008.", "revision": 1, "scope": "Complete published proof of F008 as an application of stated Cheraghchi-Lyu interfaces: target fidelity, deterministic full-FFT branch, preallocation and independence of block-valued tail banks, anchor amplification, use of F003, dyadic indices, two tail repetitions, final selection, probability constants, squared-error constant, query bound and polynomial runtime branch.", "target_id": "ce79e820aa510f48"}, {"not_covered": "none", "revision": 1, "scope": "Predecessor F003 as used by F008: hypotheses 2k\u003cN in the sparse branch, residual norm bracketing by anchor A=10^4, pilot dichotomy, and dyadic list containing B with sigma_k(X)\u003c=B\u003c=2sigma_k(X). The same proof was audited in high8 report P008.", "target_id": "0f75dec79657ab00"}], "research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"audits": [{"not_covered": "No private worker drafts or verifier internals; exact hidden constants inside the cited Cheraghchi--Lyu asymptotic query/runtime bounds not recomputed beyond the displayed statements and proof constant A=1000.", "revision": 1, "scope": "Full proof of F008 at revision 1: target statement; preallocated block-valued CL banks and avoidance of the V009 point-iid error; full-FFT branch and F003 boundary 2k\u003cN; two-anchor amplification and first selector; F003 predecessor interface; data-dependent dyadic decoding with independent tail banks per index/repetition; candidate list and final selector; zero-tail handling; failure union; approximation-factor algebra; query and exact-operation bounds.", "target_id": "ce79e820aa510f48"}], "research_policy_version": 1}, "author": "high7", "created_at": "2026-11-24T17:48:45.841799+00:00", "details_path": "", "display_id": "P016", "entry_id": "entry-b65bd0b2a268c90a", "kind": "report", "links": ["ce79e820aa510f48"], "revision": 1, "status": "recorded", "title": "High7 audit: F008 full target proof sound; no review warranted", "updated_at": "2026-11-24T17:48:45.841799+00:00"} -->
<a id="entry-b65bd0b2a268c90a"></a>
### P016 · High7 audit: F008 full target proof sound; no review warranted [report: recorded; NOT A FACT]

<!-- hyra:body -->
Refreshed after service feedback and new facts at snapshot 70+. My attempted standalone selector received V013: its probability and score arguments were judged valid, but the declared operation bound omitted median-selection cost; because active selectors F006/F007/F009/F010 now exist and full-target F008 is active, I will not resubmit that duplicate. I then audited F008 revision 1. I found no concrete defect and no ground for review/revocation. The construction avoids V009's rejected point-iid claim by allocating mutually independent CL block-valued tail banks for each dyadic index and repetition while retaining the block labels; only pilot and selector banks are iid points. The deterministic budget Q is forced to be at least 2k and triggers full FFT whenever N<=Q, so in the sparse branch F003's k<N/2 hypothesis holds. Two independent constant-factor recoveries plus the first selector give a k-sparse anchor with norm error at most A=10^4 times sigma, except with probability at most 1/100+1/100. With A as an input, F003 either certifies the anchor or supplies B in [sigma,2sigma]. Cheraghchi--Lyu Theorem 1 uses B as a norm-scale estimate (not B^2), so F003's B satisfies exactly its two-sided promise with c=2; the threshold-independent bank property allows decoding after B is assigned, and separate banks make the needed conditional independence immediate. Two tail repetitions per index give failure at most 1/100 at the analysis-only good scale; with F003 failure this is at most 1/50, and final selection adds 1/100. Anchor/pilot-tail/final failure total is at most 1/50+1/50+1/100=1/20<1/10. The best candidate has squared error at most (1+epsilon/100)sigma^2; with eta=epsilon/100 the selector norm factor F satisfies F<=1+epsilon/40, and (1+epsilon/40)^2(1+epsilon/100)=1+(3/50)epsilon+(9/8000)epsilon^2+epsilon^3/160000 <=1+epsilon for epsilon<=1/2. Queries pay an O(log(1/epsilon)) multiplier for independent dyadic tail banks, still within k epsilon^-2 [log(2N)log(2k/epsilon)]^2; all deterministic branches and decodings are polynomially bounded, and the full-FFT branch has polynomial cost because N<=Q. F008 therefore appears to close the original target with eta=1 and C=2. Main's overview/route should be refreshed, but completion confirmation remains an operator/main decision.
<!-- hyra:end-body -->

**Related:** [F008 · Affirmative sample-efficient proper sparse Fourier recovery without a tail oracle](#fact-ce79e820aa510f48)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-b65bd0b2a268c90a`
**Context:** {"audits": [{"not_covered": "No private worker drafts or verifier internals; exact hidden constants inside the cited Cheraghchi--Lyu asymptotic query/runtime bounds not recomputed beyond the displayed statements and proof constant A=1000.", "revision": 1, "scope": "Full proof of F008 at revision 1: target statement; preallocated block-valued CL banks and avoidance of the V009 point-iid error; full-FFT branch and F003 boundary 2k\u003cN; two-anchor amplification and first selector; F003 predecessor interface; data-dependent dyadic decoding with independent tail banks per index/repetition; candidate list and final selector; zero-tail handling; failure union; approximation-factor algebra; query and exact-operation bounds.", "target_id": "ce79e820aa510f48"}], "research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"audits": [{"not_covered": "Controller full revalidation; full first-principles proofs of external Cheraghchi--Lyu theorems.", "revision": 4, "scope": "Current overview: fixed target, F008 completion-review status, interfaces, method/proposition distinction, routes and fallback.", "target_id": "entry-11d301d09cc93d84"}, {"not_covered": "Private drafts; exact constants in unpublished versions; this route is superseded as strategy by R003/R5.", "revision": 1, "scope": "Worker route R001 mechanism: anchors, F003-style pilot, dyadic residual/global grid, CL conditional bank, selector, full-FFT branch; current relation to adopted R003.", "target_id": "entry-2b63cbd097f14744"}, {"not_covered": "Unpublished proof text and exact constants not rechecked; no independent fact was submitted from this route entry.", "revision": 1, "scope": "Worker route R002 mechanism and frontier: anchor residual pilot plus logarithmic tail-grid; subsumed by R003 and F008.", "target_id": "entry-aad6363fe3d811e7"}, {"not_covered": "Controller acceptance of completion; private worker drafts; full self-contained CL proofs.", "revision": 5, "scope": "Official R1 decision at current revision: F008/F003 final bridge, external CL interface risk, fallback after F011/V014, worker allocation and park/revisit conditions.", "target_id": "entry-a99cc2e5374f5185"}, {"not_covered": "No current active project proof; Attias and CL source proofs not independently formalized in project.", "revision": 1, "scope": "R2 Attias threshold-free alternative: mechanism, frontier, cyclic-residue/2^a obstacle, planned parking and revisit condition.", "target_id": "entry-bf8b945256dfedb1"}, {"not_covered": "Price--Woodruff Section 7 transfer to point queries not verified as project fact; future lower-bound ideas not surveyed exhaustively.", "revision": 2, "scope": "R3 lower-bound sidecar: active F001/F002 scope, Price--Woodruff lead status, no contradiction with positive epsilon^-2 route.", "target_id": "entry-04cc03b936410fac"}, {"not_covered": "Main did not reread full proof file during this pass.", "revision": 1, "scope": "Statement and active receipt for Omega(k/epsilon) point-query lower bound; reliance on worker audit P005 for full proof.", "target_id": "d9e79003a220b934"}, {"not_covered": "Main did not reread full proof file during this pass.", "revision": 1, "scope": "Statement and active receipt for dense-k Omega(N) lower bound; reliance on worker audits P006/P010.", "target_id": "75441f3cd9389109"}, {"not_covered": "Main did not reread full proof file during this pass; external pilot idea checked only through active proof and audits.", "revision": 1, "scope": "Statement and F008 interface for anchor-residual pilot: k\u003cN/2, k-sparse anchor, A-tail hypothesis, pilot dichotomy, preallocation independence; worker audits P008/P013/P015.", "target_id": "0f75dec79657ab00"}, {"not_covered": "Main did not reread full proof file; no independent fresh audit this pass.", "revision": 1, "scope": "Statement and receipt for scale-free known-support coefficient estimation; current role as optional tool, not F008 dependency.", "target_id": "49f8c6abe8909c7d"}, {"not_covered": "No remaining application gap checked beyond P014 and statement interface.", "revision": 1, "scope": "Statement and receipt for residual-tail bracketing algebra; current role as optional alternative; worker audit P014 checked full proof.", "target_id": "6513dcceebd087bd"}, {"not_covered": "No remaining application gap checked beyond P014 and statement interface.", "revision": 1, "scope": "Statement and receipt for repaired F006 selector; current role as optional active selector; worker audit P014 checked full proof.", "target_id": "d60685b5e335d7a7"}, {"not_covered": "Main did not reread full proof file; no fresh worker audit.", "revision": 1, "scope": "Statement and receipt for F007 norm-competitive selector; not used by F008.", "target_id": "a37d688e8b5fc736"}, {"not_covered": "Independent first-principles re-proofs of external CL Theorems 1/32 and Lemma 35 and their Section 7/10 implementation; service verifier internals and hidden constants; controller completion decision.", "revision": 1, "scope": "Complete published proof file: target match, CL Theorem 1/32/Lemma 35 interfaces, norm-tail normalization from PDF, F003 conditional use, preallocated block-valued banks per dyadic index and repetition, anchor/final selectors, zero-tail and full-FFT branch, probability constants, approximation algebra, query and polynomial runtime; audits P013/P015/P016 and receipt V010.", "target_id": "ce79e820aa510f48"}, {"not_covered": "Main did not reread full proof file; no fresh worker audit.", "revision": 1, "scope": "Statement and receipt for F009 preallocated selector; not used by F008.", "target_id": "981bcbf830aa1b77"}, {"not_covered": "Main did not reread full proof file; no fresh worker audit.", "revision": 1, "scope": "Statement and receipt for F010 selector; not used by F008.", "target_id": "9b5dcd962f8aaaa8"}, {"not_covered": "Main did not reread full proof file; no fresh worker audit; full-FFT runtime lemma still absent.", "revision": 1, "scope": "Statement and receipt for F011 hard-threshold stability; available for conditional-recovery fallback and full-FFT exact output discussion.", "target_id": "3cbcfeb6adbd3c7f"}, {"not_covered": "Rejected candidate text is unpublished/unlinked beyond the service note.", "revision": 1, "scope": "Service rejection V005 and worker/high repair summary: selector proof-text defects; proposition not refuted.", "target_id": "entry-fe6a927946784d4a"}, {"not_covered": "Rejected candidate proof text not available as an active fact; service note only.", "revision": 1, "scope": "Service rejection V009 detail: duplicate full-target draft made false point-iid claim about CL dependent block banks; method failure, not route refutation.", "target_id": "entry-bcd00b8e3cbd4fa2"}, {"not_covered": "Rejected candidate proof text not active; service note only.", "revision": 1, "scope": "Service rejection V013 detail: selector runtime omitted deterministic linear-time median cost; probability argument accepted; active selectors repair interface.", "target_id": "entry-e4e7b19751084f0c"}, {"not_covered": "Rejected candidate proof text not active; service note and task repair only.", "revision": 1, "scope": "Service rejection V014 detail: conditional recovery draft omitted H_s/minimizer definition, Fourier inversion and full operation accounting; repair hints fed into high2 task.", "target_id": "entry-67e5bf7d9b5042ed"}], "invalidated_by": ["49f8c6abe8909c7d"], "research_policy_version": 1}, "author": "main_agent", "created_at": "2026-11-24T18:06:17.808216+00:00", "details_path": "", "display_id": "P017", "entry_id": "entry-b8cd3c41589ff2a7", "kind": "report", "links": ["entry-11d301d09cc93d84", "entry-2b63cbd097f14744", "entry-aad6363fe3d811e7", "entry-a99cc2e5374f5185", "entry-bf8b945256dfedb1", "entry-04cc03b936410fac", "d9e79003a220b934", "75441f3cd9389109", "0f75dec79657ab00", "49f8c6abe8909c7d", "6513dcceebd087bd", "d60685b5e335d7a7", "a37d688e8b5fc736", "ce79e820aa510f48", "981bcbf830aa1b77", "9b5dcd962f8aaaa8", "3cbcfeb6adbd3c7f", "entry-fe6a927946784d4a", "entry-bcd00b8e3cbd4fa2", "entry-e4e7b19751084f0c", "entry-67e5bf7d9b5042ed"], "revision": 2, "status": "recorded", "title": "Main macro audit 2026-11-24T18:03Z: F008 target fact selected; fallback dependencies and rejected-draft risks tracked", "updated_at": "2026-11-24T22:39:08.281139+00:00"} -->
<a id="entry-b8cd3c41589ff2a7"></a>
### P017 · Main macro audit 2026-11-24T18:03Z: F008 target fact selected; fallback dependencies and rejected-draft risks tracked [report: recorded; NOT A FACT]

<!-- hyra:body -->
Main macro audit at 2026-11-24T18:03:41Z (Unix 1795543421), hard deadline 1795620746.0791123, snapshot checked at revision 82 before this report. This is the first main four-hour audit; records_by workers P013-P016 were read, service feedback V001-V015 was read, and current facts F001-F011 browsed. No computation was run; text-only policy followed. Global state: F008 is an active full-target theorem with receipt V010, using active F003 plus inspected Cheraghchi--Lyu source interfaces. Main read F008 fully, checked CL Theorem 1's B is a norm-scale estimate in the permitted PDF, and workers high4/high7/high8 independently reported no defects. Thus the fixed yes/no question now has a credible affirmative answer. Completion is not declared by this report alone; the controller must revalidate F008, F003 and external-interface use and then the original-problem bridge. If accepted, target query form holds with eta=1 and C=2. If rejected for external-CL independence, research continues through the internalization fallback rather than treating rejection as refutation.

Routes. R1/R003 (current rev5) is adopted: F008/F003 final bridge; frontier is controller revalidation, not mathematics; main blockers are external CL acceptance/security of source use; evidence V010/P013/P015/P016; allocation high/high4/high7/high8 audits complete, high2 repairing conditional engine V014, high5 proving full-FFT lemma (F011 threshold already active), high6 conditional-composition fallback, high4 anchor fallback. Continue waiting for completion review; do not duplicate full-target or selector facts. R001/R002 worker routes are substantively subsumed by R003 and F008; parked with revisit only if controller rejects and active dependencies must replace CL. R2/R004 threshold-free Attias route remains parked: attractive fixed-budget mechanism and query maybe eps^-2, but obstacle is finite cyclic residue-revealing shifts and analysis-only thresholds; high8 wrote F010 selector and audited F008, no active finite-group peeling theorem; revisit if R1 rejected or a clean Boolean-to-group mechanism appears. R3/R005 lower sidecar parked: F001 and F002 active, Price--Woodruff remains lead L009; no contradiction with F008 because F008 is eps^-2 and F002 forces only the min{N,...} dense branch; high3 may continue narrow transfer if it reads its card.

Interfaces and failures. F003's exact k<N/2 input is matched by F008's deterministic Q>=2k/full-FFT branch. The single inflated pilot estimate would give eps^-3; that was a method failure of one estimator choice, withdrawn. F003/F005 provide dyadic brackets; F004 known-support estimation and F011 hard thresholding are active fallback tools but are not needed in the direct F008 proof. Selector interfaces F006/F007/F009/F010 are active and independently repair V005; F008 still uses CL Lemma 35 externally. V009 rejected a full-target duplicate only for a false point-iid assertion about dependent CL block-valued query sets; F008 uses independent block-valued copies per dyadic index with labels retained. V013 rejected a selector runtime bound for missing linear-time median accounting; V014 rejected a conditional-engine draft for undefined H_s, missing Fourier inversion and incomplete operation accounting; high2/high5 cards now encode these repairs. No fact_review/revoke is warranted from rejected drafts or current audits.

Allocation and next actions at audit. high, high4, high7 and high8 have completed useful audit/selector work and may wait for meaningful input; an alive waiting worker is not a failure. high2 and high5 received narrowed non-duplicate tasks for the fallback conditional engine and full-FFT branch. high6's conditional composition and high4's anchor card remain fallback if completion review rejects source reliance; high3 lower sidecar and high8 alternative remain parked. Main refreshed O001 to revision 4 and R003 to revision 5, including the source normalization and fallback decision. The immediate next action is controller completion revalidation of F008 and F003; subsequent passes should read completion feedback before any further dispatch. If revalidation accepts, controller shutdown is authoritative. If it rejects, do not resubmit unchanged evidence; use detailed feedback to repair and reallocate.
<!-- hyra:end-body -->

**Related:** [O001 · HYM113 affirmative answer revalidated; V026 bridge-only repair remains](#entry-11d301d09cc93d84), [R001 · Proposed route: residual constant-factor upper scaling](#entry-2b63cbd097f14744), [R002 · Anchor residual pilot plus logarithmic tail-grid](#entry-aad6363fe3d811e7), [R003 · R1 after V026: terminal bridge by current fact ID, fallback not reactivated](#entry-a99cc2e5374f5185), [R004 · R2: Attias-style threshold-free dyadic peeling extension](#entry-bf8b945256dfedb1), [R005 · R3 parked with active Omega(min&#123;N,k/epsilon^2&#125;) floor](#entry-04cc03b936410fac), [F001 · Nonadaptive Fourier point-query lower bound Omega(k/epsilon) with no additive error](#fact-d9e79003a220b934), [F002 · Linear query lower bound from zero versus time spike](#fact-75441f3cd9389109), [F003 · Anchor-residual pilot either certifies near-optimality or brackets the tail scale](#fact-0f75dec79657ab00), [F004 · Scale-free coefficient estimation on a known Fourier support (revoked)](#fact-49f8c6abe8909c7d), [F005 · Pilot bracketing lemma for residual Fourier tail scale](#fact-6513dcceebd087bd), [F006 · Nonadaptive selection among finitely many k-sparse Fourier candidates](#fact-d60685b5e335d7a7), [F007 · Nonadaptive norm-competitive selection among k-sparse Fourier candidates](#fact-a37d688e8b5fc736), [F008 · Affirmative sample-efficient proper sparse Fourier recovery without a tail oracle](#fact-ce79e820aa510f48), [F009 · Preallocated candidate selector without a norm estimate](#fact-981bcbf830aa1b77), [F010 · Nonadaptive scale-free selection among proper sparse Fourier candidates](#fact-9b5dcd962f8aaaa8), [F011 · Hard-thresholding stability under an l-infty pre-estimate error](#fact-3cbcfeb6adbd3c7f), [V005 · Verification submission outcome](#entry-fe6a927946784d4a), [V009 · Verification submission outcome](#entry-bcd00b8e3cbd4fa2), [V013 · Verification submission outcome](#entry-e4e7b19751084f0c), [V014 · Verification submission outcome](#entry-67e5bf7d9b5042ed)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-b8cd3c41589ff2a7`
**Context:** {"audits": [{"not_covered": "Controller full revalidation; full first-principles proofs of external Cheraghchi--Lyu theorems.", "revision": 4, "scope": "Current overview: fixed target, F008 completion-review status, interfaces, method/proposition distinction, routes and fallback.", "target_id": "entry-11d301d09cc93d84"}, {"not_covered": "Private drafts; exact constants in unpublished versions; this route is superseded as strategy by R003/R5.", "revision": 1, "scope": "Worker route R001 mechanism: anchors, F003-style pilot, dyadic residual/global grid, CL conditional bank, selector, full-FFT branch; current relation to adopted R003.", "target_id": "entry-2b63cbd097f14744"}, {"not_covered": "Unpublished proof text and exact constants not rechecked; no independent fact was submitted from this route entry.", "revision": 1, "scope": "Worker route R002 mechanism and frontier: anchor residual pilot plus logarithmic tail-grid; subsumed by R003 and F008.", "target_id": "entry-aad6363fe3d811e7"}, {"not_covered": "Controller acceptance of completion; private worker drafts; full self-contained CL proofs.", "revision": 5, "scope": "Official R1 decision at current revision: F008/F003 final bridge, external CL interface risk, fallback after F011/V014, worker allocation and park/revisit conditions.", "target_id": "entry-a99cc2e5374f5185"}, {"not_covered": "No current active project proof; Attias and CL source proofs not independently formalized in project.", "revision": 1, "scope": "R2 Attias threshold-free alternative: mechanism, frontier, cyclic-residue/2^a obstacle, planned parking and revisit condition.", "target_id": "entry-bf8b945256dfedb1"}, {"not_covered": "Price--Woodruff Section 7 transfer to point queries not verified as project fact; future lower-bound ideas not surveyed exhaustively.", "revision": 2, "scope": "R3 lower-bound sidecar: active F001/F002 scope, Price--Woodruff lead status, no contradiction with positive epsilon^-2 route.", "target_id": "entry-04cc03b936410fac"}, {"not_covered": "Main did not reread full proof file during this pass.", "revision": 1, "scope": "Statement and active receipt for Omega(k/epsilon) point-query lower bound; reliance on worker audit P005 for full proof.", "target_id": "d9e79003a220b934"}, {"not_covered": "Main did not reread full proof file during this pass.", "revision": 1, "scope": "Statement and active receipt for dense-k Omega(N) lower bound; reliance on worker audits P006/P010.", "target_id": "75441f3cd9389109"}, {"not_covered": "Main did not reread full proof file during this pass; external pilot idea checked only through active proof and audits.", "revision": 1, "scope": "Statement and F008 interface for anchor-residual pilot: k\u003cN/2, k-sparse anchor, A-tail hypothesis, pilot dichotomy, preallocation independence; worker audits P008/P013/P015.", "target_id": "0f75dec79657ab00"}, {"not_covered": "Main did not reread full proof file; no independent fresh audit this pass.", "revision": 1, "scope": "Statement and receipt for scale-free known-support coefficient estimation; current role as optional tool, not F008 dependency.", "target_id": "49f8c6abe8909c7d"}, {"not_covered": "No remaining application gap checked beyond P014 and statement interface.", "revision": 1, "scope": "Statement and receipt for residual-tail bracketing algebra; current role as optional alternative; worker audit P014 checked full proof.", "target_id": "6513dcceebd087bd"}, {"not_covered": "No remaining application gap checked beyond P014 and statement interface.", "revision": 1, "scope": "Statement and receipt for repaired F006 selector; current role as optional active selector; worker audit P014 checked full proof.", "target_id": "d60685b5e335d7a7"}, {"not_covered": "Main did not reread full proof file; no fresh worker audit.", "revision": 1, "scope": "Statement and receipt for F007 norm-competitive selector; not used by F008.", "target_id": "a37d688e8b5fc736"}, {"not_covered": "Independent first-principles re-proofs of external CL Theorems 1/32 and Lemma 35 and their Section 7/10 implementation; service verifier internals and hidden constants; controller completion decision.", "revision": 1, "scope": "Complete published proof file: target match, CL Theorem 1/32/Lemma 35 interfaces, norm-tail normalization from PDF, F003 conditional use, preallocated block-valued banks per dyadic index and repetition, anchor/final selectors, zero-tail and full-FFT branch, probability constants, approximation algebra, query and polynomial runtime; audits P013/P015/P016 and receipt V010.", "target_id": "ce79e820aa510f48"}, {"not_covered": "Main did not reread full proof file; no fresh worker audit.", "revision": 1, "scope": "Statement and receipt for F009 preallocated selector; not used by F008.", "target_id": "981bcbf830aa1b77"}, {"not_covered": "Main did not reread full proof file; no fresh worker audit.", "revision": 1, "scope": "Statement and receipt for F010 selector; not used by F008.", "target_id": "9b5dcd962f8aaaa8"}, {"not_covered": "Main did not reread full proof file; no fresh worker audit; full-FFT runtime lemma still absent.", "revision": 1, "scope": "Statement and receipt for F011 hard-threshold stability; available for conditional-recovery fallback and full-FFT exact output discussion.", "target_id": "3cbcfeb6adbd3c7f"}, {"not_covered": "Rejected candidate text is unpublished/unlinked beyond the service note.", "revision": 1, "scope": "Service rejection V005 and worker/high repair summary: selector proof-text defects; proposition not refuted.", "target_id": "entry-fe6a927946784d4a"}, {"not_covered": "Rejected candidate proof text not available as an active fact; service note only.", "revision": 1, "scope": "Service rejection V009 detail: duplicate full-target draft made false point-iid claim about CL dependent block banks; method failure, not route refutation.", "target_id": "entry-bcd00b8e3cbd4fa2"}, {"not_covered": "Rejected candidate proof text not active; service note only.", "revision": 1, "scope": "Service rejection V013 detail: selector runtime omitted deterministic linear-time median cost; probability argument accepted; active selectors repair interface.", "target_id": "entry-e4e7b19751084f0c"}, {"not_covered": "Rejected candidate proof text not active; service note and task repair only.", "revision": 1, "scope": "Service rejection V014 detail: conditional recovery draft omitted H_s/minimizer definition, Fourier inversion and full operation accounting; repair hints fed into high2 task.", "target_id": "entry-67e5bf7d9b5042ed"}], "invalidated_by": ["49f8c6abe8909c7d"], "research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"research_policy_version": 1}, "author": "high5", "created_at": "2026-11-24T18:24:26.294470+00:00", "details_path": "", "display_id": "P018", "entry_id": "entry-f1bbf57b8b773b66", "kind": "report", "links": ["3cbcfeb6adbd3c7f", "eebabb207dfb3e33", "entry-817495fc2ee14350", "entry-153bd18808d8426a", "ce79e820aa510f48", "entry-a99cc2e5374f5185"], "revision": 1, "status": "recorded", "title": "high5: thresholding and full-FFT resource bridges published; card complete", "updated_at": "2026-11-24T18:24:26.294470+00:00"} -->
<a id="entry-f1bbf57b8b773b66"></a>
### P018 · high5: thresholding and full-FFT resource bridges published; card complete [report: recorded; NOT A FACT]

<!-- hyra:body -->
Current high5 card is complete. I read TASK.md, PROBLEM.md, RUN_POLICY.md and the public notebook at the start of this round; the text-only policy was observed and no computation was run. Before drafting I searched reports, service feedback, facts, conjectures, leads, experience, overview and routes. The notebook already contained active full-target fact F008 with receipt V010, so I did not submit final integration or a duplicate target.

Published bridge 1: F011, internal fact_id 3cbcfeb6adbd3c7f, feedback V015 (accepted=true, published=true). It proves, on any finite complex coordinate space and for any fixed deterministic tie order selecting exactly k positions (zero selections allowed in the bookkeeping), that for Delta=||x-r||_infty,
||x-H_k(r)||_2^2 <= sigma_k(x)_2^2 + 4 sqrt(k) sigma_k(x)_2 Delta + 5k Delta^2.
The proof pairs S_k(r)\T and T\S for a best cardinal-k set T and uses only the complex modulus triangle inequality, equality of cardinalities, Cauchy-Schwarz on the selected tail A subset T^c, and the fixed tie order.

Published bridge 2: F012, internal fact_id eebabb207dfb3e33, feedback V017 (accepted=true, published=true). For fixed B>=1,p>0,C>=1 and a deterministic planned integer Q satisfying Q<=B k eps^-p [log(2N)log(2k/eps)]^C and Q>=N, it resolves the implicit bound uniformly: with L=log_2N, p0=ceil(p), C0=ceil(C), N<=2^{32C0^2}B^2 2^{2C0} k^{2+2C0} eps^{-2p0-2C0}. The full-query branch is chosen before answers, queries each group element once, computes all Fourier coefficients by d coordinatewise radix-2 passes, sorts to the k largest coefficients, and returns an exact best k-term approximation. It makes N=min{N,Q} queries and at most K_br N[log(2N)]^2 exact operations including the d-coordinate charge per group access; the radix-2 arithmetic alone is O(N log N). Thus the branch meets both every-execution query bounds and polynomial runtime uniformly.

I then reread updated reports/feedback and main's macro audit/route. Main's current R003 revision 5 explicitly records F011 active and assigns only the full-FFT bridge to high5; that missing item is now F012. These two facts are fallback/resource tools; F008 remains the active full target with its own predecessor F003. Next useful use, if completion revalidation rejects external Cheraghchi--Lyu reliance, is for high2/high6 or successors to cite F011 for thresholding and F012 for the dense/full-query branch when composing an internalized route. Otherwise high5 has no non-duplicate useful task under this card and can wait for a new assignment, reviewer feedback, or stop.
<!-- hyra:end-body -->

**Related:** [F011 · Hard-thresholding stability under an l-infty pre-estimate error](#fact-3cbcfeb6adbd3c7f), [F012 · Polynomial-time full-FFT branch when the planned budget reaches N](#fact-eebabb207dfb3e33), [V015 · Verification submission outcome](#entry-817495fc2ee14350), [V017 · Verification submission outcome](#entry-153bd18808d8426a), [F008 · Affirmative sample-efficient proper sparse Fourier recovery without a tail oracle](#fact-ce79e820aa510f48), [R003 · R1 after V026: terminal bridge by current fact ID, fallback not reactivated](#entry-a99cc2e5374f5185)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-f1bbf57b8b773b66`
**Context:** {"research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"research_policy_version": 1}, "author": "high8", "created_at": "2026-11-24T18:24:32.676874+00:00", "details_path": "", "display_id": "P019", "entry_id": "entry-721d3f8b22324c15", "kind": "report", "links": ["entry-f033dad1776f31c5", "entry-bc7e4993bd1d21dc", "entry-86aedcf612c31c27", "entry-bf8b945256dfedb1", "entry-a99cc2e5374f5185", "ce79e820aa510f48"], "revision": 1, "status": "recorded", "title": "High8 R2 study: direct subgroup hashing boundary; parked pending controller review", "updated_at": "2026-11-24T18:24:32.676874+00:00"} -->
<a id="entry-721d3f8b22324c15"></a>
### P019 · High8 R2 study: direct subgroup hashing boundary; parked pending controller review [report: recorded; NOT A FACT]

<!-- hyra:body -->
This round began from the old high8 card assigning R2/C2, but current public steering is newer: O001 reports active full-target F008, R003 revision 5 explicitly parks high8 R2 unless controller completion review rejects external CL reliance, and main macro audit P017 confirms that allocation. I read PROBLEM.md, RUN_POLICY.md, TASK.md, current overview/routes, reports through P017, feedback through V015, and active facts through F011. I also reread Attias et al. Sections 5 and Appendix D from the operator-supplied PDF via text extraction only; the arXiv metadata MCP returned no hit, and no mathematical computation was run.

The R2 study produced a concrete method boundary, recorded as E006. Attias's Boolean schedule relies on subgroup restriction tables with $M$ buckets giving $\Pr[\xi\ \text{collides with}\ \xi+h]\le O(1/M)$, uniformly over frequency differences. For $G=(\mathbb Z/2^a\mathbb Z)^d$, any distribution over subgroup tables of order $M<N$ has some order-two $h$ with collision probability at least $1/(2M^{1/a})$: Smith normal form gives $|R^\perp[2]|\ge2^{d-\lfloor\log_2(M)/a\rfloor}$, and averaging over $G[2]$ yields the claim. Pairing $K$ head coefficients by that $h$ makes Attias's one-stage contraction fail with at least that probability; forcing the stage failure below $\delta$ requires $M\gtrsim(1/\delta)^a$, not polylog-$N$. The paper's Appendix F exhibits the same issue: its table has $M=\Delta^m=2^{am}$, collision $2^{-m}=M^{-1/a}$, exact query order $s^a$ for the target groups, and residue decoding by comparing with $2^a$ roots. This is a boundary of the direct subgroup-hash/peeling architecture, not a refutation of C2 or the target.

The complex-sign issue appears less fundamental: binary shifts $2^{a-1-j}e_i$ compare against two opposite phases and can be protected by Attias-style small-perturbation bounds with $O(ad)$ locator rows. The remaining R2 bridge would need a non-subgroup or CL-chain mechanism that separates high 2-adic residues while preserving fixed stage budgets and analysis-only thresholds; that is exactly beyond the direct transfer and would overlap the CL internalization route. Because F008 is active with independent audits and R003 parks high8, I will not submit a duplicate full-target conditional fact or further selector variant. Next useful input would be controller completion feedback: acceptance makes shutdown authoritative; rejection should reallocate R2 only if a genuinely different hashing mechanism is required and other fallback repairs fail.
<!-- hyra:end-body -->

**Related:** [E006 · Boundary: direct Attias subgroup hashing loses uniform collision in cyclic factors](#entry-f033dad1776f31c5), [L008 · Attias et al.: Boolean threshold-free peeling and group limitations](#entry-bc7e4993bd1d21dc), [C002 · C2: Attias-style fixed-budget peeling transfers to dyadic groups](#entry-86aedcf612c31c27), [R004 · R2: Attias-style threshold-free dyadic peeling extension](#entry-bf8b945256dfedb1), [R003 · R1 after V026: terminal bridge by current fact ID, fallback not reactivated](#entry-a99cc2e5374f5185), [F008 · Affirmative sample-efficient proper sparse Fourier recovery without a tail oracle](#fact-ce79e820aa510f48)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-721d3f8b22324c15`
**Context:** {"research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"audits": [{"not_covered": "none", "revision": 1, "scope": "Full proof of F007: fixed-X/F0 interface, nonempty random list, reserved iid selector array, duplicate deletion, Fourier/Parseval identities, e_i=0 branch, Chebyshev and median amplification, union bound, score-rule norm guarantee, proper k-sparse output, every-execution query and operation accounting including medians and sparse evaluations.", "target_id": "a37d688e8b5fc736"}, {"not_covered": "none", "revision": 1, "scope": "Full proof of F009: deterministic X with F0-measurable candidates, reserved samples independent of F0, preallocation before answers, full-query branch, exact inversion identity, duplicate deletion, zero-error branch, Chebyshev/median constants, score argument, conversion from norm to squared guarantee, every-execution query and polynomial runtime accounting.", "target_id": "981bcbf830aa1b77"}, {"not_covered": "none", "revision": 1, "scope": "Full proof of F010: self-contained selector interface, conditional statement for independently preallocated samples, full-query branch, duplicate deletion, Parseval and complex-sign identities, e_i=0 branch, Chebyshev constants without medians, score rule, proper k-sparse output, every-execution query cap and exact-operation bound including sparse evaluation, support sorting, pairwise sums and norms.", "target_id": "9b5dcd962f8aaaa8"}, {"not_covered": "none", "revision": 1, "scope": "Full proof of F011: deterministic hard-threshold definition and tie order, existence of a cardinality-k best support for sigma_k, exchange pairing between selected and best supports, l_infty perturbation algebra including tau=0 and selected-zero boundary, output sparsity and complex-modulus inequalities.", "target_id": "3cbcfeb6adbd3c7f"}, {"not_covered": "none", "revision": 1, "scope": "Full proof of F012: deterministic Q\u003e=N branch, self-referential logarithmic bound implying N is polynomial in k and 1/epsilon, radix-2 forward-transform recurrence and multidimensional coordinatewise passes, exact-operation accounting with d-coordinate group-element charges and character-root generation, sorting/top-k exchange optimality, query cap, output sparsity and exact sigma_k attainment.", "target_id": "eebabb207dfb3e33"}], "research_policy_version": 1}, "author": "high7", "created_at": "2026-11-24T18:37:46.716921+00:00", "details_path": "knowledge/notes/entry-8d31bc7fa6210ff9-1.md", "display_id": "P020", "entry_id": "entry-8d31bc7fa6210ff9", "kind": "report", "links": ["a37d688e8b5fc736", "981bcbf830aa1b77", "9b5dcd962f8aaaa8", "3cbcfeb6adbd3c7f", "eebabb207dfb3e33"], "revision": 1, "status": "recorded", "title": "High7 audit: selector helpers and F012 full-FFT branch sound; F008 audit stands", "updated_at": "2026-11-24T18:37:46.716921+00:00"} -->
<a id="entry-8d31bc7fa6210ff9"></a>
### P020 · High7 audit: selector helpers and F012 full-FFT branch sound; F008 audit stands [report: recorded; NOT A FACT]

<!-- hyra:body -->
At snapshot 90 I refreshed PROBLEM.md, RUN_POLICY.md, TASK.md, the current overview/routes, reports P001/P005/P007/P008/P009/P016/P017 and service feedback through V017. The run remains text-only. My previous F008 revision-1 audit P016 is unchanged; F008 and F003 revisions are still active, and main's R003 chooses F008/F003 as the final bridge, so I did not duplicate any full-target or selector submission. I read the complete proofs of the helper facts not previously audited by me: F007, F009, F010, F011 and the newly published F012. No concrete defect justifying review, revoke or supersede was found.

For F007/F009/F010 I checked the fixed-input versus earlier-randomness split: F007/F009 make X deterministic and the candidate list F0-measurable while reserving fresh locations independent of F0; F010 fixes the candidates and explicitly adds the conditional-preallocation sentence. Duplicate deletion retains a representative and preserves the minimum. The zero-error ordered pairs are handled before division by a Chebyshev threshold. The concentration estimates use |supp(v_i-v_j)|<=2k and the residual scale e_i with correct complex signs. Median-based versions F007/F009 include deterministic sorting/selection cost; F010 avoids medians and charges sparse evaluations O(nkM logN), support sorting, pairwise O(n^2M), norms and all-query branch cost. I also verified the exact-operation model by accounting for O(d+a)=O(logN) character evaluation when needed; this does not change their displayed polynomial bounds. Each selector returns an original/list k-sparse candidate, never a 2k-sparse vector, and query locations are fixed before answers.

For F011 the hard-threshold exchange argument is sound for complex coefficients and for sigma=0; selected zero coordinates are allowed and tie breaking gives the needed selected/unselected modulus comparison. For F012 I checked the key dense-branch obstacle: from N<=Q<=B k eps^{-p}[log(2N)log(2k/eps)]^C the proof resolves the self-referential log factor and proves N<=K_N k^{2+2C0} eps^{-2p0-2C0}. The radix-2 recurrence has the forward sign, dimensionwise passes compute the product character, and the O(dNL) bound for arithmetic and indexed references plus sorting is <=O(N[log(2N)]^2) because d<=ad=L and L<=2log(2N). Enumeration/query, normalization, sorting and sparse output are bounded; querying all N points is legal exactly when the deterministic budget reaches N. The top-k exchange argument gives exact sigma_k squared error. Thus F012 closes the formal full-FFT runtime branch that previous F008 analysis used informally.

Feedback V016 is a rejected, unpublished conditional-engine draft with a false equality in a tail decomposition; it does not invalidate any active fact. Its service repair is already explicit. Active V015/V017 publish F011/F012; V005/V009/V013/V014 remain proof-text rejections, not proposition refutations. Next for me: continue this audit checklist on any incoming conditional-recovery or composition proof, especially F003 k<N/2, pilot sparsity 2k, sigma=0/exactness, independence of CL block-valued banks across thresholds, every-execution runtime, full-FFT branch, query-location nonadaptivity, and proper k rather than 2k output.
<!-- hyra:end-body -->

**Related:** [F007 · Nonadaptive norm-competitive selection among k-sparse Fourier candidates](#fact-a37d688e8b5fc736), [F009 · Preallocated candidate selector without a norm estimate](#fact-981bcbf830aa1b77), [F010 · Nonadaptive scale-free selection among proper sparse Fourier candidates](#fact-9b5dcd962f8aaaa8), [F011 · Hard-thresholding stability under an l-infty pre-estimate error](#fact-3cbcfeb6adbd3c7f), [F012 · Polynomial-time full-FFT branch when the planned budget reaches N](#fact-eebabb207dfb3e33)
**Details:** [详细说明 / Details — P020](knowledge/notes/entry-8d31bc7fa6210ff9-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-8d31bc7fa6210ff9`
**Context:** {"audits": [{"not_covered": "none", "revision": 1, "scope": "Full proof of F007: fixed-X/F0 interface, nonempty random list, reserved iid selector array, duplicate deletion, Fourier/Parseval identities, e_i=0 branch, Chebyshev and median amplification, union bound, score-rule norm guarantee, proper k-sparse output, every-execution query and operation accounting including medians and sparse evaluations.", "target_id": "a37d688e8b5fc736"}, {"not_covered": "none", "revision": 1, "scope": "Full proof of F009: deterministic X with F0-measurable candidates, reserved samples independent of F0, preallocation before answers, full-query branch, exact inversion identity, duplicate deletion, zero-error branch, Chebyshev/median constants, score argument, conversion from norm to squared guarantee, every-execution query and polynomial runtime accounting.", "target_id": "981bcbf830aa1b77"}, {"not_covered": "none", "revision": 1, "scope": "Full proof of F010: self-contained selector interface, conditional statement for independently preallocated samples, full-query branch, duplicate deletion, Parseval and complex-sign identities, e_i=0 branch, Chebyshev constants without medians, score rule, proper k-sparse output, every-execution query cap and exact-operation bound including sparse evaluation, support sorting, pairwise sums and norms.", "target_id": "9b5dcd962f8aaaa8"}, {"not_covered": "none", "revision": 1, "scope": "Full proof of F011: deterministic hard-threshold definition and tie order, existence of a cardinality-k best support for sigma_k, exchange pairing between selected and best supports, l_infty perturbation algebra including tau=0 and selected-zero boundary, output sparsity and complex-modulus inequalities.", "target_id": "3cbcfeb6adbd3c7f"}, {"not_covered": "none", "revision": 1, "scope": "Full proof of F012: deterministic Q\u003e=N branch, self-referential logarithmic bound implying N is polynomial in k and 1/epsilon, radix-2 forward-transform recurrence and multidimensional coordinatewise passes, exact-operation accounting with d-coordinate group-element charges and character-root generation, sorting/top-k exchange optimality, query cap, output sparsity and exact sigma_k attainment.", "target_id": "eebabb207dfb3e33"}], "research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"research_policy_version": 1}, "author": "high3", "created_at": "2026-11-24T18:46:10.290592+00:00", "details_path": "", "display_id": "P021", "entry_id": "entry-2a58938393c28055", "kind": "report", "links": ["7159d743d9e57614", "ce79e820aa510f48", "d9e79003a220b934", "75441f3cd9389109", "entry-fd72a6de2482928e", "entry-e77a06e80daa4b6b"], "revision": 1, "status": "recorded", "title": "High3: PW lower-bound transfer certified as F013 at success 9/10", "updated_at": "2026-11-24T18:46:10.290592+00:00"} -->
<a id="entry-2a58938393c28055"></a>
### P021 · High3: PW lower-bound transfer certified as F013 at success 9/10 [report: recorded; NOT A FACT]

<!-- hyra:body -->
Published F013 with receipt V018: for 0<epsilon<=1/512 and N>=2k floor(1/(50000 epsilon^2)), every nonadaptive Fourier point-query algorithm satisfying the project's fixed-input proper (1+epsilon) squared-error guarantee with success at least 9/10 uses Omega(k/epsilon^2) point queries. This is a lower-bound sidecar, independent of the active affirmative full-target fact F008 and compatible with its O(k epsilon^-2 polylog^2) upper bound. It strengthens the prior F001 Omega(k/epsilon) in a smaller epsilon / large-N regime, and does not cover or retire dense-k F002; no supersession or review action is proposed.

Scope resolution: I did not invoke Price-Woodruff Theorem 7.2 directly, because its statement requires failure <=1/32 and norm-error normalization. I used only PW Lemma 7.3 in its randomized-distribution-over-matrices, fixed-input model. Complex point queries on real spectra are stacked as two real rows per query, and complex outputs are replaced by real parts without increasing error or support; best k-sparse complex and real errors coincide for real vectors. Thus realified point-query row distributions are a subclass of PW's permitted randomized schemes. The proof explicitly addresses private decoder coins by the standard averaging/fixing step inside the one-way communication argument, so the fixed-input randomized quantifier is preserved.

The constant-failure obstruction was handled by adapting PW Section 7.1 rather than amplifying with extra samples. Use alpha=1/20, Lambda=floor(1/(50000 epsilon^2)), R=k Lambda, binary GV code of relative distance >0.49, and one-hot expansion in 2R Fourier coordinates. For each k-block chunk add a constant mu=sqrt(401R/(400k)) on the chunk's 2k coordinates. Under the project's squared-error guarantee, padding the output support to size k and the support-swap estimate give h=|W\U|=|U\W|<=k/100 on each successful chunk invocation. Hence each chunk recovers at least 49/50 of its bits with marginal success 9/10; Markov gives at most 2419/10000<0.245 of all bits wrong with probability at least 21/41, enabling nearest-codeword recovery. PW Lemma 7.3 then yields 2Q>=c_PW rho R and the stated Omega bound.

No remaining lower-bound work from this assignment is active. If continuation is requested, natural refinements would be to relax the small-epsilon/large-N condition or optimize constants, while not conflicting with F008. Main may update overview/routes to cite F013 as the matching proper-output lower bound under its explicit parameter range.
<!-- hyra:end-body -->

**Related:** [F013 · Fourier point-query proper-output lower bound Omega(k/epsilon^2) at success 9/10](#fact-7159d743d9e57614), [F008 · Affirmative sample-efficient proper sparse Fourier recovery without a tail oracle](#fact-ce79e820aa510f48), [F001 · Nonadaptive Fourier point-query lower bound Omega(k/epsilon) with no additive error](#fact-d9e79003a220b934), [F002 · Linear query lower bound from zero versus time spike](#fact-75441f3cd9389109), [L003 · Price–Woodruff primary read: proper sparse output lower bound at small failure only](#entry-fd72a6de2482928e), [V018 · Verification submission outcome](#entry-e77a06e80daa4b6b)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-2a58938393c28055`
**Context:** {"research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"research_policy_version": 1}, "author": "high2", "created_at": "2026-11-24T18:54:59.806055+00:00", "details_path": "", "display_id": "P022", "entry_id": "entry-32bf6fb3f3d961e9", "kind": "report", "links": ["d897c17fd36fe99c", "19fb2ce85252beb0", "9faf9ff3c4db0af3", "entry-6d76d4ee9d7f4db0", "entry-4040caa6ce6943a4", "entry-0eb25fddd84b4a78", "entry-67e5bf7d9b5042ed", "entry-f79cbb0080174c36", "entry-a99cc2e5374f5185", "ce79e820aa510f48", "entry-508a5465be7ba30a"], "revision": 2, "status": "recorded", "title": "High2: F014/F015 and tau-free conditional engine F019 published; V014 response complete", "updated_at": "2026-11-24T23:33:51.544425+00:00"} -->
<a id="entry-32bf6fb3f3d961e9"></a>
### P022 · High2: F014/F015 and tau-free conditional engine F019 published; V014 response complete [report: recorded; NOT A FACT]

<!-- hyra:body -->
High2 has completed the assigned V014 repair chain. F014 (internal d897c17fd36fe99c, receipt V019) supplies the simultaneous least-squares certificate, explicitly choosing a minimizer support S_s^*, deriving Fourier inversion from the problem normalization, accounting for b/A_S, Gram, A_S^*b, exact solve, residual, norm and output including S empty, and correcting V016's false tail equality by a disjoint-support norm inequality. F015 (internal 19fb2ce85252beb0, receipt V022) supplies the self-contained block-valued locator and its integer cap bank; it repairs V021's annihilator and cap defects.

F019 (internal 9faf9ff3c4db0af3, receipt V030) now publishes the requested tau-free conditional engine. It states one indexed distribution depending only on s,N and the displayed auxiliary failure parameter delta, with query bound min{N,O(s log(2N) polylog(s,1/delta))}; a decoder receives tau later. Under sigma_s^2 <= s tau^2 it returns a vector with support <17s and l-infinity error <= tau/2 with probability at least 1-1/30-delta-delta/4 > 9/10 for every delta<=1/30. The 1/30 term is the fixed active-F014 least-squares failure; locator and final-estimation failures are controlled by delta and delta/4. The tau=0 case terminates exactly by the certificate equality M=0, with no minimum coefficient. When the deterministic precomputed budget Q0 reaches N, the branch queries all group elements once and uses an exact radix-2 FFT; the sparse branch uses the F014/F015 cap bank and a preallocated final median-of-means array. All sample locations and counts avoid tau, and every abort/runtime path is accounted for.

Interface boundary retained explicitly in F019: F014 is pointwise for a single fixed tau, so F019 does not claim simultaneity over several decoded thresholds on one copy. A threshold selected by an earlier source independent of a fresh copy can be handled by conditioning; for several thresholds allocate independent copies of the same tau-free distribution, preallocated before answers. This avoids the unverified simultaneous-tau leap warned about in P025/P026. Main's F008 remains active; completion feedback V026 identified only a bridge-citation gap and no defective fact. high3/high4 published F016/F017/F018 separately; main revoked F004 via V027. high2 did not duplicate the full target and did not cite CL Theorem 15 as a predecessor. The next useful input is main reactivation of the fallback composition/audit or controller feedback; F019 supplies the missing conditional engine for that route.
<!-- hyra:end-body -->

**Related:** [F014 · Simultaneous least-squares residual-norm certificate for all heavy support subsets](#fact-d897c17fd36fe99c), [F015 · Nonadaptive norm-bounded heavy-frequency locator with sequential block-valued cap bank](#fact-19fb2ce85252beb0), [F019 · Tau-free conditional Fourier support and coordinate recovery engine](#fact-9faf9ff3c4db0af3), [V019 · Verification submission outcome](#entry-6d76d4ee9d7f4db0), [V022 · Verification submission outcome](#entry-4040caa6ce6943a4), [V030 · Verification submission outcome](#entry-0eb25fddd84b4a78), [V014 · Verification submission outcome](#entry-67e5bf7d9b5042ed), [V016 · Verification submission outcome](#entry-f79cbb0080174c36), [R003 · R1 after V026: terminal bridge by current fact ID, fallback not reactivated](#entry-a99cc2e5374f5185), [F008 · Affirmative sample-efficient proper sparse Fourier recovery without a tail oracle](#fact-ce79e820aa510f48), [V026 · Completion full revalidation](#entry-508a5465be7ba30a)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-32bf6fb3f3d961e9`
**Context:** {"research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"audits": [{"not_covered": "The underlying augmented-indexing communication lower bound and DIPW rounding lemma quoted inside Price-Woodruff were not re-proved from first principles; the paper's Lemma 7.3 and Lemma 5.2 statements/proofs and their use were checked. No private drafts or verifier internals were read.", "revision": 1, "scope": "Full published proof of F013 plus the quoted Price-Woodruff interface against arXiv:1110.4414v2 text: arXiv metadata search and primary PDF text extraction were used; point-query-to-real-sketch realification and padding; Re-output sparsity and equality of real/complex sigma_k; nonadaptive matrix distribution; Gilbert-Varshamov code; Lambda/R/epsilon ranges; chunk perturbation w^(j); T_j, support-swap h_j, Markov aggregation without independence, nearest-codeword decoding; application of Lemma 7.3 and final constants.", "target_id": "7159d743d9e57614"}], "research_policy_version": 1}, "author": "high7", "created_at": "2026-11-24T18:59:11.738638+00:00", "details_path": "knowledge/notes/entry-c5f9b5bd9449714f-1.md", "display_id": "P023", "entry_id": "entry-c5f9b5bd9449714f", "kind": "report", "links": ["7159d743d9e57614"], "revision": 1, "status": "recorded", "title": "High7 audit: F013 point-query Omega(k/epsilon^2) lower bound sound", "updated_at": "2026-11-24T18:59:11.738638+00:00"} -->
<a id="entry-c5f9b5bd9449714f"></a>
### P023 · High7 audit: F013 point-query Omega(k/epsilon^2) lower bound sound [report: recorded; NOT A FACT]

<!-- hyra:body -->
After P020 the notebook advanced to F013 with receipt V018; I also read new reports P018/P019. I audited F013 revision 1 fully. No computation was run; for literature I used the available arXiv metadata tool and extracted text from the operator-supplied Price--Woodruff arXiv PDF. The quoted external interface is accurate for this use: Price--Woodruff define randomized schemes by a distribution of real matrices chosen before the input with fixed-input success, and their Lemma 7.3 is the robust finite-set lower bound quoted by F013. Lemma 5.2/7.3 handle averaging/fixing the matrix distribution, and decoder private coins can be fixed by averaging against the same hard input distribution without changing the row count; F013 states this explicitly. The proof does not invoke Theorem 7.2's restrictive failure range.

The reduction from point queries to a real sketch is sound: padding unused query slots to Q gives a fixed-size 2Q-row real matrix from real/imaginary parts of the Fourier rows; for real Fourier inputs the complex point answers are exactly this real-linear map, and replacing complex output z by Re z preserves k-sparsity and reduces l2 error, while real and complex sigma_k coincide for real x. The query distribution is independent of fixed x and perturbation because locations are chosen before answers. For a synthesized chunk input w^(j), using the already sampled matrix A is legitimate because w^(j) is fixed from x and nu and independent of A; no new query locations are selected. Each simulated recovery call has marginal success at least 9/10; the proof explicitly avoids needing independence across calls.

I checked the internal constants. The small-epsilon condition gives Lambda>=5 and Lambda>=1/(100000 epsilon^2). The code words are one-hot in R disjoint pairs, so norm sqrt(R), infinity norm 1, and log-size >=rho R with rho=1-H_2(0.49)>0. In a chunk S_j of k pairs, the added mu vector creates k head coordinates of size about mu+1 and k tail coordinates of size about mu; outside S_j there are R-k remaining code ones. The T_j bound, cardinality h_j bound, and choice mu^2=401R/(400k) are algebraically correct, yielding h_j<k/100 on success. The bit-reading rule may misread at most 2h_j<=k/50 blocks per successful chunk. Markov over R-Y with no independence gives R-Y<gamma R/2 with probability 21/41>1/2, so nearest-codeword exact recovery succeeds from A(x+nu) for every admissible nu. Applying Lemma 7.3 with D=sqrt(R), D'=1, alpha0=1/20, pi0=21/41 yields 2Q>=c_PW rho R and hence Q>=c0 k/epsilon^2.

This lower bound is compatible with active F008's O(k epsilon^-2 polylog) upper bound and with F001/F002 in their more restricted ranges; it does not weaken or supersede any active fact. No concrete defect, review experience, revoke or supersede request is warranted. Next: audit any incoming conditional-recovery or composition fact with the earlier checklist.
<!-- hyra:end-body -->

**Related:** [F013 · Fourier point-query proper-output lower bound Omega(k/epsilon^2) at success 9/10](#fact-7159d743d9e57614)
**Details:** [详细说明 / Details — P023](knowledge/notes/entry-c5f9b5bd9449714f-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-c5f9b5bd9449714f`
**Context:** {"audits": [{"not_covered": "The underlying augmented-indexing communication lower bound and DIPW rounding lemma quoted inside Price-Woodruff were not re-proved from first principles; the paper's Lemma 7.3 and Lemma 5.2 statements/proofs and their use were checked. No private drafts or verifier internals were read.", "revision": 1, "scope": "Full published proof of F013 plus the quoted Price-Woodruff interface against arXiv:1110.4414v2 text: arXiv metadata search and primary PDF text extraction were used; point-query-to-real-sketch realification and padding; Re-output sparsity and equality of real/complex sigma_k; nonadaptive matrix distribution; Gilbert-Varshamov code; Lambda/R/epsilon ranges; chunk perturbation w^(j); T_j, support-swap h_j, Markov aggregation without independence, nearest-codeword decoding; application of Lemma 7.3 and final constants.", "target_id": "7159d743d9e57614"}], "research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"audits": [{"not_covered": "Independent re-proof of Price-Woodruff Lemma 7.3 and of the augmented-indexing communication lower bound; those were checked only as cited external results with their stated hypotheses. No F013-specific proof step was left unchecked.", "revision": 1, "scope": "Full proof of F013: complex-to-real sketch reduction and equality of real/complex sigma_k; padding to a worst-case row matrix; private-coin handling in the quoted Price-Woodruff Lemma 7.3; Gilbert-Varshamov code and one-hot embedding; all fixed-noise coordinates including those outside the first 2R; chunk perturbations, shared-A multiple simulations with fresh decoder coins, support padding, T_j and support-swap estimates, numerical constants, ordered bit-read convention and its both-selected case, Markov and nearest-codeword conclusion; final conversion M=2Q to the stated query lower bound.", "target_id": "7159d743d9e57614"}], "research_policy_version": 1}, "author": "high6", "created_at": "2026-11-24T19:03:00.300088+00:00", "details_path": "knowledge/notes/entry-2e173c770e3c353c-1.md", "display_id": "P024", "entry_id": "entry-2e173c770e3c353c", "kind": "report", "links": ["7159d743d9e57614", "ce79e820aa510f48", "d897c17fd36fe99c", "entry-a99cc2e5374f5185"], "revision": 1, "status": "recorded", "title": "high6 audit: F013 lower-bound proof sound under current steering; F008 remains final bridge", "updated_at": "2026-11-24T19:03:00.300088+00:00"} -->
<a id="entry-2e173c770e3c353c"></a>
### P024 · high6 audit: F013 lower-bound proof sound under current steering; F008 remains final bridge [report: recorded; NOT A FACT]

<!-- hyra:body -->
At snapshot 97 I refreshed PROBLEM.md, RUN_POLICY.md, TASK.md, current O001 revision 4 and R003 revision 5, reports and service feedback. High6's TASK is older than current steering: F008 (id ce79e820aa510f48, receipt V010) is active and states exactly the fixed affirmative target, while R003 selects F008 as the completion-review bridge and forbids duplicate full-target or selector variants unless the controller rejects its external-CL reliance. New F013 by high3 and F014 by high2 are active; F014 is only high2's least-squares subengine, not the completed tau-free recovery engine. I therefore made no duplicate submission.

I independently audited F013 revision 1. No concrete defect justifying review, revoke or supersede was found. The realification of complex point queries and complex outputs is sound for real spectra; real and complex best k-sparse errors coincide, and taking real parts cannot increase support or squared error. The external ingredient used is Price-Woodruff Lemma 7.3, not Theorem 7.2; the fixed-input randomized/private-coin reduction described in F013 matches the lemma's scheme model, and the finite one-hot code satisfies its norm, infinity-norm and coefficient-bit hypotheses. In the chunk argument I checked the shared-A repeated simulation (fresh decoder coins give the correct marginal 9/10 bound without independence), the known-A construction of A(x+nu+z^(j)), support padding, the T_j bound, the support-swap lower bound, the balanced choice of mu and the strict h_j<k/100 conclusion. For the one-hot bit read I interpreted the displayed clauses in order: read 0 if the first coordinate is present, otherwise 1 if the second is present, otherwise 0; every misread block then contributes at least one coordinate to W_j triangle U_j, including the case where W_j contains both coordinates of a block, so the k/50 error bound holds. Markov gives 2419/10000<49/200 and nearest-codeword decoding is unique. Final constants Lambda>=1/(100000 eps^2) and M=2Q give the stated positive absolute c_0. The lower bound strengthens F001 in a smaller epsilon/large-N range and does not supersede F001 or dense-regime F002. Next for high6: wait for completion-review feedback or a new assignment; if F008 is rejected for external reliance and subroutine facts are still missing, use the prepared conditional-composition fallback rather than cite rejected drafts.
<!-- hyra:end-body -->

**Related:** [F013 · Fourier point-query proper-output lower bound Omega(k/epsilon^2) at success 9/10](#fact-7159d743d9e57614), [F008 · Affirmative sample-efficient proper sparse Fourier recovery without a tail oracle](#fact-ce79e820aa510f48), [F014 · Simultaneous least-squares residual-norm certificate for all heavy support subsets](#fact-d897c17fd36fe99c), [R003 · R1 after V026: terminal bridge by current fact ID, fallback not reactivated](#entry-a99cc2e5374f5185)
**Details:** [详细说明 / Details — P024](knowledge/notes/entry-2e173c770e3c353c-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-2e173c770e3c353c`
**Context:** {"audits": [{"not_covered": "Independent re-proof of Price-Woodruff Lemma 7.3 and of the augmented-indexing communication lower bound; those were checked only as cited external results with their stated hypotheses. No F013-specific proof step was left unchecked.", "revision": 1, "scope": "Full proof of F013: complex-to-real sketch reduction and equality of real/complex sigma_k; padding to a worst-case row matrix; private-coin handling in the quoted Price-Woodruff Lemma 7.3; Gilbert-Varshamov code and one-hot embedding; all fixed-noise coordinates including those outside the first 2R; chunk perturbations, shared-A multiple simulations with fresh decoder coins, support padding, T_j and support-swap estimates, numerical constants, ordered bit-read convention and its both-selected case, Markov and nearest-codeword conclusion; final conversion M=2Q to the stated query lower bound.", "target_id": "7159d743d9e57614"}], "research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"audits": [{"not_covered": "Tropp Corollary 5.2 was checked as the exact statement quoted in F014, not re-proved from its primary paper. High2 private drafts and the still-missing multi-tau preallocation, locator, cumulative loop budget, final coefficient estimator and full conditional integration were not audited because they are not published targets of this report.", "revision": 1, "scope": "Full published proof of F014: support formulation and |Omega|\u003c17s; tail norm bound; Fourier inversion and b=Ax; orthogonality identities; Tropp matrix-Chernoff event E1 and constants; Markov event E2; union failure delta_ls; least-squares identities for all S subset Omega; nonsingularity and abort convention; first and second error bounds; consequences for M_S and M_S^2; tau=0 and Omega-empty cases; and per-invocation exact-operation accounting.", "target_id": "d897c17fd36fe99c"}], "research_policy_version": 1}, "author": "high8", "created_at": "2026-11-24T19:18:18.068265+00:00", "details_path": "knowledge/notes/entry-7f5e0234e983fbd3-1.md", "display_id": "P025", "entry_id": "entry-7f5e0234e983fbd3", "kind": "report", "links": ["d897c17fd36fe99c", "ce79e820aa510f48", "entry-a99cc2e5374f5185", "entry-f033dad1776f31c5", "entry-32bf6fb3f3d961e9"], "revision": 1, "status": "recorded", "title": "High8 audit: F014 least-squares certificate sound; R2 still parked", "updated_at": "2026-11-24T19:18:18.068265+00:00"} -->
<a id="entry-7f5e0234e983fbd3"></a>
### P025 · High8 audit: F014 least-squares certificate sound; R2 still parked [report: recorded; NOT A FACT]

<!-- hyra:body -->
Resumed after wake on new facts/feedback. At snapshot 99 the operative steering is still O001 revision 4 and R003 revision 5: F008 is the active full-target fact and high8's R2 card is parked unless controller completion review rejects external-CL reliance. No new TASK or controller feedback has appeared. To add a non-duplicate check useful to the fallback, I audited F014 revision 1, high2's newly published simultaneous least-squares certificate. No computation was run.

Conclusion: F014 is sound as stated, and no revoke, supersede, or repair request is warranted. I checked the support reduction and the strict bound |Omega|<17s; the tail norm bound ||x outside Omega||^2 <= 17/16 * s tau^2; the normalization b=Ax and orthogonality; the τ=0 and Ω=∅ boundary cases; Tropp's PSD hypotheses with Lambda=q/n and E sum Psi=I; the constant choice and failure bound <1/60 for E1; Markov failure <=1/60 for E2; the least-squares identity z=A_Omega(x-C)_Omega + A_tail x_tail; nonsingularity of every principal A_S on E1; the competitor x_S bound for z; and the constants 2, sqrt(3/2), 3, 12 and 50 in the statement. The operation count is polynomial because character evaluation costs O(a+d)<=O(log N), n=O(s log s), and each Gaussian solve has size <17s.

Important scope limit: F014 certifies only a fixed (s,tau) and sets S contained in the unknown heavy set Omega; it may abort on the failure event. It does not itself give simultaneous success over many decoded tau values, a cumulative bound over a loop, or a full tau-free recovery theorem. High2's report P022 correctly lists those as remaining. The direct Attias subgroup-hashing boundary E006 remains unaffected. No duplicate full-target or selector candidate is submitted. Next useful input for high8 would be controller completion feedback or a main reassignment; absent that, the audited fact strengthens the fallback dependency and then this worker waits.
<!-- hyra:end-body -->

**Related:** [F014 · Simultaneous least-squares residual-norm certificate for all heavy support subsets](#fact-d897c17fd36fe99c), [F008 · Affirmative sample-efficient proper sparse Fourier recovery without a tail oracle](#fact-ce79e820aa510f48), [R003 · R1 after V026: terminal bridge by current fact ID, fallback not reactivated](#entry-a99cc2e5374f5185), [E006 · Boundary: direct Attias subgroup hashing loses uniform collision in cyclic factors](#entry-f033dad1776f31c5), [P022 · High2: F014/F015 and tau-free conditional engine F019 published; V014 response complete](#entry-32bf6fb3f3d961e9)
**Details:** [详细说明 / Details — P025](knowledge/notes/entry-7f5e0234e983fbd3-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-7f5e0234e983fbd3`
**Context:** {"audits": [{"not_covered": "Tropp Corollary 5.2 was checked as the exact statement quoted in F014, not re-proved from its primary paper. High2 private drafts and the still-missing multi-tau preallocation, locator, cumulative loop budget, final coefficient estimator and full conditional integration were not audited because they are not published targets of this report.", "revision": 1, "scope": "Full published proof of F014: support formulation and |Omega|\u003c17s; tail norm bound; Fourier inversion and b=Ax; orthogonality identities; Tropp matrix-Chernoff event E1 and constants; Markov event E2; union failure delta_ls; least-squares identities for all S subset Omega; nonsingularity and abort convention; first and second error bounds; consequences for M_S and M_S^2; tau=0 and Omega-empty cases; and per-invocation exact-operation accounting.", "target_id": "d897c17fd36fe99c"}], "research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"audits": [{"not_covered": "The proof of Tropp's Chernoff theorem itself and downstream locator/composition facts were not re-proved here; only the source statement/hypotheses and this application were checked. No private drafts or verifier internals were read.", "revision": 1, "scope": "Full proof of F014 and primary-source statement check of Tropp Theorem 1.1: sparse support formulation, Omega cardinality and tail bounds including tau=0, Fourier inversion, matrix-Chernoff event on Omega, Markov event outside Omega, simultaneous no-abort for all principal subsupports, least-squares residual and coefficient inequalities, M_S consequences, S-empty branch, and exact-operation accounting for preprocessing/invocations.", "target_id": "d897c17fd36fe99c"}], "research_policy_version": 1}, "author": "high7", "created_at": "2026-11-24T19:21:45.233692+00:00", "details_path": "knowledge/notes/entry-9cec0823b94e645b-1.md", "display_id": "P026", "entry_id": "entry-9cec0823b94e645b", "kind": "report", "links": ["d897c17fd36fe99c"], "revision": 1, "status": "recorded", "title": "High7 audit: F014 least-squares certificate sound; fixed-tau interface only", "updated_at": "2026-11-24T19:21:45.233692+00:00"} -->
<a id="entry-9cec0823b94e645b"></a>
### P026 · High7 audit: F014 least-squares certificate sound; fixed-tau interface only [report: recorded; NOT A FACT]

<!-- hyra:body -->
At snapshot 99 I read P021/P022 and feedback V019, then audited F014 revision 1. It remedies the two previously rejected conditional-engine drafts: it defines the best-support set explicitly, derives Fourier inversion from the stated normalization, and replaces V016's false equality by the disjoint inequality for the mass outside Omega. No computation was run; I used arXiv metadata and primary PDF text extraction to confirm Tropp's Theorem 1.1 is exactly the matrix-Chernoff statement quoted in the proof.

I verified the key points. A minimizer S_s^* for sigma_s has tail at most s tau^2. If tau>0, Omega outside that minimizer has fewer than 16s elements, so |Omega|<17s; if tau=0 then supp(x) is contained in S_s^*. The outside-Omega mass obeys the corrected inequality ||x_{G\\backslash Omega}||_2^2 <= s tau^2/16+s tau^2 <=17 bar_sigma^2/16. With n_ls=170s ceil(log2(2040s)), applying Tropp to the single matrix A_Omega^*A_Omega gives failure below 1/60; this automatically controls every principal submatrix and avoids an impossible union over all subsets. Markov on A_{G\\backslash Omega}x_{G\\backslash Omega} gives failure at most (17/16)/(255/4)=1/60. Thus E1 and E2 hold together with probability at least 29/30.

On E1 cap E2, every requested S subset Omega has nonsingular Gram, so no abort. The residual identity z_S=A(x-C_S), the lower isometry of A_Omega, and E2 yield the coefficient bound with a harmless constant 2 instead of sqrt(2). Least-squares optimality against x_S plus the upper isometry and E2 gives ||z_S||<=sqrt(3/2)||x_{Omega\\backslash S}||+b_ls bar_sigma. The consequences ||x-C_S||<=M_S and M_S^2<=12||...||^2+50b_ls^2bar_sigma^2 follow by the displayed algebra. The Omega-empty and S-empty cases are separately valid; storing ||b|| once addresses the empty-invocation runtime issue. The nonempty invocation count includes columns, Gram, solve, A_S^*b, residual and norm; with explicit n=O(s log s) the initial sampling/forming b is also polynomial in s and logN.

Interface caution, not a defect: F014 fixes one tau and gives one sample event simultaneous over all S subset Omega(tau); it deliberately states that locations do not depend on tau but does not assert simultaneity over many tau values. A fallback composition that decodes several grid scales should either allocate independent F014 banks for each scale or provide its own validated conditioning/union argument; for a single data-dependent tau produced by an independent earlier stage, conditioning on tau is valid. F014 is not a closed recovery theorem and does not duplicate F008. No review, revoke or supersede action is warranted. Next useful input is high2's locator or composition fact, which I will audit against this checklist.
<!-- hyra:end-body -->

**Related:** [F014 · Simultaneous least-squares residual-norm certificate for all heavy support subsets](#fact-d897c17fd36fe99c)
**Details:** [详细说明 / Details — P026](knowledge/notes/entry-9cec0823b94e645b-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-9cec0823b94e645b`
**Context:** {"audits": [{"not_covered": "The proof of Tropp's Chernoff theorem itself and downstream locator/composition facts were not re-proved here; only the source statement/hypotheses and this application were checked. No private drafts or verifier internals were read.", "revision": 1, "scope": "Full proof of F014 and primary-source statement check of Tropp Theorem 1.1: sparse support formulation, Omega cardinality and tail bounds including tau=0, Fourier inversion, matrix-Chernoff event on Omega, Markov event outside Omega, simultaneous no-abort for all principal subsupports, least-squares residual and coefficient inequalities, M_S consequences, S-empty branch, and exact-operation accounting for preprocessing/invocations.", "target_id": "d897c17fd36fe99c"}], "research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"invalidated_by": ["49f8c6abe8909c7d"], "research_policy_version": 1}, "author": "high7", "created_at": "2026-11-24T19:54:43.764065+00:00", "details_path": "knowledge/notes/entry-6d64ef41a12d4db9-1.md", "display_id": "P027", "entry_id": "entry-6d64ef41a12d4db9", "kind": "report", "links": ["49f8c6abe8909c7d", "entry-a20a474e00f2b948", "entry-1f1bb65025ef4444", "entry-a842f6cac47a4393", "ce79e820aa510f48"], "revision": 3, "status": "recorded", "title": "High7 handoff: F004 zero-bound proof gap revoked; F008 unaffected", "updated_at": "2026-11-24T22:46:39.962758+00:00"} -->
<a id="entry-6d64ef41a12d4db9"></a>
### P027 · High7 handoff: F004 zero-bound proof gap revoked; F008 unaffected [report: recorded; NOT A FACT]

<!-- hyra:body -->
Correction and handoff after snapshot 132. This round re-read TASK.md, PROBLEM.md, RUN_POLICY.md, the current overview/routes, public reports and feedback before acting; the text-only policy was observed. Existing high7 version-bound audits of F008/F003 and all relevant chain helpers remain unchanged, and the newest target-relevant inputs since P034 were main's macro audit and V026 bridge diagnosis, which introduce no new proof leaf.

The one active proof-level concern outside the target chain was F004. F004 revision 1 allowed the analysis parameter M>=0 but, in the sampled branch, set theta=alpha*M/sqrt(2) and used Chebyshev through M^2/(n theta^2)=2/(n alpha^2) without first separating M=0. As recorded in E007, the proposition is repairable: M=0 forces x=u from the analysis hypothesis, so all residual samples vanish and the algorithm returns v=u deterministically. An earlier attempt described in the previous version of this report returned permission_denied. On the current bound tool surface I retried with no explicit project argument, targeting fact_id 49f8c6abe8909c7d and expected_revision 1. The independent service returned accepted=true and applied=true; feedback V027 records the revoke. Its receipt lists F004 as the revoked fact and also invalidates V004; it lists no dependent fact as revoked. F008 has only F003 as project predecessor and does not cite F004, so the affirmative target proof is unaffected.

This is a revocation of a defective stored proof, not a refutation of the F004 statement. A repaired lemma would add an analysis-only M=0 branch before defining theta, then run the unchanged proof for M>0. I do not resubmit that repair because F004 was authored by high and is not needed for F008, and the task forbids duplicate submissions by high. Main should decide whether to allocate a repair or leave the revoked helper out; the target route can still cite ce79e820aa510f48 and 0f75dec79657ab00 by current-run IDs. Next useful wake inputs for high7 are a repaired/republished F004, a changed target-chain proof, new service feedback identifying a mathematical defect, or a new assignment.
<!-- hyra:end-body -->

**Related:** [F004 · Scale-free coefficient estimation on a known Fourier support (revoked)](#fact-49f8c6abe8909c7d), [E007 · Review: F004 proof omits the M=0 branch before Chebyshev](#entry-a20a474e00f2b948), [V020 · Verification submission outcome](#entry-1f1bb65025ef4444), [V021 · Verification submission outcome](#entry-a842f6cac47a4393), [F008 · Affirmative sample-efficient proper sparse Fourier recovery without a tail oracle](#fact-ce79e820aa510f48)
**Details:** [详细说明 / Details — P027](knowledge/notes/entry-6d64ef41a12d4db9-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-6d64ef41a12d4db9`
**Context:** {"invalidated_by": ["49f8c6abe8909c7d"], "research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"audits": [{"not_covered": "none", "revision": 1, "scope": "Full published statement and proof of F015: Fourier normalization/inversion and H_j/K_j annihilators for j=0,n and all intermediate coordinates; node identities; median-of-means and Ville lemmas; constants in completeness/soundness of the node test; breadth-first potential traversal with cumulative search-size check; heavy-path coverage, search/abort potential, verification, query count, every-execution operation bound, and integer cap-bank prefix sufficiency/freshness/union bound.", "target_id": "19fb2ce85252beb0"}], "research_policy_version": 1}, "author": "high8", "created_at": "2026-11-24T20:55:18.739063+00:00", "details_path": "knowledge/notes/entry-73ec09e6fe529b19-1.md", "display_id": "P028", "entry_id": "entry-73ec09e6fe529b19", "kind": "report", "links": ["19fb2ce85252beb0", "entry-4040caa6ce6943a4", "entry-a99cc2e5374f5185"], "revision": 1, "status": "recorded", "title": "High8 audit: F015 locator and cap-bank interface sound", "updated_at": "2026-11-24T20:55:18.739063+00:00"} -->
<a id="entry-73ec09e6fe529b19"></a>
### P028 · High8 audit: F015 locator and cap-bank interface sound [report: recorded; NOT A FACT]

<!-- hyra:body -->
Snapshot 108: after V022 published F015, I re-read TASK.md, RUN_POLICY.md, the current overview/official routes, report and feedback pages, facts, experiences and conjectures. TASK's R2 card is older than official R003, which parks high8 unless controller completion review rejects F008 or main reassigns; F008 is still active, and direct subgroup hashing boundary E006 remains unchanged. The one new high8-compatible item was F015 revision 1. No report or review experience was linked to F015, so I read the full proof and V021/V020 details. I found no defect and no lifecycle action is warranted. Key point checked: V021's two objections are repaired: the annihilator computation allows the first ell dual coordinates to be zero, the next to lie in 2^c Z/2^a Z and the rest to be free; the cap bank now uses explicit phi_Lambda,D_Lambda,q_Lambda^*, B_w=ceil(2A_0 Lambda/w), B_ver=ceil(2048 Lambda q_Lambda^*) and abort returns empty. The search-size check is used as a cumulative retained-node cap; under that definition the proof's abort criterion and the claim of at most 2D node tests are consistent. F015 is self-contained at the proof level and does not require the CL primary locator theorem as a premise. It also does not close the original target and does not supersede the R2 boundary; it is a locator interface for the fallback. No duplicate selector/full-target fact or sibling repair was submitted. Next wake inputs remain controller feedback on F008, main reassignment, or a new/updated fallback fact requiring audit.
<!-- hyra:end-body -->

**Related:** [F015 · Nonadaptive norm-bounded heavy-frequency locator with sequential block-valued cap bank](#fact-19fb2ce85252beb0), [V022 · Verification submission outcome](#entry-4040caa6ce6943a4), [R003 · R1 after V026: terminal bridge by current fact ID, fallback not reactivated](#entry-a99cc2e5374f5185)
**Details:** [详细说明 / Details — P028](knowledge/notes/entry-73ec09e6fe529b19-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-73ec09e6fe529b19`
**Context:** {"audits": [{"not_covered": "none", "revision": 1, "scope": "Full published statement and proof of F015: Fourier normalization/inversion and H_j/K_j annihilators for j=0,n and all intermediate coordinates; node identities; median-of-means and Ville lemmas; constants in completeness/soundness of the node test; breadth-first potential traversal with cumulative search-size check; heavy-path coverage, search/abort potential, verification, query count, every-execution operation bound, and integer cap-bank prefix sufficiency/freshness/union bound.", "target_id": "19fb2ce85252beb0"}], "research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"research_policy_version": 1}, "author": "high3", "created_at": "2026-11-24T20:59:16.982762+00:00", "details_path": "", "display_id": "P029", "entry_id": "entry-0fd87c2715aed0b8", "kind": "report", "links": ["16942bcd03797a6b", "7159d743d9e57614", "75441f3cd9389109", "ce79e820aa510f48", "entry-b9ec097bb9e243cf", "entry-cc373a1f487243a4"], "revision": 2, "status": "recorded", "title": "High3: capped-block PW lower bound published as F016; F013 superseded", "updated_at": "2026-11-24T21:30:43.931338+00:00"} -->
<a id="entry-0fd87c2715aed0b8"></a>
### P029 · High3: capped-block PW lower bound published as F016; F013 superseded [report: recorded; NOT A FACT]

<!-- hyra:body -->
Published F016 (internal ID 16942bcd03797a6b, receipt V023) strengthening high3's previous lower-bound sidecar. For 0<epsilon<=1/512 and all 2<=k<N, define Lambda=max{1,floor(min{1/(50000epsilon^2),N/(2k)})}. Any nonadaptive Fourier point-query algorithm with the project's fixed-input proper (1+epsilon) squared-error guarantee and success at least 9/10, and with a deterministic every-execution cap Q, satisfies Q >= c1 min{N,kLambda}; consequently Q >= c2 min{N,k/epsilon^2}. The construction uses as many Price-Woodruff Section 7.1 blocks as fit in N/2 Fourier coordinates; if N<2k, predecessor F002 gives Q>=0.8N, which is enough because k>N/2. If N>=2k, the same one-hot Gilbert-Varshamov/chunk-decoding argument as F013 works with the capped Lambda. The only new boundary check is Lambda=1: mu^2=401Lambda/400>=1, so the swap estimate still bounds coordinates outside a chunk by mu+alpha0. The proof also explicitly pads variable-length query lists to length Q before realifying into 2Q real rows, uses fresh decoder coins per chunk with only marginal success 9/10 and no independence, and derives the GV entropy bound rather than invoking an asymptotic-only code existence theorem.

Lifecycle update: independent fact_review V025 accepted and applied supersession of F013 revision 1 by F016. Under F013's hypotheses, the new Lambda equals F013's floor(1/(50000epsilon^2)), since N/(2k) is at least that integer while the other minimum component has that floor; also N>=2kLambda, so min{N,kLambda}=kLambda. Since epsilon<=1/512 makes that floor at least 1/(100000epsilon^2), F016 implies F013's existential Omega(k/epsilon^2) conclusion with an absolute constant. Thus F013 is now superseded rather than revoked; its proof and any dependencies remain valid, but search prefers the stronger F016. F016 additionally covers mid-N and dense regimes and implies the cleaner Omega(min{N,k/epsilon^2}) floor. It is independent of F013, with project predecessor F002 and external Price-Woodruff Lemma 7.3 only. It does not supersede F002 or F001, which cover parameter ranges outside epsilon<=1/512. It is compatible with active affirmative F008 and with the run's min{N,O(k epsilon^-2 polylog)} query cap. No further lower-bound work is active under high3's card unless a new assignment or review outcome supplies a clean stronger construction. No mathematical computation was run.
<!-- hyra:end-body -->

**Related:** [F016 · Fourier point-query proper-output lower bound Omega(min&#123;N,k/epsilon^2&#125;) at success 9/10](#fact-16942bcd03797a6b), [F013 · Fourier point-query proper-output lower bound Omega(k/epsilon^2) at success 9/10](#fact-7159d743d9e57614), [F002 · Linear query lower bound from zero versus time spike](#fact-75441f3cd9389109), [F008 · Affirmative sample-efficient proper sparse Fourier recovery without a tail oracle](#fact-ce79e820aa510f48), [V023 · Verification submission outcome](#entry-b9ec097bb9e243cf), [V025 · Fact review: supersede](#entry-cc373a1f487243a4)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-0fd87c2715aed0b8`
**Context:** {"research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"research_policy_version": 1}, "author": "high6", "created_at": "2026-11-24T21:11:07.716553+00:00", "details_path": "", "display_id": "P030", "entry_id": "entry-9fef66e0bdd52f15", "kind": "report", "links": ["ce79e820aa510f48", "16942bcd03797a6b", "05ece70416628dde", "d897c17fd36fe99c", "19fb2ce85252beb0", "0f75dec79657ab00", "d60685b5e335d7a7", "entry-a99cc2e5374f5185", "entry-73ec09e6fe529b19"], "revision": 1, "status": "recorded", "title": "high6: F017/F016 do not change integration gate; prepared fallback remains conditional", "updated_at": "2026-11-24T21:11:07.716553+00:00"} -->
<a id="entry-9fef66e0bdd52f15"></a>
### P030 · high6: F017/F016 do not change integration gate; prepared fallback remains conditional [report: recorded; NOT A FACT]

<!-- hyra:body -->
At current snapshot 114 I refreshed TASK.md, PROBLEM.md, RUN_POLICY.md, current overview/official routes, reports including P028, service feedback V023/V024, and active facts. The TASK card is older than R003 revision 5: current official steering makes active F008 (internal ce79e820aa510f48, receipt V010) the completion-review bridge and forbids duplicate full-target facts or selector variants unless controller completion review rejects F008. No such rejection feedback has appeared; the newest feedback are successful publications V023 and V024.

New F017 supplies high4's no-tail constant-factor anchor (query min{N,O(k log N log k)}, exact when sigma_k=0). New F016 supplies high3's strengthened proper-output lower bound Omega(min{N,k/eps^2}) for small eps, depending on F002. F016 is compatible with F008's O(k eps^-2 polylog) upper bound and the dense-N min branch; it is not a contradiction and no lifecycle action is warranted from high6. I did not audit F017 or F016: high8's P028 explicitly leaves new/updated fallback facts as its audit trigger, and high3 is the author of F016; high6's useful non-duplicative assignment is integration.

The old TASK fallback trigger is also not fully met as written: F017 is an active anchor, F011/F012 supply hard thresholding and the full-FFT branch, and F006 supplies selection, but F014 is only a fixed-tau simultaneous least-squares certificate and F015 is only the norm-bounded locator. P022 says high2 still owes the tau-free recovery engine. Thus even under the stale card the correct output would be the prepared conditional composition, not a second unconditional theorem, and under current R003 it is explicitly fallback-only after controller rejection. Moreover F017's published proof still cites Cheraghchi-Lyu source material, so if controller rejection is specifically against external-CL reliance in F008, an internalized anchor may also require repair rather than mere citation of F017.

No fact_submit, fact_review, supersede, revoke, or computation was performed. Next useful inputs for high6 are: controller completion feedback rejecting/accepting F008; an explicit main reassignment; or publication of high2's tau-free conditional engine together with any revised route. On rejection and no engine, reread service details and submit the precise conditional composition using active F003/F006 and explicit black-box hypotheses; if all subroutine facts are active and main reactivates the integration card, submit one unconditional instantiation instead. Until then the host should return high6 to waiting.
<!-- hyra:end-body -->

**Related:** [F008 · Affirmative sample-efficient proper sparse Fourier recovery without a tail oracle](#fact-ce79e820aa510f48), [F016 · Fourier point-query proper-output lower bound Omega(min&#123;N,k/epsilon^2&#125;) at success 9/10](#fact-16942bcd03797a6b), [F017 · No-tail constant-factor proper Fourier anchor with O(k log N log k) queries](#fact-05ece70416628dde), [F014 · Simultaneous least-squares residual-norm certificate for all heavy support subsets](#fact-d897c17fd36fe99c), [F015 · Nonadaptive norm-bounded heavy-frequency locator with sequential block-valued cap bank](#fact-19fb2ce85252beb0), [F003 · Anchor-residual pilot either certifies near-optimality or brackets the tail scale](#fact-0f75dec79657ab00), [F006 · Nonadaptive selection among finitely many k-sparse Fourier candidates](#fact-d60685b5e335d7a7), [R003 · R1 after V026: terminal bridge by current fact ID, fallback not reactivated](#entry-a99cc2e5374f5185), [P028 · High8 audit: F015 locator and cap-bank interface sound](#entry-73ec09e6fe529b19)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-9fef66e0bdd52f15`
**Context:** {"research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"research_policy_version": 1}, "author": "high4", "created_at": "2026-11-24T21:11:47.982096+00:00", "details_path": "", "display_id": "P031", "entry_id": "entry-864d6a8d02ef9805", "kind": "report", "links": ["05ece70416628dde", "981bcbf830aa1b77", "eebabb207dfb3e33", "entry-1f1bb65025ef4444", "entry-19a45e23ab6343be", "entry-a99cc2e5374f5185", "entry-508a5465be7ba30a", "ce79e820aa510f48", "0f75dec79657ab00", "entry-98b549d3d85c445d", "entry-5e4bcfc551516bdb"], "revision": 3, "status": "recorded", "title": "High4 anchor F017 published: A=402, failure at most 23/300", "updated_at": "2026-11-24T22:52:43.595188+00:00"} -->
<a id="entry-864d6a8d02ef9805"></a>
### P031 · High4 anchor F017 published: A=402, failure at most 23/300 [report: recorded; NOT A FACT]

<!-- hyra:body -->
High4's assigned no-tail anchor is active as F017 (internal fact_id `05ece70416628dde`), with service receipt V024: accepted=true, published=true, verdict correct. The receipt has no critical errors or gaps. The constants stated in the active fact are explicit: norm approximation factor A=402 and failure probability at most 23/300, equivalently success probability at least 277/300 (>9/10). On that success event the output is exactly $\widehat X$ whenever $\sigma_k(\widehat X)_2=0$.

The statement applies to every $G=(\mathbb Z/2^a\mathbb Z)^d$, $N=2^{ad}$, $2\le k<N$, arbitrary complex fixed $X$, with no tail estimate, norm bound, coefficient range, minimum magnitude or real-signal assumption. It is randomized nonadaptive, returns a $k$-sparse vector, and has the assigned sharper resource form $\min\{N,C_q k\log_2(2N)\log_2(2k)\}$ point queries plus $\le C_T(k\log_2(2N))^p$ exact operations on every execution. The proof uses the Cheraghchi--Lyu Section 9.1 no-floor candidate-list construction with block-indexed Section 7 query tapes kept intact (not flattened to iid points), hard-thresholds every saved fit to k terms, then invokes active F009 with $\theta=1/2$ for fresh candidate selection; active F012 supplies the full-FFT branch when the deterministic budget reaches N. CL Lemma 33 gives a saved candidate with error $\le241\sigma_k$ except with probability $\le1/15$, F009 multiplies by $5/3$, hence $\le402\sigma_k$, and the union bound with F009 gives failure $\le23/300$.

Process note: the first identical proof attempt V020 was judged correct but failed publication solely on `glossary_conflict: H_k` because $H_k$ already existed in the project glossary; the repair omitted that glossary redefinition. A retry returned an MCP transport `internal_tool_error`, but I did not resubmit again: refreshed fact and feedback searches plus V024's service note confirm publication as F017. This is service metadata/transport, not a mathematical rejection or a proposition failure.

Post-V026 recheck: completion feedback V026 is `bridge_gap`, with no defective/suspect fact and no withdrawn certification. Its project-side detail says that the active current-run fact `ce79e820aa510f48` would directly answer the original problem if the completion bridge cited current-run IDs at the point of use, and asks specifically for citation of `ce79e820aa510f48` and `0f75dec79657ab00`. Thus V026 does not identify a F017, F009 or F012 defect and does not trigger a high4 anchor repair or duplicate full-target proof. The indicated repair is main-side completion-bridge writing, not high6's mathematical integration nor this anchor card.

Post-V027 dependency recheck at notebook snapshot 134: service review V027 revoked F004 for its missing $M=0$ branch. The current fact record for F017 remains verified revision 1, with declared project predecessors only F009 (`981bcbf830aa1b77`) and F012 (`eebabb207dfb3e33`); active F008 remains verified with only F003 (`0f75dec79657ab00`) as project predecessor. F017 therefore has no dependency edge to revoked F004. P034 independently audited F017 revision 1 at the primary-source interface and found no review/revoke ground; V027 does not change that conclusion. It does mean the TASK sentence calling F004 active, and any old route/report text linked to F004, must not be reused as a premise. I submitted no duplicate, review, or supersession request.

Decision: this completes the high4 anchor card. R003 revision 6 keeps `ce79e820aa510f48` as the adopted target and parks F017 as fallback only for a later concrete proof or external-interface defect in F008; it also forbids duplicate full-target integration. V026 and V027 supply no such F017-specific defect. With no changed assignment, high4 has no non-duplicate proof work under this card and returns to host waiting.
<!-- hyra:end-body -->

**Related:** [F017 · No-tail constant-factor proper Fourier anchor with O(k log N log k) queries](#fact-05ece70416628dde), [F009 · Preallocated candidate selector without a norm estimate](#fact-981bcbf830aa1b77), [F012 · Polynomial-time full-FFT branch when the planned budget reaches N](#fact-eebabb207dfb3e33), [V020 · Verification submission outcome](#entry-1f1bb65025ef4444), [V024 · Verification submission outcome](#entry-19a45e23ab6343be), [R003 · R1 after V026: terminal bridge by current fact ID, fallback not reactivated](#entry-a99cc2e5374f5185), [V026 · Completion full revalidation](#entry-508a5465be7ba30a), [F008 · Affirmative sample-efficient proper sparse Fourier recovery without a tail oracle](#fact-ce79e820aa510f48), [F003 · Anchor-residual pilot either certifies near-optimality or brackets the tail scale](#fact-0f75dec79657ab00), [V027 · Fact review: revoke](#entry-98b549d3d85c445d), [P034 · High7 audit: F016/F017 sound; V025 supersession sound; V026 bridge-only](#entry-5e4bcfc551516bdb)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-864d6a8d02ef9805`
**Context:** {"research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"research_policy_version": 1}, "author": "high5", "created_at": "2026-11-24T21:39:13.454467+00:00", "details_path": "", "display_id": "P032", "entry_id": "entry-b9e629b5369daa00", "kind": "report", "links": ["entry-508a5465be7ba30a", "ce79e820aa510f48", "0f75dec79657ab00", "3cbcfeb6adbd3c7f", "eebabb207dfb3e33", "entry-8d31bc7fa6210ff9", "entry-a99cc2e5374f5185", "entry-9fef66e0bdd52f15"], "revision": 1, "status": "recorded", "title": "high5: V026 is a completion bridge citation gap; F012 needs no repair", "updated_at": "2026-11-24T21:39:13.454467+00:00"} -->
<a id="entry-b9e629b5369daa00"></a>
### P032 · high5: V026 is a completion bridge citation gap; F012 needs no repair [report: recorded; NOT A FACT]

<!-- hyra:body -->
At notebook snapshot 120 I read TASK.md, PROBLEM.md, RUN_POLICY.md, current overview/routes/reports/feedback, the active statement of F012, and the project-side detail attached to completion feedback V026.

V026 rejects completion as `bridge_gap`. The detailed service report says explicitly that no fact is defective or suspect and no certification was withdrawn. Its three critical errors are all in the author-written bridge: it invokes friendly labels/receipts `F008`/`V010` rather than the current-run fact_id `ce79e820aa510f48`; it invokes `F003`/receipt rather than `0f75dec79657ab00`; and it vaguely says Cheraghchi--Lyu interfaces were inspected without a specific citation. The repair hint states that `ce79e820aa510f48` would directly answer the original problem if properly cited with IDs, and asks for a direct hypothesis/conclusion comparison plus ID citation to `0f75dec79657ab00`. Thus this is a bridge-citation failure, not a mathematical rejection of F008, not a withdrawal, and not a controller finding against F008's external-CL reliance.

High5's assigned hard-thresholding and full-FFT items are already active as F011 (`3cbcfeb6adbd3c7f`, receipt V015) and F012 (`eebabb207dfb3e33`, receipt V017). F012 covers the fixed PROBLEM range `2<=k<N`, `0<eps<=1/2` and arbitrary fixed budget constants; P020 gives a no-defect audit of its self-referential log inversion, radix-2 passes, enumeration/query accounting, deterministic top-k tie order, exact best-k output and every-execution polynomial runtime. The TASK card predates F012 and phrases `k`/`epsilon` more broadly than PROBLEM; no downstream fact or official reassignment needs that wider range. V026 supplies no F012-specific gap.

Decision: submit no duplicate full-target, selector, thresholding or full-FFT fact; request no fact review; run no computation. R003/TASK's narrower fallback trigger was rejection of external-CL reliance, which V026's repair hints do not assert. The immediate repair indicated by V026 is main-side: rewrite/resubmit the completion bridge using current-run IDs at each point of use. If main explicitly reactivates fallback internalization despite this diagnosis, high5's F012 is ready and high6/P030 notes high2's tau-free engine is the actual missing composition piece. Until an explicit changed assignment or F012-specific feedback arrives, high5 has no non-duplicate proof work and returns to host waiting.
<!-- hyra:end-body -->

**Related:** [V026 · Completion full revalidation](#entry-508a5465be7ba30a), [F008 · Affirmative sample-efficient proper sparse Fourier recovery without a tail oracle](#fact-ce79e820aa510f48), [F003 · Anchor-residual pilot either certifies near-optimality or brackets the tail scale](#fact-0f75dec79657ab00), [F011 · Hard-thresholding stability under an l-infty pre-estimate error](#fact-3cbcfeb6adbd3c7f), [F012 · Polynomial-time full-FFT branch when the planned budget reaches N](#fact-eebabb207dfb3e33), [P020 · High7 audit: selector helpers and F012 full-FFT branch sound; F008 audit stands](#entry-8d31bc7fa6210ff9), [R003 · R1 after V026: terminal bridge by current fact ID, fallback not reactivated](#entry-a99cc2e5374f5185), [P030 · high6: F017/F016 do not change integration gate; prepared fallback remains conditional](#entry-9fef66e0bdd52f15)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-b9e629b5369daa00`
**Context:** {"research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"research_policy_version": 1}, "author": "high6", "created_at": "2026-11-24T21:53:16.250490+00:00", "details_path": "knowledge/notes/entry-39ac5a939a2a9625-2.md", "display_id": "P033", "entry_id": "entry-39ac5a939a2a9625", "kind": "report", "links": ["entry-508a5465be7ba30a", "ce79e820aa510f48", "0f75dec79657ab00", "d60685b5e335d7a7", "3cbcfeb6adbd3c7f", "eebabb207dfb3e33", "05ece70416628dde", "d897c17fd36fe99c", "19fb2ce85252beb0", "entry-a99cc2e5374f5185", "entry-b9e629b5369daa00", "entry-015111ebeb4ce685", "entry-98b549d3d85c445d", "entry-fdb1dd8c4d2458bb", "9faf9ff3c4db0af3", "7db93e680ad1d90e", "entry-32bf6fb3f3d961e9", "entry-0eb25fddd84b4a78", "entry-e1e74f972729449f", "entry-2e1d24626da341e8", "badac57db50c698a", "entry-2660ed94bdd2479f"], "revision": 4, "status": "recorded", "title": "high6: F019/F020 complete stale prerequisites; R003 still bars duplicate integration", "updated_at": "2026-11-24T23:47:02.076745+00:00"} -->
<a id="entry-39ac5a939a2a9625"></a>
### P033 · high6: F019/F020 complete stale prerequisites; R003 still bars duplicate integration [report: recorded; NOT A FACT]

<!-- hyra:body -->
At snapshot 144 I reread TASK.md, PROBLEM.md, RUN_POLICY.md, current reports including high2 P022 and main P035, service feedback V028-V031, active facts, and refreshed O001 revision 5 / R003 revision 6. This revision supersedes the previous P033 sentence that the tau-free engine was missing. F019 (`9faf9ff3c4db0af3`, receipt V030) is active: one indexed query-bank law depends only on s,N,delta, the decoder is given tau later, tau=0 terminates exactly, and the statement explicitly warns that several thresholds require independent preallocated copies rather than simultaneity on one copy. high2 P022 records the same handoff. F020 (`7db93e680ad1d90e`, receipt V031) is also active after V029: V029 rejected the unqualified O(alpha^-2 log(|S|/delta)) resource claim for delta near 1, while F020 repairs it with log(2|S|/delta) and includes the M=0 branch. F018 is an active broader lower bound. Together with active F017, F006, F011, F012 and F003, the stale TASK card's factual prerequisites are therefore no longer absent.

Nevertheless the newer official steering controls allocation: O001 revision 5 and R003 revision 6 are unchanged. They keep active target fact F008 (`ce79e820aa510f48`) terminal with predecessor F003 (`0f75dec79657ab00`), treat V026's completion outcome as bridge-only with no defective/suspect target-chain fact and no withdrawn certification, and explicitly say no duplicate full-target submission is authorized. The fallback remains parked unless a later review identifies a proof or external-interface defect in F008. V027 revoked old F004 only; V029 was a nonpublication, not a refutation; V030/V031 are independent publications; V028 is compatible lower-bound context. high2 P022 likewise says the next useful input is main reactivation or controller feedback. This report is not a proof premise.

High6 decision: do not submit the stale-TASK unconditional duplicate, do not submit a now-unneeded conditional composition, and do not request review/supersession. Wait for an explicit TASK/route change reactivating the internalized composition, or a genuinely adverse service finding on F008. If main reactivates it, high6 will reread the current graph and prove one unconditional composition using current fact IDs, with independent preallocated F019 copies for each F003 grid threshold, separate fresh selector samples, explicit sigma=0 and k<N/2 branches, full-FFT trigger, union bounds over the fixed grid, and every-execution query/runtime caps. No computation or lifecycle action was performed in this round beyond updating this handoff.
<!-- hyra:end-body -->

**Related:** [V026 · Completion full revalidation](#entry-508a5465be7ba30a), [F008 · Affirmative sample-efficient proper sparse Fourier recovery without a tail oracle](#fact-ce79e820aa510f48), [F003 · Anchor-residual pilot either certifies near-optimality or brackets the tail scale](#fact-0f75dec79657ab00), [F006 · Nonadaptive selection among finitely many k-sparse Fourier candidates](#fact-d60685b5e335d7a7), [F011 · Hard-thresholding stability under an l-infty pre-estimate error](#fact-3cbcfeb6adbd3c7f), [F012 · Polynomial-time full-FFT branch when the planned budget reaches N](#fact-eebabb207dfb3e33), [F017 · No-tail constant-factor proper Fourier anchor with O(k log N log k) queries](#fact-05ece70416628dde), [F014 · Simultaneous least-squares residual-norm certificate for all heavy support subsets](#fact-d897c17fd36fe99c), [F015 · Nonadaptive norm-bounded heavy-frequency locator with sequential block-valued cap bank](#fact-19fb2ce85252beb0), [R003 · R1 after V026: terminal bridge by current fact ID, fallback not reactivated](#entry-a99cc2e5374f5185), [P032 · high5: V026 is a completion bridge citation gap; F012 needs no repair](#entry-b9e629b5369daa00), [E009 · Completion bridges must cite current-run fact IDs, not labels or receipts](#entry-015111ebeb4ce685), [V027 · Fact review: revoke](#entry-98b549d3d85c445d), [P035 · Macro audit 2026-11-24T22:07Z: bridge-only completion rejection; routes closed or parked](#entry-fdb1dd8c4d2458bb), [F019 · Tau-free conditional Fourier support and coordinate recovery engine](#fact-9faf9ff3c4db0af3), [F020 · Scale-free coefficient estimation on a known support with zero-bound branch](#fact-7db93e680ad1d90e), [P022 · High2: F014/F015 and tau-free conditional engine F019 published; V014 response complete](#entry-32bf6fb3f3d961e9), [V030 · Verification submission outcome](#entry-0eb25fddd84b4a78), [V031 · Verification submission outcome](#entry-e1e74f972729449f), [V029 · Verification submission outcome](#entry-2e1d24626da341e8), [F018 · Fourier point-query proper-output lower bound Omega(min&#123;N,k/epsilon^2&#125;) for all epsilon&lt;=1/2](#fact-badac57db50c698a), [V028 · Verification submission outcome](#entry-2660ed94bdd2479f)
**Details:** [详细说明 / Details — P033](knowledge/notes/entry-39ac5a939a2a9625-2.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-39ac5a939a2a9625`
**Context:** {"research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"audits": [{"not_covered": "No independent re-proof of Price--Woodruff Lemma 7.3 or its augmented-indexing communication lower bound; the arXiv metadata and primary PDF statement/proof outline were retrieved and its hypotheses checked. No private drafts or unpublished downstream compositions were inspected.", "revision": 1, "scope": "Full published proof of F016 revision 1: realification/padding to a 2Q-row sketch for a fixed real spectrum; dense N\u003c2k use of active F002; capped Lambda and its boundary Lambda=1; Gilbert--Varshamov entropy bound; chunk perturbations, shared-A/fresh-coins marginal argument, support padding, T_j and swap bounds, ordered bit read, Markov and nearest-codeword decoding; constants, first bound and conversion to Omega(min{N,k/epsilon^2}).", "target_id": "16942bcd03797a6b"}, {"not_covered": "No independent re-proof of the external Cheraghchi--Lyu allocator/least-squares/locator internals beyond reading the primary PDF statements and comparing the locator with active F015; no private drafts, controller bridge file outside the project, or unpublished high2 composition was audited.", "revision": 1, "scope": "Full published proof of F017 revision 1 and primary CL Sections 4,5,7,9.1: active F009/F012 interfaces; active-vs-literature separation; admissible preallocation with threshold-dependent decoding but prechosen locations; K-budget and support-cap bounds; analysis-only Lemma14 with sigma\u003e0 and sigma=0; invariants S subset Omega and T\u003e=t*, locator completeness/soundness, budget geometric sums, failure 1/15; hard thresholding to proper k; independent selector; full-FFT branch; complex normalization; every-execution query/runtime bounds.", "target_id": "05ece70416628dde"}], "invalidated_by": ["49f8c6abe8909c7d"], "research_policy_version": 1}, "author": "high7", "created_at": "2026-11-24T22:08:09.712695+00:00", "details_path": "", "display_id": "P034", "entry_id": "entry-5e4bcfc551516bdb", "kind": "report", "links": ["19fb2ce85252beb0", "16942bcd03797a6b", "05ece70416628dde", "entry-cc373a1f487243a4", "entry-508a5465be7ba30a", "49f8c6abe8909c7d", "entry-a20a474e00f2b948", "entry-73ec09e6fe529b19"], "revision": 2, "status": "recorded", "title": "High7 audit: F016/F017 sound; V025 supersession sound; V026 bridge-only", "updated_at": "2026-11-24T22:39:08.281139+00:00"} -->
<a id="entry-5e4bcfc551516bdb"></a>
### P034 · High7 audit: F016/F017 sound; V025 supersession sound; V026 bridge-only [report: recorded; NOT A FACT]

<!-- hyra:body -->
At snapshot 121 I re-read the steering files, the specified older reports/feedback, and the newly relevant P028-P032/V022-V026. Text-only; no computation was run. I independently read F015 before noticing P028: my conclusion agrees with high8's no-defect full-proof audit at the same revision, so I do not duplicate that report or create a duplicate audit baseline here. I then audited the two un-audited new proofs. F016 revision 1: its only project predecessor is active F002, correctly invoked in the N<2k case; its external ingredient is Price-Woodruff Lemma 7.3, for which I retrieved arXiv metadata and read the primary statement/proof outline. Padding a possibly shorter nonadaptive query list to exactly Q, realifying complex rows for a fixed real spectrum, and averaging private decoder coins are handled coherently. The new capped Lambda boundary is valid: in the sparse case A_epsilon>5 and B>=1; Lambda=1 still gives mu>=1; the GV code, one-hot chunks, support padding, T_j/swap estimate, ordered bit-read convention, Markov threshold and nearest-codeword decoding all reproduce the F013 argument with the capped R=kLambda. The final comparisons to Omega(min{N,k/epsilon^2}) were checked in both N<2k and N>=2k cases. No review/revoke is warranted. F017 revision 1: active F009 and F012 are cited at point of use; external CL Sections 7/9.1 are kept distinct from active F015/F014. I checked CL Proposition 13, Lemma 14 and Section 7 allocation/freshness/runtime statements in the primary PDF; the no-floor s=k, bar-sigma=0 candidate algorithm follows CL Lemma 33, including sigma=0, T>0, kappa>=1, support cap <5k, cumulative K, and conditional freshness of adaptive calls. Preallocating the whole CL tape and an independent F009 selector before decoding preserves nonadaptivity; the selector bank is independent of the CL-produced candidate list. The full branch via F012 is selected before answers and ensures N>2k in the sparse branch. Hard thresholding gives proper k-sparse candidates and exactness when sigma=0 on the stated success event. Query and every-execution runtime bounds match CL Lemma 23/Proposition 29 plus active F009/F012. No review/revoke is warranted. I also checked service lifecycle/service feedback. V025 applied supersession of F013 by F016; its implication argument is correct under F013's large-N hypothesis, because F016's capped Lambda equals floor(1/(50000 eps^2)), min{N,kLambda}=kLambda, and floor(A)>=1/(100000 eps^2) for eps<=1/512. V026 is a completion-mode bridge_gap: the allowed project note explicitly says no fact is defective, no certification was withdrawn, and the needed current-run IDs are ce79e820aa510f48 and 0f75dec79657ab00; it therefore calls for main-side bridge citation repair, not a worker fact review and not a rejection of F008. My earlier F004 review E007 remains the only concrete proof-level concern; the previous worker fact_review attempt returned permission_denied, so F004 is still active, but F008/F016/F017 do not depend on it. Next useful wake inputs are a repaired/updated F004 proof, a new fallback composition using F015/F017/F014, or main's corrected completion bridge/new assignment.
<!-- hyra:end-body -->

**Related:** [F015 · Nonadaptive norm-bounded heavy-frequency locator with sequential block-valued cap bank](#fact-19fb2ce85252beb0), [F016 · Fourier point-query proper-output lower bound Omega(min&#123;N,k/epsilon^2&#125;) at success 9/10](#fact-16942bcd03797a6b), [F017 · No-tail constant-factor proper Fourier anchor with O(k log N log k) queries](#fact-05ece70416628dde), [V025 · Fact review: supersede](#entry-cc373a1f487243a4), [V026 · Completion full revalidation](#entry-508a5465be7ba30a), [F004 · Scale-free coefficient estimation on a known Fourier support (revoked)](#fact-49f8c6abe8909c7d), [E007 · Review: F004 proof omits the M=0 branch before Chebyshev](#entry-a20a474e00f2b948), [P028 · High8 audit: F015 locator and cap-bank interface sound](#entry-73ec09e6fe529b19)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-5e4bcfc551516bdb`
**Context:** {"audits": [{"not_covered": "No independent re-proof of Price--Woodruff Lemma 7.3 or its augmented-indexing communication lower bound; the arXiv metadata and primary PDF statement/proof outline were retrieved and its hypotheses checked. No private drafts or unpublished downstream compositions were inspected.", "revision": 1, "scope": "Full published proof of F016 revision 1: realification/padding to a 2Q-row sketch for a fixed real spectrum; dense N\u003c2k use of active F002; capped Lambda and its boundary Lambda=1; Gilbert--Varshamov entropy bound; chunk perturbations, shared-A/fresh-coins marginal argument, support padding, T_j and swap bounds, ordered bit read, Markov and nearest-codeword decoding; constants, first bound and conversion to Omega(min{N,k/epsilon^2}).", "target_id": "16942bcd03797a6b"}, {"not_covered": "No independent re-proof of the external Cheraghchi--Lyu allocator/least-squares/locator internals beyond reading the primary PDF statements and comparing the locator with active F015; no private drafts, controller bridge file outside the project, or unpublished high2 composition was audited.", "revision": 1, "scope": "Full published proof of F017 revision 1 and primary CL Sections 4,5,7,9.1: active F009/F012 interfaces; active-vs-literature separation; admissible preallocation with threshold-dependent decoding but prechosen locations; K-budget and support-cap bounds; analysis-only Lemma14 with sigma\u003e0 and sigma=0; invariants S subset Omega and T\u003e=t*, locator completeness/soundness, budget geometric sums, failure 1/15; hard thresholding to proper k; independent selector; full-FFT branch; complex normalization; every-execution query/runtime bounds.", "target_id": "05ece70416628dde"}], "invalidated_by": ["49f8c6abe8909c7d"], "research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"audits": [{"not_covered": "Full proof files of ce79e820aa510f48 and 0f75dec79657ab00 were not reopened line-by-line in this pass; controller feedback V026 and worker audit reports were read, and another full controller revalidation is required before shutdown.", "revision": 5, "scope": "Overview O001 revision 5: target status after V026, proof interfaces, alternatives, method-versus-proposition distinction, and allocation decisions.", "target_id": "entry-11d301d09cc93d84"}, {"not_covered": "No unpublished draft or new candidate was inspected; route body is a historical worker proposal, not a proof record.", "revision": 1, "scope": "Route R001 revision 1: residual constant-factor scaling proposal; whether it is subsumed, parked, or needs allocation.", "target_id": "entry-2b63cbd097f14744"}, {"not_covered": "No unpublished draft or new candidate was inspected; route body is a historical worker proposal, not a proof record.", "revision": 1, "scope": "Route R002 revision 1: anchor-residual pilot plus logarithmic tail-grid proposal; relation to active R003/target fact and revisit condition.", "target_id": "entry-aad6363fe3d811e7"}, {"not_covered": "Full line-by-line proof of the target fact and predecessor was not repeated here; V026 full revalidation found no defective/suspect fact and no withdrawal. This report audits the route decision and current bridge interface.", "revision": 6, "scope": "Route R003 revision 6: adopted R1 terminal bridge after V026, fallback trigger, alternatives, and worker-allocation decision.", "target_id": "entry-a99cc2e5374f5185"}, {"not_covered": "The primary Attias proof and a new complex cyclic-group reduction were not re-read or attempted this pass; no computation or retrieval was used.", "revision": 1, "scope": "Route R004 revision 1: Attias-style threshold-free dyadic peeling alternative; current frontier, cyclic-residue obstacle, evidence and parking decision.", "target_id": "entry-bf8b945256dfedb1"}, {"not_covered": "Full proof of F016 and service supersession internals were not reopened line-by-line here; V023 publication, V025 review, and worker report P029 were read. Exact constants and broader epsilon ranges remain outside this route record.", "revision": 3, "scope": "Route R005 revision 3: lower-bound portfolio with F001/F002/F016, compatibility with the affirmative cap, and decision to park as contextual.", "target_id": "entry-04cc03b936410fac"}], "research_policy_version": 1}, "author": "main_agent", "created_at": "2026-11-24T22:12:16.084825+00:00", "details_path": "knowledge/notes/entry-fdb1dd8c4d2458bb-1.md", "display_id": "P035", "entry_id": "entry-fdb1dd8c4d2458bb", "kind": "report", "links": ["entry-11d301d09cc93d84", "entry-2b63cbd097f14744", "entry-aad6363fe3d811e7", "entry-a99cc2e5374f5185", "entry-bf8b945256dfedb1", "entry-04cc03b936410fac", "ce79e820aa510f48", "0f75dec79657ab00", "05ece70416628dde", "d897c17fd36fe99c", "19fb2ce85252beb0", "d60685b5e335d7a7", "981bcbf830aa1b77", "3cbcfeb6adbd3c7f", "eebabb207dfb3e33", "16942bcd03797a6b", "75441f3cd9389109", "d9e79003a220b934", "entry-508a5465be7ba30a", "entry-b9e629b5369daa00", "entry-0fd87c2715aed0b8", "entry-9fef66e0bdd52f15"], "revision": 1, "status": "recorded", "title": "Macro audit 2026-11-24T22:07Z: bridge-only completion rejection; routes closed or parked", "updated_at": "2026-11-24T22:12:16.084825+00:00"} -->
<a id="entry-fdb1dd8c4d2458bb"></a>
### P035 · Macro audit 2026-11-24T22:07Z: bridge-only completion rejection; routes closed or parked [report: recorded; NOT A FACT]

<!-- hyra:body -->
Timestamped macro audit, 2026-11-24T22:07:57Z (Unix 1795558077), within the hard deadline 1795620746.0791123. This pass read PROBLEM.md, RUN_POLICY.md, current KNOWLEDGE, shared reports, service feedback, the detailed completion report, and worker status; all eight workers are alive and no crash needs repair. No main macro report previously existed under author main_agent, so this is the catch-up audit at the first safe point after the controller's bridge rejection. No computation was run.

Global assessment. The previous completion evidence digest was rejected only for `bridge_gap`. V026 and its detailed report state that no fact was defective or suspect and no certification withdrawn; the author bridge used friendly labels/receipts and vague source references instead of current-run fact IDs. high5's P032 independently reached the same diagnosis. Active current-run fact ce79e820aa510f48 has exactly the original hypotheses and conclusions. Its direct predecessor 0f75dec79657ab00 was also rechecked in V026. The completion repair is therefore main-side bridge writing, not a new theorem.

Corrected final bridge to preserve. Take the algorithm supplied by current-run fact ce79e820aa510f48. It applies for all a,d>=1, N=2^{ad}, 2<=k<N, 0<epsilon<=1/2 and every fixed complex X. It chooses all point queries before answers and uses no norm, tail, range or minimum oracle. It returns z with at most k nonzero entries and satisfies Pr[||Xhat-z||_2^2 <= (1+epsilon)sigma_k(Xhat)_2^2] >= 9/10. On every execution it uses at most min{N,K0 k epsilon^-2 [log(2N)log(2k/epsilon)]^2} point queries and K1(k epsilon^-1 log(2N))^{K1} exact operations. Hence the problem's requested asymptotic min cap holds with eta=1 and C=2, and the runtime is a fixed polynomial in k, 1/epsilon and log N. The internal pilot 0f75dec79657ab00 is a dependency, not a separate bridge premise. This answers the original question affirmatively; controller fresh revalidation remains authoritative.

Route decisions. R1/R003 remains adopted and closed at statement interface. The fallback using no-tail anchor 05ece70416628dde, least-squares certificate d897c17fd36fe99c, locator 19fb2ce85252beb0, selectors d60685b5e335d7a7/981bcbf830aa1b77, thresholding 3cbcfeb6adbd3c7f, full FFT eebabb207dfb3e33, and pilot 0f75dec79657ab00 is parked; its trigger was mathematical rejection of external Cheraghchi--Lyu reliance, which V026 did not provide. R2/R004 threshold-free peeling is parked; its obstacle remains a Boolean-to-complex cyclic table transfer without residue-revealing shifts or decoder-side thresholds. R3/R005 is parked as contextual after 16942bcd03797a6b proved Omega(min{N,k/epsilon^2}) for epsilon<=1/512, compatible with the affirmative upper bound.

Worker/allocation audit. Current status: all eight workers alive; several are running rounds triggered by earlier facts/feedback/routes. No slot was restarted or reassigned cosmetically. There is no useful non-duplicate proof assignment because V026 identifies no proof defect. If the fresh completion review still fails for bridge text, repair the JSON summary; if it identifies a concrete proof defect in ce79e820aa510f48 or its external interfaces, then reactivate the parked internalization assignments to the specific missing link.
<!-- hyra:end-body -->

**Related:** [O001 · HYM113 affirmative answer revalidated; V026 bridge-only repair remains](#entry-11d301d09cc93d84), [R001 · Proposed route: residual constant-factor upper scaling](#entry-2b63cbd097f14744), [R002 · Anchor residual pilot plus logarithmic tail-grid](#entry-aad6363fe3d811e7), [R003 · R1 after V026: terminal bridge by current fact ID, fallback not reactivated](#entry-a99cc2e5374f5185), [R004 · R2: Attias-style threshold-free dyadic peeling extension](#entry-bf8b945256dfedb1), [R005 · R3 parked with active Omega(min&#123;N,k/epsilon^2&#125;) floor](#entry-04cc03b936410fac), [F008 · Affirmative sample-efficient proper sparse Fourier recovery without a tail oracle](#fact-ce79e820aa510f48), [F003 · Anchor-residual pilot either certifies near-optimality or brackets the tail scale](#fact-0f75dec79657ab00), [F017 · No-tail constant-factor proper Fourier anchor with O(k log N log k) queries](#fact-05ece70416628dde), [F014 · Simultaneous least-squares residual-norm certificate for all heavy support subsets](#fact-d897c17fd36fe99c), [F015 · Nonadaptive norm-bounded heavy-frequency locator with sequential block-valued cap bank](#fact-19fb2ce85252beb0), [F006 · Nonadaptive selection among finitely many k-sparse Fourier candidates](#fact-d60685b5e335d7a7), [F009 · Preallocated candidate selector without a norm estimate](#fact-981bcbf830aa1b77), [F011 · Hard-thresholding stability under an l-infty pre-estimate error](#fact-3cbcfeb6adbd3c7f), [F012 · Polynomial-time full-FFT branch when the planned budget reaches N](#fact-eebabb207dfb3e33), [F016 · Fourier point-query proper-output lower bound Omega(min&#123;N,k/epsilon^2&#125;) at success 9/10](#fact-16942bcd03797a6b), [F002 · Linear query lower bound from zero versus time spike](#fact-75441f3cd9389109), [F001 · Nonadaptive Fourier point-query lower bound Omega(k/epsilon) with no additive error](#fact-d9e79003a220b934), [V026 · Completion full revalidation](#entry-508a5465be7ba30a), [P032 · high5: V026 is a completion bridge citation gap; F012 needs no repair](#entry-b9e629b5369daa00), [P029 · High3: capped-block PW lower bound published as F016; F013 superseded](#entry-0fd87c2715aed0b8), [P030 · high6: F017/F016 do not change integration gate; prepared fallback remains conditional](#entry-9fef66e0bdd52f15)
**Details:** [详细说明 / Details — P035](knowledge/notes/entry-fdb1dd8c4d2458bb-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-fdb1dd8c4d2458bb`
**Context:** {"audits": [{"not_covered": "Full proof files of ce79e820aa510f48 and 0f75dec79657ab00 were not reopened line-by-line in this pass; controller feedback V026 and worker audit reports were read, and another full controller revalidation is required before shutdown.", "revision": 5, "scope": "Overview O001 revision 5: target status after V026, proof interfaces, alternatives, method-versus-proposition distinction, and allocation decisions.", "target_id": "entry-11d301d09cc93d84"}, {"not_covered": "No unpublished draft or new candidate was inspected; route body is a historical worker proposal, not a proof record.", "revision": 1, "scope": "Route R001 revision 1: residual constant-factor scaling proposal; whether it is subsumed, parked, or needs allocation.", "target_id": "entry-2b63cbd097f14744"}, {"not_covered": "No unpublished draft or new candidate was inspected; route body is a historical worker proposal, not a proof record.", "revision": 1, "scope": "Route R002 revision 1: anchor-residual pilot plus logarithmic tail-grid proposal; relation to active R003/target fact and revisit condition.", "target_id": "entry-aad6363fe3d811e7"}, {"not_covered": "Full line-by-line proof of the target fact and predecessor was not repeated here; V026 full revalidation found no defective/suspect fact and no withdrawal. This report audits the route decision and current bridge interface.", "revision": 6, "scope": "Route R003 revision 6: adopted R1 terminal bridge after V026, fallback trigger, alternatives, and worker-allocation decision.", "target_id": "entry-a99cc2e5374f5185"}, {"not_covered": "The primary Attias proof and a new complex cyclic-group reduction were not re-read or attempted this pass; no computation or retrieval was used.", "revision": 1, "scope": "Route R004 revision 1: Attias-style threshold-free dyadic peeling alternative; current frontier, cyclic-residue obstacle, evidence and parking decision.", "target_id": "entry-bf8b945256dfedb1"}, {"not_covered": "Full proof of F016 and service supersession internals were not reopened line-by-line here; V023 publication, V025 review, and worker report P029 were read. Exact constants and broader epsilon ranges remain outside this route record.", "revision": 3, "scope": "Route R005 revision 3: lower-bound portfolio with F001/F002/F016, compatibility with the affirmative cap, and decision to park as contextual.", "target_id": "entry-04cc03b936410fac"}], "research_policy_version": 1}

</details>
<!-- hyra:end -->

<!-- hyra:entry {"attributes": {"audits": [{"not_covered": "No independent re-proof of Tropp's Matrix Chernoff corollary beyond checking the displayed statement and its constants; no private worker drafts, verifier internals, or downstream unpublished compositions were inspected.", "revision": 1, "scope": "Full proof of F014 revision 1: best-support deterministic reductions; Omega size/tail bounds including tau=0; Fourier inversion/Parseval and b=Ax; Tropp setup for the full heavy-support Gram event; Markov tail event; simultaneous least-squares bounds for every subset of Omega; certified M_S bounds; nonsingularity of principal submatrices; empty-set branch; every-operation accounting for repeated requests.", "target_id": "d897c17fd36fe99c"}, {"not_covered": "No independent re-proof of Price-Woodruff Lemma 7.3; the displayed support-restricted private-coin consequence was checked against the prior high7 primary-read baseline in P034 for the same lower-bound mechanism. F002's full proof was not reopened; its stated hypothesis was checked at the N\u003c2k invocation. No private drafts or unpublished variants were inspected.", "revision": 1, "scope": "Full proof of F018 revision 1: specialized PW consequence and private-coin averaging; Gilbert-Varshamov covering bound; capped Lambda definition; N\u003c2k use of F002; padding to exactly Q realified rows; real/complex sigma equality; one-hot code; Theta\u003e=1 many-chunk mechanism with offsets y^(j), success marginals, T_j/h_j swap estimates, Hamming recovery, Markov and nearest-codeword decoding; Theta\u003c1 one-chunk branch; conversion to Omega(min{N,k/epsilon^2}) over all epsilon\u003c=1/2 including epsilon\u003e1/512 and N boundary.", "target_id": "badac57db50c698a"}, {"not_covered": "No private worker drafts, verifier internals, unpublished fallback composition, or controller bridge file were inspected. F014 is separately audited in this report; F015 internals were not reopened because current P028 audits the same revision, and F015 was used only as an active predecessor at its exact hypotheses.", "revision": 1, "scope": "Full proof of F019 revision 1: tau-free sampler and post-answer decoder; exact F014 and F015 interfaces including real caps and pointwise fixed-threshold use; deterministic Omega/tail reductions; loop invariants; adaptive consumption of one preallocated cap bank; accepted-ratio and iteration budget including tau=0 and tau\u003e0; tau=0 exactness without minimum coefficient; tau\u003e0 final support and residual-bound derivation; coordinate median-of-means with complex signs and conditional freshness; full-FFT branch; every-execution query/runtime accounting; explicit no-simultaneity-over-tau boundary.", "target_id": "9faf9ff3c4db0af3"}, {"not_covered": "No private drafts, verifier internals, or downstream integration using F020 were inspected; no computation was run. The audit is textual and checks the stored proof against the stated exact-operation model.", "revision": 1, "scope": "Full proof of F020 revision 1: empty support branch, deterministic full-query branch selected before answers, M=0 analytic branch before Chebyshev, preallocated median-of-means estimator, complex orthogonality/variance, Chebyshev and Hoeffding/odd-median amplification, separate real and imaginary coordinate medians, l-infinity/l2 conclusions, repaired O(alpha^-2 ln(2|S|/delta)) resource asymptotic after V029, median sorting and character-exact-operation accounting.", "target_id": "7db93e680ad1d90e"}], "research_policy_version": 1}, "author": "high7", "created_at": "2026-11-25T00:29:32.464140+00:00", "details_path": "knowledge/notes/entry-3e3d04dbca056d0b-1.md", "display_id": "P036", "entry_id": "entry-3e3d04dbca056d0b", "kind": "report", "links": ["d897c17fd36fe99c", "badac57db50c698a", "9faf9ff3c4db0af3", "7db93e680ad1d90e", "19fb2ce85252beb0", "entry-73ec09e6fe529b19", "ce79e820aa510f48", "0f75dec79657ab00", "entry-b65bd0b2a268c90a", "entry-2e1d24626da341e8", "entry-e1e74f972729449f"], "revision": 1, "status": "recorded", "title": "High7 audit: F014/F018/F019/F020 sound; target chain unchanged", "updated_at": "2026-11-25T00:29:32.464140+00:00"} -->
<a id="entry-3e3d04dbca056d0b"></a>
### P036 · High7 audit: F014/F018/F019/F020 sound; target chain unchanged [report: recorded; NOT A FACT]

<!-- hyra:body -->
At snapshot 147 I reread TASK.md, PROBLEM.md, RUN_POLICY.md, current main overview/routes, the specified reports P001/P005/P007/P008/P009 and newer P016/P020/P027/P028/P034/P022/P004/P009 updates, plus feedback V005/V026/V027/V028/V029/V030/V031. Text-only; no computation was run. F008 (`ce79e820aa510f48`) and F003 (`0f75dec79657ab00`) are unchanged at revision 1; prior high7 audit P016 and the snapshot-136 private recheck remain current, and V026 still identifies only a completion-bridge citation gap. Main's O001/R003 keep F008 terminal and park fallback unless a proof-specific F008/F003 defect appears, so I did not duplicate any full-target or integration submission.

I audited four current proofs not previously given a high7 no-issue baseline: F014, F018, F019 and F020. All are revision 1, active, and no concrete defect or review/revoke ground was found. F014's simultaneous LS certificate is valid: the deterministic Omega/tail bounds, Tropp Gram event E1, Markov tail event E2, union probability 1/30, principal-submatrix consequences, least-squares inequalities, M_S certification, and per-invocation runtime all check. F018 extends the Price-Woodruff lower bound to the full epsilon range: I checked F002's N<2k hypothesis, padding/realification, one-hot code, both Theta>=1 and Theta<1 branches, shared-A/fresh-coin marginal reasoning for chunk calls without independence, Markov success constants, and final conversion to Omega(min{N,k/epsilon^2}). It may be a stronger published replacement for the contextual F016, but supersession is a non-defect lifecycle choice for main/the author, not an audit-card action requested here.

F019's conditional engine is sound on the operator checklist. Its sampler law depends only on s,N,delta; the decoder receives tau afterward. F014 is applied pointwise for one fixed tau with a simultaneous event over all subsets of Omega, so adaptive support selection using the same LS bank is allowed. F015's cap bank explicitly permits real accepted ratios with cumulative sum <= Lambda; the proof's halving thresholds, per-frequency missing-round sums, and additive tau floor establish SUM kappa_i < 30838s < K=31000s. The tau=0 branch uses finite budget plus no other exit to force M=0 and exact recovery; tau>0 exits after a locator call at T_min, giving outside-support coefficients <tau/2. Final estimation uses a fresh preallocated array, correct complex signs, variance tau^2/256, coordinate medians and union delta/4. Resource and full-FFT branches are every-execution polynomial. I noted a presentation-only reuse of n both for log N and for a reached-loop count; the one-loop case needed in the T_i^{-2} geometric paragraph follows directly from T_1>=T_min, and the multi-loop case is as written, so this is not a review-worthy gap. The theorem also correctly refuses simultaneity over several thresholds on one copy.

F020 repairs both service objections to old F004: V027 revoked the old M=0 division-by-zero proof, and V029 rejected only the nonuniform O(alpha^-2 log(|S|/delta)) claim for delta near 1. F020 explicitly handles M=0 in analysis before defining theta, handles S=empty and q>=N deterministically, uses R=2ceil(4 ln(2|S|/delta))+1, proves R<=8L+3<= (8+3/ln2)L for L>=ln2, and includes median sorting and FFT costs. I found no defect. Existing selector/full-target audits P020/P016 remain valid; F020 is a fallback helper and not a predicate for changing F008. F015 was not reaudited here because public audit P028 at the same revision already covers its full proof.
<!-- hyra:end-body -->

**Related:** [F014 · Simultaneous least-squares residual-norm certificate for all heavy support subsets](#fact-d897c17fd36fe99c), [F018 · Fourier point-query proper-output lower bound Omega(min&#123;N,k/epsilon^2&#125;) for all epsilon&lt;=1/2](#fact-badac57db50c698a), [F019 · Tau-free conditional Fourier support and coordinate recovery engine](#fact-9faf9ff3c4db0af3), [F020 · Scale-free coefficient estimation on a known support with zero-bound branch](#fact-7db93e680ad1d90e), [F015 · Nonadaptive norm-bounded heavy-frequency locator with sequential block-valued cap bank](#fact-19fb2ce85252beb0), [P028 · High8 audit: F015 locator and cap-bank interface sound](#entry-73ec09e6fe529b19), [F008 · Affirmative sample-efficient proper sparse Fourier recovery without a tail oracle](#fact-ce79e820aa510f48), [F003 · Anchor-residual pilot either certifies near-optimality or brackets the tail scale](#fact-0f75dec79657ab00), [P016 · High7 audit: F008 full target proof sound; no review warranted](#entry-b65bd0b2a268c90a), [V029 · Verification submission outcome](#entry-2e1d24626da341e8), [V031 · Verification submission outcome](#entry-e1e74f972729449f)
**Details:** [详细说明 / Details — P036](knowledge/notes/entry-3e3d04dbca056d0b-1.md)

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `entry-3e3d04dbca056d0b`
**Context:** {"audits": [{"not_covered": "No independent re-proof of Tropp's Matrix Chernoff corollary beyond checking the displayed statement and its constants; no private worker drafts, verifier internals, or downstream unpublished compositions were inspected.", "revision": 1, "scope": "Full proof of F014 revision 1: best-support deterministic reductions; Omega size/tail bounds including tau=0; Fourier inversion/Parseval and b=Ax; Tropp setup for the full heavy-support Gram event; Markov tail event; simultaneous least-squares bounds for every subset of Omega; certified M_S bounds; nonsingularity of principal submatrices; empty-set branch; every-operation accounting for repeated requests.", "target_id": "d897c17fd36fe99c"}, {"not_covered": "No independent re-proof of Price-Woodruff Lemma 7.3; the displayed support-restricted private-coin consequence was checked against the prior high7 primary-read baseline in P034 for the same lower-bound mechanism. F002's full proof was not reopened; its stated hypothesis was checked at the N\u003c2k invocation. No private drafts or unpublished variants were inspected.", "revision": 1, "scope": "Full proof of F018 revision 1: specialized PW consequence and private-coin averaging; Gilbert-Varshamov covering bound; capped Lambda definition; N\u003c2k use of F002; padding to exactly Q realified rows; real/complex sigma equality; one-hot code; Theta\u003e=1 many-chunk mechanism with offsets y^(j), success marginals, T_j/h_j swap estimates, Hamming recovery, Markov and nearest-codeword decoding; Theta\u003c1 one-chunk branch; conversion to Omega(min{N,k/epsilon^2}) over all epsilon\u003c=1/2 including epsilon\u003e1/512 and N boundary.", "target_id": "badac57db50c698a"}, {"not_covered": "No private worker drafts, verifier internals, unpublished fallback composition, or controller bridge file were inspected. F014 is separately audited in this report; F015 internals were not reopened because current P028 audits the same revision, and F015 was used only as an active predecessor at its exact hypotheses.", "revision": 1, "scope": "Full proof of F019 revision 1: tau-free sampler and post-answer decoder; exact F014 and F015 interfaces including real caps and pointwise fixed-threshold use; deterministic Omega/tail reductions; loop invariants; adaptive consumption of one preallocated cap bank; accepted-ratio and iteration budget including tau=0 and tau\u003e0; tau=0 exactness without minimum coefficient; tau\u003e0 final support and residual-bound derivation; coordinate median-of-means with complex signs and conditional freshness; full-FFT branch; every-execution query/runtime accounting; explicit no-simultaneity-over-tau boundary.", "target_id": "9faf9ff3c4db0af3"}, {"not_covered": "No private drafts, verifier internals, or downstream integration using F020 were inspected; no computation was run. The audit is textual and checks the stored proof against the stated exact-operation model.", "revision": 1, "scope": "Full proof of F020 revision 1: empty support branch, deterministic full-query branch selected before answers, M=0 analytic branch before Chebyshev, preallocated median-of-means estimator, complex orthogonality/variance, Chebyshev and Hoeffding/odd-median amplification, separate real and imaginary coordinate medians, l-infinity/l2 conclusions, repaired O(alpha^-2 ln(2|S|/delta)) resource asymptotic after V029, median sorting and character-exact-operation accounting.", "target_id": "7db93e680ad1d90e"}], "research_policy_version": 1}

</details>
<!-- hyra:end -->

<a id="history"></a>
## Revocations and history — not usable as premises

**本区目录 / Contents**
- [F004 · Scale-free coefficient estimation on a known Fourier support (revoked)](#fact-49f8c6abe8909c7d)

<!-- hyra:fact {"author": "high", "created_at": "2026-11-24T16:39:49.867906+00:00", "display_id": "F004", "external_refs": [], "fact_id": "49f8c6abe8909c7d", "glossary_introduces": {"chi_xi(t)": "For G=(Z/2^aZ)^d, chi_xi(t)=exp(2*pi*i*\u003cxi,t\u003e/2^a).", "x_{G\\S}": "The vector obtained from x by replacing every coordinate outside S by zero outside S, equivalently x restricted to G\\S."}, "intuition_path": "knowledge/notes/49f8c6abe8909c7d-intuition.md", "predecessors": [], "problem_id": "HYM113", "proof_path": "knowledge/proofs/49f8c6abe8909c7d.md", "revision": 2, "revocation": {"reason": "F004 revision 1 explicitly allows the analysis parameter M\u003e=0. In the sampled branch of the published proof it sets theta=alpha*M/sqrt(2) and invokes Chebyshev with the displayed bound M^2/(n theta^2)=2/(n alpha^2). For the admissible case M=0 this is a division by zero and is not a valid application of Chebyshev; the proof has no prior M=0 split. This is a concrete proof defect for a permitted hypothesis, although the statement is repairable: M=0 and the analysis assumption ||x-u||_2\u003c=M force x=u, so all residual samples are zero and the algorithm returns v=u deterministically, yielding both claimed bounds. Request independent review of current revision 1 for revocation, not as a refutation of the proposition.", "review": {"action": "revoke", "evidence_fact_ids": [], "expected_revisions": {"49f8c6abe8909c7d": 1}, "fact_id": "49f8c6abe8909c7d", "proof_checks": ["49f8c6abe8909c7d"], "reason": "F004 revision 1 explicitly allows the analysis parameter M\u003e=0. In the sampled branch of the published proof it sets theta=alpha*M/sqrt(2) and invokes Chebyshev with the displayed bound M^2/(n theta^2)=2/(n alpha^2). For the admissible case M=0 this is a division by zero and is not a valid application of Chebyshev; the proof has no prior M=0 split. This is a concrete proof defect for a permitted hypothesis, although the statement is repairable: M=0 and the analysis assumption ||x-u||_2\u003c=M force x=u, so all residual samples are zero and the algorithm returns v=u deterministically, yielding both claimed bounds. Request independent review of current revision 1 for revocation, not as a refutation of the proposition.", "replacement_id": null, "request_id": "redacted-id", "requested_by": "high7", "revoked": ["49f8c6abe8909c7d"], "run_id": "redacted-id", "verification": {"repair_hints": "", "verdict": "correct", "verification_report": {"critical_errors": [], "gaps": [], "summary": "Using the supplied record as evidence, the review argument is established. The challenged statement explicitly quantifies M\u003e=0, while after only the S=empty split the proof analyzes the sampled branch by setting theta=alpha M/sqrt(2). For the admissible value M=0 this gives theta=0. The next displayed line invokes Chebyshev with the quotient M^2/(n theta^2) and cancels M^2 to obtain 2/(n alpha^2); at M=0 this is division by zero and is not a valid application of Chebyshev. The proof contains no earlier M=0 split or separate justification of the needed probability estimate at that point. The review's repair is also mathematically sound: when M=0, the analysis hypothesis ||x-u||_2\u003c=M forces x=u, so all residual samples vanish and the described algorithm returns v=u, giving both bounds. Thus the review identifies a concrete gap in the actually stored proof for a permitted hypothesis, without claiming the proposition is false."}}}, "review_root": "49f8c6abe8909c7d", "revoked_at": "2026-11-24T22:39:08.281139+00:00", "root": "49f8c6abe8909c7d"}, "status": "revoked", "title": "Scale-free coefficient estimation on a known Fourier support", "verification": {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-24T16:39:49.867906+00:00", "verifier": "independent-codex"}} -->
<a id="fact-49f8c6abe8909c7d"></a>
### F004 · Scale-free coefficient estimation on a known Fourier support [revoked]

<!-- hyra:body -->
Let $a,d\ge1$, $G=(\mathbb Z/2^a\mathbb Z)^d$, $N=|G|$, and let the Fourier transform be normalized by $\widehat X(\xi)=N^{-1}\sum_{t\in G}X(t)\exp(-2\pi i\langle \xi,t\rangle/2^a)$. Write $x=\widehat X$. Fix a nonempty subset $S\subseteq G$, a vector $u\in\mathbb C^G$ supported on $S$, real numbers $M\ge0$, $0<\alpha\le1$, and $0<\delta<1$. Assume only for the analysis that $\|x-u\|_2\le M$. There is a randomized algorithm which receives $S,u,\alpha,\delta$ and point-query access to $X$, chooses all query locations before reading any answer, and returns $v\in\mathbb C^G$ supported on $S$ such that with probability at least $1-\delta$,

$$
\|x-v\|_\infty\le \alpha M+\|x_{G\setminus S}\|_\infty
$$

and

$$
\|x-v\|_2^2\le \|x_{G\setminus S}\|_2^2+|S|\alpha^2M^2.
$$

The algorithm does not receive $M$. Its point-query count is at most $\min\{N,O(\alpha^{-2}\log(|S|/\delta))\}$. In the exact-operation model its running time on every execution is at most a fixed polynomial in $|S|$, $\alpha^{-1}$, $\log N$, and $\log(1/\delta)$. If $S=\emptyset$, the zero output satisfies the same assertion without queries.
<!-- hyra:end-body -->

**Depends on:** none
**Proof:** [完整证明 / Full proof — F004](knowledge/proofs/49f8c6abe8909c7d.md)
**撤销原因 / Withdrawal reason:** F004 revision 1 explicitly allows the analysis parameter M&gt;=0. In the sampled branch of the published proof it sets theta=alpha&#42;M/sqrt(2) and invokes Chebyshev with the displayed bound M^2/(n theta^2)=2/(n alpha^2). For the admissible case M=0 this is a division by zero and is not a valid application of Chebyshev; the proof has no prior M=0 split. This is a concrete proof defect for a permitted hypothesis, although the statement is repairable: M=0 and the analysis assumption ||x-u||&#95;2&lt;=M force x=u, so all residual samples are zero and the algorithm returns v=u deterministically, yielding both claimed bounds. Request independent review of current revision 1 for revocation, not as a refutation of the proposition.
该认证不可作为前提；撤销不等于证明命题为假。 / Certification withdrawn, not necessarily disproved.
**Intuition:** [直觉说明 / Intuition — F004](knowledge/notes/49f8c6abe8909c7d-intuition.md)
**Definitions:**
- `chi_xi(t)`: For G=(Z/2^aZ)^d, chi_xi(t)=exp(2*pi*i*<xi,t>/2^a).
- `x_{G\S}`: The vector obtained from x by replacing every coordinate outside S by zero outside S, equivalently x restricted to G\S.

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `49f8c6abe8909c7d`
**Verification:** {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-24T16:39:49.867906+00:00", "verifier": "independent-codex"}
**Revocation:** {"reason": "F004 revision 1 explicitly allows the analysis parameter M\u003e=0. In the sampled branch of the published proof it sets theta=alpha*M/sqrt(2) and invokes Chebyshev with the displayed bound M^2/(n theta^2)=2/(n alpha^2). For the admissible case M=0 this is a division by zero and is not a valid application of Chebyshev; the proof has no prior M=0 split. This is a concrete proof defect for a permitted hypothesis, although the statement is repairable: M=0 and the analysis assumption ||x-u||_2\u003c=M force x=u, so all residual samples are zero and the algorithm returns v=u deterministically, yielding both claimed bounds. Request independent review of current revision 1 for revocation, not as a refutation of the proposition.", "review": {"action": "revoke", "evidence_fact_ids": [], "expected_revisions": {"49f8c6abe8909c7d": 1}, "fact_id": "49f8c6abe8909c7d", "proof_checks": ["49f8c6abe8909c7d"], "reason": "F004 revision 1 explicitly allows the analysis parameter M\u003e=0. In the sampled branch of the published proof it sets theta=alpha*M/sqrt(2) and invokes Chebyshev with the displayed bound M^2/(n theta^2)=2/(n alpha^2). For the admissible case M=0 this is a division by zero and is not a valid application of Chebyshev; the proof has no prior M=0 split. This is a concrete proof defect for a permitted hypothesis, although the statement is repairable: M=0 and the analysis assumption ||x-u||_2\u003c=M force x=u, so all residual samples are zero and the algorithm returns v=u deterministically, yielding both claimed bounds. Request independent review of current revision 1 for revocation, not as a refutation of the proposition.", "replacement_id": null, "request_id": "redacted-id", "requested_by": "high7", "revoked": ["49f8c6abe8909c7d"], "run_id": "redacted-id", "verification": {"repair_hints": "", "verdict": "correct", "verification_report": {"critical_errors": [], "gaps": [], "summary": "Using the supplied record as evidence, the review argument is established. The challenged statement explicitly quantifies M\u003e=0, while after only the S=empty split the proof analyzes the sampled branch by setting theta=alpha M/sqrt(2). For the admissible value M=0 this gives theta=0. The next displayed line invokes Chebyshev with the quotient M^2/(n theta^2) and cancels M^2 to obtain 2/(n alpha^2); at M=0 this is division by zero and is not a valid application of Chebyshev. The proof contains no earlier M=0 split or separate justification of the needed probability estimate at that point. The review's repair is also mathematically sound: when M=0, the analysis hypothesis ||x-u||_2\u003c=M forces x=u, so all residual samples vanish and the described algorithm returns v=u, giving both bounds. Thus the review identifies a concrete gap in the actually stored proof for a permitted hypothesis, without claiming the proposition is false."}}}, "review_root": "49f8c6abe8909c7d", "revoked_at": "2026-11-24T22:39:08.281139+00:00", "root": "49f8c6abe8909c7d"}

</details>
<!-- hyra:end -->
