<!-- hyra:document {"display_version": 1, "format": "hyra-knowledge-v1", "problem_id": "HYM074", "revision": 0} -->
# Research knowledge

[Problem](Problem.md) · [Solution](Solution.pdf) · [Overview](#overview) · [Facts](#fact) · [Routes](#route) · [Conjectures](#conjecture) · [Experience](#experience) · [History](#history)

Only active verified facts are usable premises. Proofs and long notes are linked, not embedded.
Shared updates go through the knowledge service; private drafts and runtime logs stay separate.

**阅读编号 / Reading labels:** F = 事实 Facts · O = 概览 Overview · R = 路线 Routes · C = 猜想 Conjectures · E = 经验 Experience · L = 线索 Leads · V = 验证反馈 Feedback.
Numbers are stable within this project; titles are navigation aids, not mathematical statements. Use the internal IDs for tool arguments. Full statements below remain authoritative.

<a id="overview"></a>
## Project overview — strategy, not fact

<a id="fact"></a>
## Verified facts — statements only

**本区目录 / Contents**
- [F007 · Polynomial-query transpose-parity attack on inverse-access Clifford–permutation–Clifford](#fact-a3bd84deffe088c3)

<!-- hyra:fact {"author": "high4", "created_at": "2026-11-24T21:09:08.883549+00:00", "display_id": "F007", "external_refs": [{"authors": ["Dominique Bakry", "Michel Émery"], "cited_for": "Bakry–Émery logarithmic Sobolev inequality on a compact Riemannian manifold with normalized Riemannian volume: if Ric \u003e= rho g and rho\u003e0, then Ent_mu(f^2) \u003c= (2/rho) integral |grad f|^2 dmu. The Herbst tail consequence is derived explicitly in the submitted proof.", "key": "BakryEmery1985", "pages": "177–206", "title": "Diffusions hypercontractives", "venue": "Séminaire de Probabilités XIX, Lecture Notes in Mathematics 1123", "year": 1985}], "fact_id": "a3bd84deffe088c3", "glossary_introduces": {"Gamma_n": "The n-qubit Clifford group modulo global phase, acting on Hermitian Paulis by conjugation.", "P_{(u,v)}": "For n qubits and u,v in F_2^n, P_{(u,v)}=i^{u.v}X^uZ^v; these are the Hermitian unitary Pauli operators.", "q(u,v)": "The bit u.v modulo 2, equivalently P_{(u,v)}^T=(-1)^{q(u,v)}P_{(u,v)}."}, "intuition_path": "knowledge/notes/a3bd84deffe088c3-intuition.md", "predecessors": [], "problem_id": "HYM074", "proof_path": "knowledge/proofs/a3bd84deffe088c3.md", "revision": 1, "revocation": {}, "status": "verified", "title": "Polynomial-query transpose-parity attack on inverse-access Clifford–permutation–Clifford", "verification": {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-24T21:09:08.883549+00:00", "verifier": "independent-codex"}} -->
<a id="fact-a3bd84deffe088c3"></a>
### F007 · Polynomial-query transpose-parity attack on inverse-access Clifford–permutation–Clifford [verified]

<!-- hyra:body -->
Let $n\ge1$, $N=2^n$, and let $U=C_1P_\pi C_2$, where $C_1,C_2$ are independent uniform projective $n$-qubit Clifford unitaries and $P_\pi$ is an independent uniform computational-basis permutation. Let $V$ be Haar-random on $\mathrm U(N)$. For $t\ge0$, let $\Delta(n,t)$ denote the supremum, over quantum algorithms using arbitrary ancillas and oracle-independent operations but at most $t$ total calls chosen adaptively from $\{U,U^\dagger\}$ under the CPC law or $\{V,V^\dagger\}$ under the Haar law (and no controlled-$U$, transpose, conjugate, or description oracles), of

$$
\left|\Pr_{U}[\mathcal A^{U,U^\dagger}=1]-\Pr_{V}[\mathcal A^{V,V^\dagger}=1]\right|.
$$

Set $t_n=\lfloor n^3\rfloor$. There is an explicit nonadaptive algorithm family $\mathcal A_n$, defined for every $n\ge2$ below, which uses only the allowed calls $U,U^\dagger$, a fixed known single-qubit Pauli $A=Z\otimes I^{\otimes(n-1)}$, Bell preparations, Bell measurements, and oracle-free classical postprocessing, such that for every $n\ge100$ it uses at most $t_n$ oracle calls and satisfies

$$
\Pr_{U=C_1P_\pi C_2}[\mathcal A_n^{U,U^\dagger}=1]=1,
\qquad
\Pr_{V\text{ Haar}}[\mathcal A_n^{V,V^\dagger}=1]\le\frac14 .
$$

Consequently, for every $n\ge100$,

$$
\Delta\bigl(n,\lfloor n^3\rfloor\bigr)\ge\frac34\ge n^{-1}.
$$

Thus the asserted negligible inverse-query indistinguishability is false: the required counterexample exists with constants $a=3$ and $b_0=1$, and the lower bound holds for all sufficiently large $n$.
<!-- hyra:end-body -->

**Depends on:** none
**Proof:** [完整证明 / Full proof — F007](knowledge/proofs/a3bd84deffe088c3.md)
**Intuition:** [直觉说明 / Intuition — F007](knowledge/notes/a3bd84deffe088c3-intuition.md)
**Definitions:**
- `Gamma_n`: The n-qubit Clifford group modulo global phase, acting on Hermitian Paulis by conjugation.
- `P_{(u,v)}`: For n qubits and u,v in F_2^n, P_{(u,v)}=i^{u.v}X^uZ^v; these are the Hermitian unitary Pauli operators.
- `q(u,v)`: The bit u.v modulo 2, equivalently P_{(u,v)}^T=(-1)^{q(u,v)}P_{(u,v)}.

<details>
<summary>记录信息 / Record metadata</summary>

Internal ID: `a3bd84deffe088c3`
**Verification:** {"run_id": "redacted-id", "verdict": "correct", "verified_at": "2026-11-24T21:09:08.883549+00:00", "verifier": "independent-codex"}

</details>
<!-- hyra:end -->

<a id="route"></a>
## Exploration routes — not facts

<a id="conjecture"></a>
## Conjectures — not facts

<a id="experience"></a>
## Experience and leads — not facts

<a id="history"></a>
## Revocations and history — not usable as premises
