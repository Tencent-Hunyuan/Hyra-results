# HYM114 · Fixed-Parameter Query Complexity for Space-Efficient Junta Testing

*HY4*

## Problem

For $n\ge 2$ and $1\le k\le n$, a Boolean function $f:\{0,1\}^n\to\{0,1\}$ is a $k$-junta if it depends on at most $k$ coordinates. Its distance from this property is

$$
\operatorname{dist}(f,\mathcal J_k)=\min_{g\in\mathcal J_k}\Pr_{x\sim U_n}[f(x)\ne g(x)],
$$

where $U_n$ is uniform on $\{0,1\}^n$.

Use the following finite-state query model. From its current state a randomized tester chooses a distribution on a query $x\in\{0,1\}^n$, receives $f(x)$, and updates its state using the current state, $x$, and $f(x)$. All information retained between queries, including any query counter and retained random bits, counts toward its memory. The transient query string is not charged to persistent memory; there is no bound on computation within a transition. The tester must enter an accepting or rejecting absorbing state within its query bound.

Do there exist absolute constants $A,B,C>0$ and such testers, for every $n,k$, with at most $A k\log_2 n$ bits of persistent memory and at most

$$
2^{Bk}n^C
$$

queries, accepting every $k$-junta with probability at least $2/3$ and rejecting every $f$ with $\operatorname{dist}(f,\mathcal J_k)\ge 1/100$ with probability at least $2/3$? The exponent $C$ must be independent of $k$.

## Solution

**Answer: Yes.** In fact, the constants $A=30$, $B=10$, $C=4$ work.

I use the following standard variation lemma. It is Proposition 2.3 of Blais, *Testing Juntas Nearly Optimally* (STOC 2009, pp. 151–158); the Boolean uniform-distribution case is also Lemma 31 in Canonne–Chen–Pires–Pitassi–Servedio, *The Space Complexity of Property Testing* (ECCC TR26-312, 2026). Its hypotheses are exactly ours: $f:\{0,1\}^{n}\to\{0,1\}$, the distribution is uniform product measure, and $|S|\le k$. For completeness I include the short Boolean proof.

> **Variation lemma.** If $f$ is $\varepsilon$-far from every $k$-junta and $S\subseteq[n]$, $|S|\le k$, then, for $x\sim U_n$ and $y\sim U_n$ conditioned on $y_S=x_S$,
>
> $$
> \Pr_{x,y}[f(x)\ne f(y)]\ge \varepsilon .
> $$
>
> **Proof.** Let $\mathcal F_S$ be the class of functions depending only on $S$. For each $a\in\{0,1\}^S$, put $p_a=\Pr[f(x)=1\mid x_S=a]$. The best function in $\mathcal F_S$ has error
>
> $$
> \operatorname{dist}(f,\mathcal F_S)=\sum_a 2^{-|S|}\min(p_a,1-p_a).
> $$
>
> On the other hand, the displayed resampling probability equals
>
> $$
> \sum_a 2^{-|S|}\,2p_a(1-p_a).
> $$
>
> Since $2p(1-p)\ge \min(p,1-p)$ for $p\in[0,1]$, the resampling probability is at least $\operatorname{dist}(f,\mathcal F_S)$. Because $\mathcal F_S\subseteq\mathcal J_k$, $\operatorname{dist}(f,\mathcal F_S)\ge\operatorname{dist}(f,\mathcal J_k)\ge\varepsilon$. $\square$

The recent ECCC paper cited above gives an $O(k\log n)$-space tester with $n^{O(k)}$ queries by enumerating all $\binom nk$ candidate sets. The construction below avoids that enumeration by using a $k$-wise independent background sample space with a short seed. Its larger but still absolute memory constant does not contradict the ECCC space lower bound; the ECCC query lower tradeoff is only for sufficiently small constants in front of $k\log n$.

---

### 1. A short-seeded $k$-wise independent sample space

Write coordinates as $0,\dots,n-1$. Let $\ell=\log_2 n$ and $m=\lceil \ell\rceil$, so $m\le 2\ell$. Let $F=\mathbb F_{2^m}$; choose distinct $\alpha_0,\dots,\alpha_{n-1}\in F$. Fix any nonzero $\mathbb F_2$-linear map $\pi:F\to\mathbb F_2$, for example the first coordinate in a fixed $\mathbb F_2$-basis. For a seed

$$
\sigma=(a_0,\dots,a_{k-1})\in F^k
$$

define $G(\sigma)\in\{0,1\}^n$ by

$$
G(\sigma)_j=\pi\!\left(\sum_{r=0}^{k-1}a_r\alpha_j^r\right).
$$

**Claim.** If $\sigma$ is uniform in $F^k$, then for every $I\subseteq[n]$ with $|I|\le k$, the marginal $(G(\sigma)_j)_{j\in I}$ is uniform on $\{0,1\}^I$.

**Proof.** For each $j$ define the $\mathbb F_2$-linear functional $L_j(\sigma)=\pi(\sum_r a_r\alpha_j^r)$. We show any $|I|\le k$ of these are linearly independent. Suppose $\sum_{j\in I}c_jL_j=0$, with $c_j\in\mathbb F_2$. For every basis element $u\in F$ and every $r$, applying this identity to the seed with $a_r=u$ and all other coefficients $0$ gives

$$
\pi\!\left(u\sum_{j\in I}c_j\alpha_j^r\right)=0\quad\text{for all }u\in F.
$$

The pairing $(z,u)\mapsto\pi(zu)$ is nondegenerate, so $\sum_{j\in I}c_j\alpha_j^r=0$ for every $r=0,\dots,k-1$. Restricting to $r=0,\dots,|I|-1$ gives a Vandermonde system in the distinct $\alpha_j$'s, hence $c_j=0$ for all $j$. Thus the $L_j$'s are independent, and the corresponding output bits are independent unbiased bits. $\square$

The seed has $km\le 2k\ell=O(k\log n)$ bits.

To keep the implementation literal even if one reads the model as allowing randomness only in the query distribution, the tester obtains a fresh seed as follows: it makes

$$
\rho=\left\lceil \frac{km}{n}\right\rceil
$$

ignored uniformly random queries and concatenates their first $km$ bits. Since $k\le n$ and $m\le2\ell$,

$$
\rho\le \lceil 2\ell\rceil\le 3\ell .
$$

All other transitions described below are deterministic given the current state, the queried string, and its answer. If randomized state updates are allowed, these ignored loading queries can of course be omitted; the query bound below includes them.

---

### 2. The tester

Set

$$
R=\left\lceil 2^{k+2}\log_2(6n)\right\rceil,\qquad T=200.
$$

The tester has two phases.

#### Phase I: find candidate variables

Maintain a set $S$ of at most $k$ coordinate indices, initially empty. For each coordinate $i=0,\dots,n-1$, repeat up to $R$ times:

1. Load a fresh seed $\sigma\in F^k$ using the subprocedure above.
2. Query $x=G(\sigma)$, keeping $\sigma$ and $f(x)$.
3. Query $x\oplus e_i$.
4. If $f(x)\ne f(x\oplus e_i)$:
   - if $|S|=k$, enter **Reject**;
   - otherwise add $i$ to $S$ and move to the next coordinate.

If none of the $R$ trials for coordinate $i$ witnesses a difference, move to the next coordinate.

#### Phase II: consistency with $S$

Repeat $T$ times:

1. Query $x\sim U_n$; store $x_S\in\{0,1\}^{|S|}$ and $f(x)$.
2. Query $y\sim U_n$ conditioned on $y_S=x_S$.
3. If $f(x)\ne f(y)$, enter **Reject**.

If all $T$ trials pass, enter **Accept**.

The phases are implemented with explicit persistent counters; the counter is part of the memory count.

---

### 3. Correctness

#### 3.1 Completeness

Assume $f\in\mathcal J_k$. Let $R_0$ be the set of genuinely relevant coordinates of $f$, so $|R_0|\le k$. If $i\notin R_0$, then $f(x)=f(x\oplus e_i)$ for every $x$, so Phase I never adds $i$.

If $i\in R_0$, write $f(x)=h(x_{R_0})$. Since $i$ is relevant, there is an assignment $u$ to $R_0\setminus\{i\}$ for which $h(u,0)\ne h(u,1)$. Hence the uniform individual influence of $i$ satisfies

$$
\operatorname{Inf}_i(f)
=\Pr_{z}[h(z,0)\ne h(z,1)]
\ge 2^{-(|R_0|-1)}
\ge 2^{-(k-1)}.
$$

The event $f(G(\sigma))\ne f(G(\sigma)\oplus e_i)$ depends only on the coordinates in $R_0$, of which there are at most $k$. By the $k$-wise independence claim, for each trial

$$
\Pr_\sigma[f(G(\sigma))\ne f(G(\sigma)\oplus e_i)]
=\operatorname{Inf}_i(f)
\ge 2^{-(k-1)}.
$$

The $R$ trials for $i$ are independent, so the probability that $i$ is missed is at most

$$
(1-2^{-(k-1)})^R
\le 2^{-R2^{-(k-1)}}
\le 2^{-8\log_2(6n)}
=(6n)^{-8},
$$

using $1-p\le 2^{-p}$ for $0\le p\le1$. By a union bound over at most $n$ relevant coordinates, Phase I finds every relevant coordinate with probability at least

$$
1-n(6n)^{-8}> \frac23 .
$$

On that event $S=R_0$, so $f$ depends only on $S$, and every Phase II trial has $f(x)=f(y)$. Thus every $k$-junta is accepted with probability $>2/3$.

#### 3.2 Soundness

Assume $\operatorname{dist}(f,\mathcal J_k)\ge\varepsilon=1/100$. If Phase I rejects, we are done. Otherwise Phase II starts with some set $S$ satisfying $|S|\le k$. For every possible such $S$, the variation lemma gives

$$
\Pr_{x,y:\,y_S=x_S}[f(x)\ne f(y)]\ge \varepsilon .
$$

Condition on the entire transcript of Phase I and on the resulting $S$. The $T$ Phase II trials are independent, so the conditional probability that none of them finds a disagreement is at most

$$
(1-\varepsilon)^T\le \left(\frac{99}{100}\right)^{200}\le e^{-2}<\frac13 .
$$

Therefore the unconditional acceptance probability is $<1/3$, so the rejection probability is $>2/3$.

---

### 4. Resource bounds

Let $\ell=\log_2 n\ge1$.

#### Memory

We give one uniform encoding that covers all nonabsorbing states. Let $K=k\ell$. The state stores:
- a mode tag: at most $4$ bits;
- the partial/full seed: $km\le2K$ bits;
- the loading pointer $\lambda\in\{0,\dots,km\}$: $\lceil\log_2(km+1)\rceil\le4K$ bits;
- the current coordinate $i$: $m\le2K$ bits;
- the candidate list $S$: at most $km\le2K$ bits;
- its length $|S|$: $\lceil\log_2(k+1)\rceil\le K$ bits;
- one trial counter, reused in the two phases: since $R\le2^{k+5}\ell$ and $T$ is constant,
  $\lceil\log_2(\max\{R,T\}+1)\rceil\le8K$;
- a stored first-answer bit and, when needed, the string $x_S$: at most $K+1\le2K$ bits in a uniform field layout.

Even counting all these fields simultaneously gives at most $26K=26k\log_2 n$ bits. Hence certainly

$$
\le A k\log_2 n
$$

with $A=30$.

#### Queries

There are at most $nR$ Phase I trials. Each uses at most $\rho$ loading queries and two real queries, with

$$
\rho\le3\ell,\qquad R\le 2^{k+2}\log_2(6n)+1\le 2^{k+5}\ell .
$$

Thus Phase I uses at most

$$
nR(\rho+2)\le 5nR\ell
\le 160\,n\,2^k\,\ell^2
\le 160\,2^k n^3
$$

queries. Phase II uses $2T=400$ queries. For $n\ge2$, $k\ge1$,

$$
160\cdot 2^k n^3\le 2^{9k}n^4
\quad\text{and}\quad
400\le 2^{9k}n^4,
$$

so the total is at most

$$
2^{10k}n^4.
$$

Thus we may take $B=10$ and $C=4$, and $C$ is independent of $k$.

---

### Conclusion

There exist absolute constants $A,B,C>0$ — for example $A=30$, $B=10$, $C=4$ — and testers with at most $Ak\log_2 n$ persistent memory and at most $2^{Bk}n^C$ queries satisfying the required completeness and soundness. Therefore the answer to the question is **yes**.

#### References

- Eric Blais. **Testing juntas nearly optimally.** In *Proceedings of the 41st Annual ACM Symposium on Theory of Computing (STOC)*, pages 151–158, 2009. Proposition 2.3 is the variation lemma stated above.
- Clément Canonne, Xi Chen, William Pires, Toniann Pitassi, and Rocco Servedio. **The Space Complexity of Property Testing.** ECCC Report TR26-312, 2026. See Theorem 32 and Lemma 31 there for the $O(k\log n)$-space $n^{O(k)}$-query tester and the Boolean form of the variation lemma.

## Source

Clément Canonne, Xi Chen, William Pires, Toniann Pitassi, and Rocco A. Servedio, *The Space Complexity of Property Testing*, public STOC 2027 submission #895 (2026), Sections 1.2-1.4, PDF pp. 4-6; Theorem 32 and its proof, PDF p. 30; ECCC TR26-312.

[Submission PDF](https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/895.pdf) | [ECCC TR26-312](https://eccc.weizmann.ac.il/report/2026/312/)

Eric Blais, *Testing Juntas Nearly Optimally*, STOC 2009.

[Author PDF](https://www.cs.cmu.edu/~eblais/papers/TestingJuntas.pdf)
