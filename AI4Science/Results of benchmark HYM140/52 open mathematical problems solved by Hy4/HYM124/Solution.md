# HYM124 · A uniform rank-error bound for MultiQueues with arbitrary insertions

*HY4*

## Problem

Fix an integer $q\geq2$. A sequential MultiQueue consists of $q$ initially empty exact priority queues. All inserted keys are distinct real numbers. An insertion assigns its key to a uniformly random queue, independently of all previous random choices. A deletion samples two queue indices independently and uniformly from $[q]$, with replacement, and removes the smaller of the two queue minima. An empty queue has minimum $+\infty$; if both sampled queues are empty, fresh pairs are sampled until at least one is nonempty. If the same nonempty queue is sampled twice, exactly its minimum is removed.

An oblivious adversary fixes a finite operation sequence, including all inserted keys, before any random choices. Every prefix has at least as many insertions as deletions, and a deletion is called only when the whole MultiQueue is nonempty. Newly inserted keys may be smaller than keys removed earlier. Let $R_j$ be the number of keys currently stored that are strictly smaller than the key returned by the $j$th deletion, measured immediately before that deletion.

Prove or refute the existence of an absolute constant $C$ such that, for every $q$, every such operation sequence, and every deletion index $j$,

$$
\mathbb E[R_j]\leq Cq\log(2q).
$$

The bound must be independent of both the sequence length and the number of stored keys. The expectation is over insertions' queue assignments and deletions' samples. A refutation must give a family for which $\mathbb E[R_j]/(q\log(2q))$ is unbounded. No concurrency, stale observations, or adaptively chosen future operations are included.

## Solution

### Literature context

The closest published analyses do not cover the stated model.

* Alistarh, Kopinsky, Li and Nadiradze, *The Power of Choice in Priority Scheduling* (PODC 2017; arXiv:1706.04178; DOI:10.1145/3087801.3087810), prove $O(q)$ expected deletion rank and $O(q\log q)$-type bounds for the pure two-choice case, but only for their technical **prefixed** executions. That condition is different from the problem’s prefix-balance condition: it requires, except negligibly, that deletions do not inspect empty queues and that no deletion precedes a later insertion of a smaller key in the same queue. The construction below violates both features with non-negligible probability.
* Walzer and Williams, *A Simple yet Exact Analysis of the MultiQueue* (ESA 2025; arXiv:2410.08714; DOI:10.4230/LIPIcs.ESA.2025.85), analyze a deletion-only infinite initial partition. They explicitly state that their method does not directly apply when insertions of arbitrary keys occur after deletions.
* Williams and Sanders, *The MultiQueue: A Simple and Fast Relaxed Concurrent Priority Queue* (ACM TOPC 12(4), 2025; DOI:10.1145/3771738), state that a general quality analysis remains open.

The proof below is self-contained. The only standard external fact used is the finite-state convergence theorem: an irreducible aperiodic finite Markov chain converges to its unique stationary distribution (see, e.g., J. R. Norris, *Markov Chains*, Cambridge University Press, 1997, §1.8). Its hypotheses are verified explicitly for the small Markov chains below.

---

### 1. The counterexample family

It is enough to take $q=2$. Label the queues $0$ and $1$.

Fix integers $n\ge 2$ and $L\ge 1$. The operation sequence is:

1. Insert keys $1,2,\ldots,n$.
2. For $\ell=1,\ldots,L$, insert key $-\ell$, then perform one deletion.
3. Perform one final deletion, and study $R_{L+1}$ at this final deletion.

The keys and operations are fixed before any random choices, so the adversary is oblivious. The sequence is prefix-balanced: after the first $n$ insertions the stored size is $n$; in each parenthesized cycle an insertion raises the stored size from $n$ to $n+1$, and the following deletion returns it to $n$. Thus every call to a deletion sees a nonempty MultiQueue. After the final deletion the stored size is $n-1\ge0$, so all operation prefixes still have at least as many insertions as deletions.

This sequence uses repeated insertions of new global minima. That is allowed by the problem and is the source of the lower bound.

Let $W_t\in\{0,1\}^n$ be the binary word of queue labels of the $n$ stored items, sorted by increasing key, after $t$ cycles of “insert $-\ell$, then delete.” Thus $W_0$ is an iid uniform binary word. We are interested in the expected rank error of one additional deletion from $W_L$.

---

### 2. One cycle has a very simple kernel

For $c\in\{0,1\}$ and a word $w=(w_1,\ldots,w_n)$, define $F_c(w)$ as follows: if $w$ contains at least one letter $1-c$, change the first occurrence of $1-c$ to $c$; if $w$ is the constant word $c^n$, set $F_c(w)=w$.

Consider one cycle starting from $w$, and let $C\in\{0,1\}$ be the random queue chosen by the new global minimum.

After inserting $C$, the new word is $Cw$.

* If $w$ contains $1-C$, then both queues are nonempty. The minimum of queue $C$ is the newly inserted key and is the global minimum; the minimum of queue $1-C$ is the first occurrence of $1-C$ in $w$. The deletion samples two queues with replacement. It returns the newly inserted key unless both samples equal $1-C$, which has probability $1/4$. Therefore

  $$
  W_{t+1}=
  \begin{cases}
  w,&\text{with probability }3/4,\\
  F_C(w),&\text{with probability }1/4.
  \end{cases}
  $$

* If $w=C^n$, then only queue $C$ is nonempty after the insertion. The deletion resampling rule returns the newly inserted minimum with probability $1$, and $F_C(w)=w$, so the same display is valid as a distributional statement.

Averaging over $C\in\{0,1\}$, one cycle has transition kernel

$$
T=\frac34 I+\frac18F_0+\frac18F_1. \tag{1}
$$

---

### 3. Prefix color counts converge to uniform

For $1\le r\le n$, let

$$
Z_t^{(r)}=\sum_{i=1}^r (W_t)_i
$$

be the number of $1$’s among the first $r$ positions of the active word.

From (1), $Z_t^{(r)}$ is itself a Markov chain on $\{0,1,\ldots,r\}$. Indeed, $F_0$ decreases $Z^{(r)}$ by $1$ exactly when the prefix contains a $1$; otherwise it leaves $Z^{(r)}$ unchanged. Similarly, $F_1$ increases $Z^{(r)}$ by $1$ exactly when the prefix contains a $0$; otherwise it leaves $Z^{(r)}$ unchanged. Hence, for $0<z<r$,

$$
\Pr(z\to z-1)=\frac18,\qquad
\Pr(z\to z+1)=\frac18,\qquad
\Pr(z\to z)=\frac34.
$$

At the boundaries,

$$
\Pr(0\to1)=\frac18,\quad \Pr(0\to0)=\frac78,
$$

and

$$
\Pr(r\to r-1)=\frac18,\quad \Pr(r\to r)=\frac78.
$$

This chain is finite and irreducible, since every neighboring pair communicates with probability $1/8$. It is aperiodic, since it has positive holding probabilities at every state. Its transition matrix is symmetric and stochastic, so the uniform distribution on $\{0,\ldots,r\}$ is stationary. By the finite-state Markov chain convergence theorem,

$$
Z_t^{(r)}\Rightarrow \operatorname{Unif}\{0,1,\ldots,r\}
\qquad(t\to\infty). \tag{2}
$$

In particular,

$$
\lim_{t\to\infty}\Pr\!\left(Z_t^{(r)}\in\{0,r\}\right)=\frac{2}{r+1}. \tag{3}
$$

---

### 4. Rank error of the final deletion

Let

$$
\rho(w)=\mathbb E[\text{rank error of one additional deletion}\mid W_t=w].
$$

For a binary word $w$, let

$$
M_r(w)=\mathbf 1\{w_1=\cdots=w_r\},
$$

i.e. $M_r(w)=1$ exactly when $Z^{(r)}\in\{0,r\}$.

If $w$ is not monochromatic and its initial constant run has length $d<n$, then $M_r(w)=1$ for $r\le d$ and $M_r(w)=0$ for $r>d$. Also $M_n(w)=0$. The next deletion returns the head of the opposite queue only when both sampled queue indices name that opposite queue, which has probability $1/4$; in every other case it returns the global minimum and has rank error $0$. Thus

$$
\rho(w)=\frac d4.
$$

If $w$ is monochromatic, $M_r(w)=1$ for all $1\le r\le n$ and $M_n(w)=1$. The resampling rule always deletes from the single nonempty queue, so its minimum is the global minimum and

$$
\rho(w)=0.
$$

Both cases are summarized by the exact identity

$$
4\rho(w)=\sum_{r=1}^n M_r(w)-nM_n(w). \tag{4}
$$

Taking expectations, using (3), and then letting $t=L\to\infty$,

$$
\begin{aligned}
\lim_{L\to\infty}\mathbb E\bigl[\rho(W_L)\bigr]
&=\frac14\left(
\sum_{r=1}^n \frac{2}{r+1}
-
n\frac{2}{n+1}
\right)\\
&=\frac14\left(
2(\mathcal H_{n+1}-1)-\frac{2n}{n+1}
\right)\\
&=\frac{\mathcal H_n}{2}-1+\frac{1}{n+1},
\end{aligned} \tag{5}
$$

where $\mathcal H_n=\sum_{i=1}^n 1/i$.

The right-hand side tends to infinity as $n\to\infty$, since

$$
\frac{\mathcal H_n}{2}-1+\frac{1}{n+1}
=\frac12\log n+O(1).
$$

---

### 5. Passing from the limit to finite operation sequences

For each fixed $n$, the convergence in (5) is convergence of a finite Markov chain functional. Therefore, for any $A>0$, choose $n$ so large that

$$
\ell_n:=\frac{\mathcal H_n}{2}-1+\frac{1}{n+1}>2A.
$$

Then choose a finite $L=L(n,A)$ large enough that

$$
\mathbb E[\rho(W_L)]>A.
$$

This is possible by (5).

The operation sequence constructed in Section 1 with this $n$ and $L$ is finite and satisfies all hypotheses of the problem. Its final deletion has index $j=L+1$, and

$$
\mathbb E[R_j]=\mathbb E[\rho(W_L)]>A.
$$

Since $q=2$, the proposed bound would require

$$
\mathbb E[R_j]\le Cq\log(2q)=2C\log 4,
$$

with a fixed constant $C$. Taking $A$ arbitrarily large gives

$$
\sup_{\text{valid sequences},j}
\frac{\mathbb E[R_j]}{q\log(2q)}=\infty.
$$

Therefore the asserted absolute constant $C$ does **not** exist. ∎

## Source

Stefan Walzer and Marvin Williams, *A Simple yet Exact Analysis of the MultiQueue*, ESA 2025, LIPIcs 351, Article 85, pp. 85:1-85:14, Sections 1-2, Theorem 3, and Section 5 (PDF p. 12).

[Publisher PDF](https://drops.dagstuhl.de/storage/00lipics/lipics-vol351-esa2025/LIPIcs.ESA.2025.85/LIPIcs.ESA.2025.85.pdf) | [DOI:10.4230/LIPIcs.ESA.2025.85](https://doi.org/10.4230/LIPIcs.ESA.2025.85)

Marvin Williams and Peter Sanders, *Engineering MultiQueues: Fast Relaxed Concurrent Priority Queues*, arXiv:2504.11652 (2025), Section 5.2.

[arXiv:2504.11652](https://arxiv.org/abs/2504.11652)
