# 124. A uniform rank-error bound for MultiQueues with arbitrary insertions

## Problem

Fix an integer $q\geq2$. A sequential MultiQueue consists of $q$ initially empty exact priority queues. All inserted keys are distinct real numbers. An insertion assigns its key to a uniformly random queue, independently of all previous random choices. A deletion samples two queue indices independently and uniformly from $[q]$, with replacement, and removes the smaller of the two queue minima. An empty queue has minimum $+\infty$; if both sampled queues are empty, fresh pairs are sampled until at least one is nonempty. If the same nonempty queue is sampled twice, exactly its minimum is removed.

An oblivious adversary fixes a finite operation sequence, including all inserted keys, before any random choices. Every prefix has at least as many insertions as deletions, and a deletion is called only when the whole MultiQueue is nonempty. Newly inserted keys may be smaller than keys removed earlier. Let $R_j$ be the number of keys currently stored that are strictly smaller than the key returned by the $j$th deletion, measured immediately before that deletion.

Prove or refute the existence of an absolute constant $C$ such that, for every $q$, every such operation sequence, and every deletion index $j$,

$$
\mathbb E[R_j]\leq Cq\log(2q).
$$

The bound must be independent of both the sequence length and the number of stored keys. The expectation is over insertions' queue assignments and deletions' samples. A refutation must give a family for which $\mathbb E[R_j]/(q\log(2q))$ is unbounded. No concurrency, stale observations, or adaptively chosen future operations are included.

## Source

Stefan Walzer and Marvin Williams, *A Simple yet Exact Analysis of the MultiQueue*, ESA 2025, LIPIcs 351, Article 85, pp. 85:1-85:14, Sections 1-2, Theorem 3, and Section 5 (PDF p. 12).

[Publisher PDF](https://drops.dagstuhl.de/storage/00lipics/lipics-vol351-esa2025/LIPIcs.ESA.2025.85/LIPIcs.ESA.2025.85.pdf) | [DOI:10.4230/LIPIcs.ESA.2025.85](https://doi.org/10.4230/LIPIcs.ESA.2025.85)

Marvin Williams and Peter Sanders, *Engineering MultiQueues: Fast Relaxed Concurrent Priority Queues*, arXiv:2504.11652 (2025), Section 5.2.

[arXiv:2504.11652](https://arxiv.org/abs/2504.11652)
