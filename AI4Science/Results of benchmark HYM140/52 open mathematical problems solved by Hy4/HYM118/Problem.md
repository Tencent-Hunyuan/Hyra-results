# 118. Improved utility for efficient private vector release with logarithmic randomness

## Problem

For every integer $d\geq2$ and rational $0<\varepsilon\leq1$, construct a uniform randomized algorithm $A_{d,\varepsilon}$ taking a rational vector $v\in\mathbb Q^d$ and returning a rational vector $Y$. Require pure metric differential privacy: for all $v,v'\in\mathbb Q^d$ with $\|v-v'\|_\infty\leq1$ and every set $E\subseteq\mathbb Q^d$,

$$
\Pr[A_{d,\varepsilon}(v)\in E]\leq e^\varepsilon\Pr[A_{d,\varepsilon}(v')\in E].
$$

For an absolute constant $C$, uniformly over $d,\varepsilon,v$, require

$$
\mathbb E\|Y-v\|_\infty\leq C\frac{d\sqrt{\log(2d)}}{\varepsilon},\qquad \mathbb E[\text{number of independent unbiased random bits used}]\leq C\log(2d).
$$

The algorithm must halt almost surely and have expected bit-operation running time polynomial in $d$, the binary encoding lengths of $v$ and $\varepsilon$, and $1/\varepsilon$. It receives no free public randomness or ideal continuous random sample. This gives a pure $\varepsilon$-DP mechanism for every rational-valued statistic whose change on neighboring datasets has $\ell_\infty$ norm at most one, by first evaluating the statistic and then applying $A_{d,\varepsilon}$. The target is the stated square-root logarithmic loss; it does not require optimal $O(d/\varepsilon)$ error.

## Source

Surendra Ghentiyala, Pritish Kamath, Ravi Kumar, and Pasin Manurangsi, *Overcoming the Randomness-Utility Trade-off in Answering Differentially Private Linear Queries*, public STOC 2027 submission #514 (2026), Theorem 1.1 and Section 4; Theorem 5.1, PDF p. 18; Lemma 5.9, PDF pp. 23-24; Section 6, PDF p. 24; arXiv:2609.02880.

[Submission PDF](https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/514.pdf) | [arXiv:2609.02880](https://arxiv.org/abs/2609.02880)
