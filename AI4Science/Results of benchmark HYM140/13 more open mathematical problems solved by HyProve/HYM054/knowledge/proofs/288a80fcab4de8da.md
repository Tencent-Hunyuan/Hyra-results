# Verified proof

[Back to knowledge](../../KNOWLEDGE.md#fact-288a80fcab4de8da)

<!-- hyra:body -->
Let

$$
B=\sum_{\{k:a_k=\zeta\}}s_k .
$$

By hypothesis $B=1$. Since every $s_k\ge1$, this means that the set $\{k:a_k=\zeta\}$ consists of exactly one index $j$, and $s_j=1$.

Apply the active endpoint comparison fact $3f2caa6ca6c3e7d1$ to the admissible datum $P,m,s_k,a_k$, the branch $f$, and the boundary point $\zeta$. Its hypotheses are exactly the present ones. In its $B=1$ case it supplies an analytic branch $u$ of an admissible all-unit-circle datum with the same positive integers $N,m$, the same weights $s_1,\dots,s_N$, and total weight

$$
S_u=\sum_{k=1}^Ns_k=S,
$$

with the root $\zeta$ in position $j$ and all other roots on $\mathbb T\setminus\{\zeta\}$. Let $U$ and $E$ be the radial boundary functions of $u$ and $u'$. The cited fact gives

$$
E(\zeta)=D_f(\zeta),\qquad |U(\eta)|\le |F(\eta)|\quad(\eta\in\mathbb T).
$$

Moreover, because at least one original root is exterior, the same fact gives

$$
\|u\|_{\mathbb T}<\|f\|_{\mathbb T}.
$$

The weights of $u$ are the original weights $s_k$, and $s_j=1$ while all $s_k\ge1$; hence $\min_k s_k=1$. Therefore the normalized all-boundary upper bound $e4a32bea2487260c$ applies to this $u$. It yields existence and continuity of $U,E$ on $\mathbb T$, attainment of the relevant boundary norms, and

$$
\|u'\|_{\mathbb T}
=\max_{\eta\in\mathbb T}|E(\eta)|
\le
\frac{S}{2}\max_{\eta\in\mathbb T}|U(\eta)|
=
\frac{S}{2}\|u\|_{\mathbb T}.
$$

In particular, evaluating the maximum at $\eta=\zeta$ gives

$$
|D_f(\zeta)|
=
|E(\zeta)|
\le
\|u'\|_{\mathbb T}.
$$

Combining these inequalities and using $S>0$,

$$
2|D_f(\zeta)|
\le
2\|u'\|_{\mathbb T}
\le
S\|u\|_{\mathbb T}
<
S\|f\|_{\mathbb T}.
$$

This is the required strict estimate.
<!-- hyra:end-body -->
