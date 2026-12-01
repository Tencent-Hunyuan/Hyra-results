# Verified proof

[Back to knowledge](../../KNOWLEDGE.md#fact-9b5dcd962f8aaaa8)

<!-- hyra:body -->
Write $x=\widehat X$, $e_i=\|x-v_i\|_2$, and $L=\lceil\log_2(2N)\rceil$. For any Fourier vector $w$, $w^\vee(t)=\sum_\xi w(\xi)\chi_\xi(t)$; orthogonality gives $\mathbb E_{t\in G}|w^\vee(t)|^2=\|w\|_2^2$. Also, if $w$ is $q$-sparse, then $|w^\vee(t)|\le\|w\|_1\le\sqrt q\,\|w\|_2$ for every $t$.

The algorithm first sets $M=\lceil800kn^2/\eta^2\rceil$. This number and the following branch depend only on $G,k,n,\eta$, not on $x$ or on the candidate values. If $M\ge N$, query every point of $G$, compute $x$ directly from its defining formula, and return a candidate attaining $\min_i e_i$. This branch is deterministic, nonadaptive, uses $N=\min\{N,M\}$ queries, and succeeds with probability $1$. Its running time is bounded by $O(N^2\log N+nk\log N)$; since $N\le M$, this is at most $O((M^2+nkM)L^2)$.

Now suppose $M<N$. Choose $M$ independent uniform points $t_1,\dots,t_M\in G$ before reading any answer and query them (repetitions, if any, are queried as prescribed, giving at most $M<N$ queries). Sort the support of each $v_i$ and discard duplicate candidate vectors; if only one distinct vector remains, return it. Otherwise relabel the distinct vectors as $v_1,\dots,v_{n'}$, where $2\le n'\le n$. The discarded vectors have the same error as their retained representative, so this does not change $\min_i e_i$.

For $i\ne j$ among the retained candidates set

$$
r_i=x-v_i,\qquad d_{ij}=v_j-v_i,\qquad D_{ij}=\|d_{ij}\|_2>0,\qquad a_{ij}=e_j^2-e_i^2.
$$

Let $R_i=r_i^\vee$ and $D_{ij}^{\rm time}=d_{ij}^\vee$ be their time signals. For a queried point $t_b$, $R_i(t_b)=X(t_b)-v_i^\vee(t_b)$. Since $r_j=r_i-d_{ij}$,

$$
a_{ij}=\|d_{ij}\|_2^2-2\operatorname{Re}\langle r_i,d_{ij}\rangle.
$$

Define

$$
\zeta_{ij}(t)=\operatorname{Re}\!\left(R_i(t)\overline{D_{ij}^{\rm time}(t)}\right),
\qquad
\widehat a_{ij}=D_{ij}^2-\frac2M\sum_{b=1}^M\zeta_{ij}(t_b).
$$

By Parseval, $\mathbb E\zeta_{ij}=\operatorname{Re}\langle r_i,d_{ij}\rangle$, so $\mathbb E\widehat a_{ij}=a_{ij}$.

We prove that, except with probability at most $1/100$,

$$
|\widehat a_{ij}-a_{ij}|\le \eta D_{ij}e_i\qquad(\dagger)
$$

for every ordered pair of retained candidates. Fix $i\ne j$. If $e_i=0$, then $r_i=0$, hence $R_i(t)=0$ for every $t$, and $\widehat a_{ij}=a_{ij}$ deterministically. If $e_i>0$, note that $d_{ij}$ has support size at most $2k$. Thus for each $t$,

$$
|D_{ij}^{\rm time}(t)|^2\le 2kD_{ij}^2,
$$

and therefore

$$
\mathbb E[\zeta_{ij}(t)^2]\le \mathbb E|R_i(t)D_{ij}^{\rm time}(t)|^2
\le 2kD_{ij}^2\,\mathbb E|R_i(t)|^2
=2kD_{ij}^2e_i^2.
$$

The variance of the empirical mean of the $\zeta_{ij}(t_b)$'s is at most this quantity divided by $M$. Chebyshev gives

$$
\Pr\!\left[|\widehat a_{ij}-a_{ij}|>\eta D_{ij}e_i\right]
=\Pr\!\left[\left|\frac1M\sum_b\zeta_{ij}(t_b)-\mathbb E\zeta_{ij}\right|>\frac{\eta D_{ij}e_i}{2}\right]
\le \frac{2kD_{ij}^2e_i^2/M}{\eta^2D_{ij}^2e_i^2/4}
=\frac{8k}{M\eta^2}
\le \frac1{100n^2}.
$$

There are $n'(n'-1)<n^2$ ordered pairs, so a union bound proves $(\dagger)$.

On the event $(\dagger)$, use the score

$$
J_i=\max_{j\ne i}\frac{-\widehat a_{ij}}{D_{ij}},
$$

with the maximum over retained $j$; the denominators are positive. Return a retained candidate $\widehat v=v_{\hat j}$ with minimum score, breaking ties by index.

Let $i_*$ minimize $e_i$ among retained candidates. First, for $j\ne i_*$, $a_{i_*j}=e_j^2-e_{i_*}^2\ge0$, so by $(\dagger)$

$$
-\widehat a_{i_*j}\le -a_{i_*j}+|\widehat a_{i_*j}-a_{i_*}|
\le \eta D_{i_*j}e_{i_*},
$$

hence $J_{i_*}\le\eta e_{i_*}$.

Second, fix $i\ne i_*$. Applying $(\dagger)$ to the ordered pair $(i,i_*)$ gives

$$
-\widehat a_{ii_*}\ge -a_{ii_*}-\eta\|v_{i_*}-v_i\|_2e_i
=(e_i^2-e_{i_*}^2)-\eta\|v_{i_*}-v_i\|_2e_i.
$$

Since $i_*$ is a minimizer, $e_i\ge e_{i_*}$. Also

$$
\|v_{i_*}-v_i\|_2\le e_i+e_{i_*},
$$

so

$$
J_i\ge \frac{e_i^2-e_{i_*}^2}{\|v_{i_*}-v_i\|_2}-\eta e_i
\ge e_i-e_{i_*}-\eta e_i=(1-\eta)e_i-e_{i_*}.
$$

If the returned index is $i_*$, its error is the minimum. Otherwise, since $\hat j$ minimizes the score,

$$
(1-\eta)e_{\hat j}-e_{i_*}\le J_{\hat j}\le J_{i_*}\le\eta e_{i_*}.
$$

Thus

$$
e_{\hat j}\le \frac{1+\eta}{1-\eta}e_{i_*}.
$$

This is the asserted bound after undoing duplicate deletion. In the full-query branch the same conclusion holds deterministically by exact minimization.

It remains to check resources. In the sampling branch, computing all $v_i^\vee(t_b)$ costs $O(nMk\log N)$ operations: each character value is obtained with $O(d+a)=O(\log N)$ coordinate/exponent arithmetic, and $ad=\log_2N$. Support sorting costs $O(nk\log k\cdot d+n^2kd)$, which is bounded by $O((nkM+n^2k)L^2)$ because $M\ge k$. Pairwise empirical sums cost $O(n^2M)$, and norms/scores cost $O(n^2kL)$. Sampling and comparisons are absorbed by the same terms. In the full query branch, direct Fourier evaluation costs $O(N^2\log N)$, and $N\le M$, so it is absorbed by $O(M^2L^2)$. Therefore for an absolute constant $C_0$ the operation count is at most

$$
C_0\,(M^2+nkM+n^2M+n^2k)L^2
$$

on every execution. The query count is $N$ if $M\ge N$ and $M$ otherwise, hence at most $\min\{N,M\}$.

Finally, the location distribution in the sampling branch depends only on $G$ and $M$, and the full branch uses all of $G$. Thus all locations are fixed before answers are read, independently of $x$ and of the candidate values. This completes the proof.
<!-- hyra:end-body -->
