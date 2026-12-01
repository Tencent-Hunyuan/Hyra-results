# HYM128 · Space-optimal constant-pass approximate maximum weighted matching

*HY4*

## Problem

Let $G=(V,E)$ be an arbitrary finite simple undirected graph on $n\ge2$ vertices. Every edge has a nonnegative integer weight represented using at most $c_0\log_2(n+2)$ bits, for a fixed constant $c_0$. Edges and their weights form an arbitrary-order insertion-only stream, which can be scanned repeatedly. A matching consists of pairwise vertex-disjoint edges; let $\mathrm{OPT}$ be the maximum total matching weight.

Design a uniform algorithm which, for every such graph and every rational $0<\varepsilon<1/2$, returns a matching $M$ satisfying

$$
w(M)\ge(1-\varepsilon)\mathrm{OPT}
$$

with probability at least $2/3$, while using at most $C\varepsilon^{-a}$ passes and

$$
C n\varepsilon^{-b}\log_2(n+2)\quad\text{bits of working memory}
$$

for absolute constants $a,b,C>0$ (allowed to depend on the fixed input convention $c_0$). Require total computation polynomial in the input size and $1/\varepsilon$.

All state counts toward memory, including retained edges, identifiers, random seeds, auxiliary certificates, and any stored output matching. There is no uncharged external storage. The pass bound must be independent of $n$: factors $\log n$ and $\log W$, where $W$ is the maximum edge weight, cannot be hidden in it.

## Solution

### Theorem

Fix $c_0$. There are absolute constants $a,b,C$ (depending on $c_0$ if desired) such that, for every $n\ge 2$, every graph on $n$ vertices whose positive edge weights are integers with at most $c_0\log_2(n+2)$ bits, and every rational $0<\varepsilon<1/2$, the algorithm below returns a matching $M$ with

$$
w(M)\ge (1-\varepsilon)\mathrm{OPT}
$$

with probability $1$ (hence at least $2/3$), using at most $C\varepsilon^{-a}$ insertion-only passes and at most $Cn\varepsilon^{-b}\log_2(n+2)$ bits, including all retained edges, identifiers, auxiliary state, and the output matching. Total work is polynomial.

The algorithm is deterministic.

---

### 1. External ingredients

We use three known results.

#### 1.1 A weight-dependent semi-streaming MWM algorithm with space proportional to $\mu(G)$

Chen [Chen26, Lemma 4.4] proves the following. For an $n$-vertex graph with positive integer weights in $[1,W]$, for every $0<\alpha<1/2$, there is a deterministic multi-pass insertion-only streaming algorithm running on arbitrary edge order that outputs a $(1-\alpha)$-approximate maximum weight matching using

$$
O\!\left(\frac{\log W}{\alpha^2}\right)\quad\text{passes}
$$

and

$$
O\!\left(\mu(G)\,\frac{\log W}{\alpha^2}\,\log n\right)\quad\text{bits},
$$

where $\mu(G)$ is the maximum cardinality of a matching in $G$. The proof gives polynomial local computation: kept supports have $O_\alpha(\mu(G)\log W)$ edges, one-pass subroutines are polynomial, and numerical dual evaluations use $O(\log(W/\alpha))$-bit fixed-point arithmetic [Chen26, Section 4.1, especially Lemmas 4.2–4.4].

This is stronger than Chen’s final theorem for $W=n^{O(1)}$ in the way we need: we shall apply it after rescaling internally so that $\log W=O_\varepsilon(1)$.

#### 1.2 Matching composition

We use Bernstein–Chen–Dudeja–Langley–Sidford–Tu’s Matching Composition Lemma [BCD+25, Lemma 3.2].

Let $0<\eta\le 1/6$, and consider a $\delta$-wide weight partition $J_i=[\ell_i,r_i)$ (so $r_i/\ell_i=\delta$, after reversing indices if necessary). Define the padded interval

$$
I_i=[\eta\ell_i,r_i/\eta).
$$

If $M_i$ is an arbitrary $(1-\eta)$-approximate MWM on $G[I_i]$ for every $i$, then

$$
\mu_w\!\left(\bigcup_i M_i\right)
\ge
\left(1-O\!\left(\eta\log_\delta(1/\eta)\right)\right)\mu_w(G).
$$

When $\delta=\Theta(\eta^{-3})$, the error is $O(\eta)$.

The statement assumes positive weights only; zero-weight edges may be discarded. The lemma is stated for finite partitions and graphs with no edges outside the listed intervals; we shall explicitly point out when that is the case.

#### 1.3 Exact offline MWM in the small-$n$ branch

When $n$ is small compared with $1/\varepsilon$, we store the whole graph and run Edmonds’ exact maximum weight matching algorithm. A standard implementation (Edmonds; see also Gabow [Gab18]) runs in polynomial time and $O(n^2)$ working memory on a stored $n$-vertex graph plus its edges. This is only used when $n^2\le O_\varepsilon(n)$, so it fits the target bit bound.

---

### 2. Parameters

If $c_0=0$, every edge weight is $0$; return $\varnothing$ immediately. Assume $c_0>0$.

Let $K=2^s$ be a sufficiently large absolute power of two, to be chosen from the hidden constant in the composition lemma. Given $\varepsilon$, choose a dyadic number

$$
\theta=2^{-k}
\quad\text{such that}\quad
\frac{\varepsilon}{2K}\le \theta\le \frac{\varepsilon}{K}.
$$

For an explicit space bound in this preprocessing, read the positive binary numerator and denominator of the public rational parameter in parallel from their most significant bits, with an end marker on each input. Record their first unequal normalized significand bit, interpreting missing trailing bits as zeros. After the numerator ends, count the remaining denominator digits. If the length difference is $d$, then $k=d+s$ when the numerator significand is at least the denominator significand, and $k=d+s+1$ otherwise. This gives the stated dyadic bounds using a comparison flag and $O(\log(d+2))$ working bits, regardless of the length of the common prefix.

Thus $\theta^{-1}=O(\varepsilon^{-1})$, and storing $k$ costs $O(\log(1/\varepsilon))$ bits; only $k$, not the original rational representation of $\varepsilon$, is retained after this choice. We will ensure $K$ is large enough that all losses below sum to at most $\varepsilon$.

Set

$$
D=\theta^{-3},
\qquad
T=\left\lceil \frac{16n}{\theta}\right\rceil .
$$

Let $W_\mathrm{base}$ be the next power of two larger than $100D/\theta^3=100\theta^{-6}$.

Let $q=\lceil 1/c_0\rceil$. If

$$
n\le 2W_\mathrm{base}^{\,q}+2,
$$

then the algorithm goes to the small-$n$ branch: scan the stream once, store all edges, run exact offline MWM, and return. Since $n^2=O(nW_\mathrm{base}^{q})=O(n\theta^{-6q})=O(n\varepsilon^{-6q})$, this branch uses $O(n\varepsilon^{-6q}\log n)$ bits and one pass.

Henceforth assume $n>2W_\mathrm{base}^{q}+2$. Then

$$
n^{c_0}>W_\mathrm{base},
$$

because $n>2W_\mathrm{base}^{1/c_0}$ is implied by $n>2W_\mathrm{base}^{\lceil1/c_0\rceil}$. This guarantees that the internally rescaled classes below have maximum weight at most $n^{c_0}$, matching the convention under which [Chen26, Lemma 4.4] is stated.

---

### 3. Weight classes and estimates

Use one pass to find the maximum positive weight $W$. If there is no positive edge, return $\varnothing$.

To avoid boundary ties, put

$$
U=W+\tfrac12 .
$$

Since $W$ is an integer and $D,\theta^{-1}$ are powers of two, no integer weight lies exactly on a boundary $U/D^i$. Define, indexed from high weights to low weights,

$$
J_i=\left[\frac{U}{D^{i+1}},\frac{U}{D^i}\right)
\qquad (i\ge0).
$$

This is $D$-wide. Let

$$
L_i=\frac{\theta U}{D^{i+1}},
\qquad
R_i=\frac{U}{\theta D^i},
\qquad
I_i=[L_i,R_i).
$$

Thus $I_i$ is the $\theta$-padding of $J_i$.

Let $L$ be the largest $i$ with $R_i\ge 1$. Since $R_{L+1}<1$, no positive integer edge lies in any $I_i$ with $i>L$. Also $L_L<1$, so $I_L$ covers all remaining positive weights.

Every positive edge $e$ with weight $w$ lies in at least one $I_i$, $0\le i\le L$: choose the largest $i$ with $R_i\ge w$. Then $R_{i+1}<w$, so $R_i<Dw$, and

$$
L_i=\frac{\theta^2}{D}R_i < \theta^2 w < w .
$$

Moreover, the number of padded classes containing one edge is at most

$$
\log_D\!\left(\frac{D}{\theta^2}\right)+3=O(1),
$$

because membership $w\in I_i$ implies

$$
\frac{\theta U}{Dw}\le D^i\le \frac{U}{\theta w}.
$$

Since $L=O_{c_0}(\log n)$, a table with one bit per vertex/class costs $O(c_0 n\log n)$ bits.

#### Estimation pass

Run one pass over the stream. Maintain a bit $b(v,i)$ for every vertex $v$ and class $i\in\{0,\dots,L\}$, initially 0, and counters $g_i$. When an edge $e=uv$ of positive weight arrives, enumerate the $O(1)$ classes $i$ containing $e$. For each such $i$, if $b(u,i)=b(v,i)=0$, set both bits to 1 and increment $g_i$.

For class $i$, this is exactly the greedy maximal matching algorithm on $G[I_i]$. Thus, if

$$
a_i:=\mu(G[I_i]),
$$

then

$$
\frac{a_i}{2}\le g_i\le a_i .
\tag{3.1}
$$

After this pass, discard the bit table; keep only the counters.

Choose the first index $s$ such that

$$
\sum_{i=0}^{s} g_i \ge T,
$$

if such an $s\le L$ exists. If no such index exists, set $s:=L$ for notation. If either no such index existed or the first such index was $s=L$, we are in the **all-classes case**: take all classes $0,\dots,L$ and go to the full-composition case below. Otherwise we are in the **prefix case**: $s<L$, we take classes $0,\dots,s$, and

$$
\sum_{i=0}^{s}g_i < T+\frac n2 ,
\tag{3.2}
$$

because $g_s\le n/2$.

---

### 4. Running the small-aspect subroutine on selected classes

We now discard all classes $i>s$, except possibly one boundary class described below.

For each selected class $i\le s$, we run Chen’s algorithm on

$$
H_i:=G[I_i].
$$

The actual weights may be large, so we internally rescale. Let

$$
\rho_i=\frac{\theta L_i}{100}
$$

and, for $e\in H_i$, define

$$
\widehat w_i(e)
=
\left\lfloor \frac{w(e)}{\rho_i}\right\rfloor .
\tag{4.1}
$$

All comparisons and floors are exact rational computations: $\theta$ is dyadic and $U=W+1/2$. Since $D=\theta^{-3}$,

$$
1\le \widehat w_i(e)
\le
\frac{R_i}{\rho_i}+1
\le
\frac{100D}{\theta^3}+1
\le W_\mathrm{base}.
\tag{4.2}
$$

Thus the rescaled graph satisfies the hypotheses of Chen’s lemma with $W=W_\mathrm{base}\le n^{c_0}$.

Run Chen’s lemma with accuracy $\theta/2$ on each selected $H_i$ in parallel. The resulting matching is denoted $M_i$.

We claim $M_i$ is a $(1-\theta)$-approximate MWM for $H_i$ under the original weights. Indeed, for any matching $N\subseteq H_i$, since every edge of $H_i$ has weight at least $L_i$,

$$
\rho_i\widehat w_i(N)
\le w(N)
\le \rho_i\widehat w_i(N)+\rho_i|N|
\le \rho_i\widehat w_i(N)+(\theta/100)w(N),
$$

so

$$
\rho_i\widehat w_i(N)\ge (1-\theta/100)w(N).
\tag{4.3}
$$

Applying Chen to $\widehat w_i$ gives $\widehat w_i(M_i)\ge(1-\theta/2)\widehat{\mathrm{OPT}}_i$. With (4.3),

$$
w(M_i)
\ge \rho_i\widehat w_i(M_i)
\ge (1-\theta/2)\rho_i\widehat w_i(N^*)
\ge (1-\theta/2)(1-\theta/100)w(N^*),
$$

where $N^*$ is an original-weight MWM of $H_i$. For $\theta<1/2$, the product is at least $1-\theta$. Thus every $M_i$ is $(1-\theta)$-approximate in original weights.

#### Boundary class

This paragraph is used only in the case $s<L$. Let

$$
G^+:=G[\,w\ge L_s\,],
\qquad
G^-:=G[\,w<L_s\,].
$$

For the composition lemma on $G^+$, the padded interval for $J_{s+1}$ contributes only

$$
H^\star:=G^+[I_{s+1}]
=
G[\,L_s\le w<R_{s+1}\,].
$$

We run one additional Chen copy on $H^\star$, using lower scale $\lambda=L_s$ in the same rescaling formula (4.1). Since

$$
\frac{R_{s+1}}{L_s}=\frac1{\theta^2},
$$

the rescaled maximum is at most $100/\theta^3\le W_\mathrm{base}$, and the same proof shows that the output $M^\star$ is a $(1-\theta)$-MWM of $H^\star$ in original weights.

All class copies are run in parallel. Chen’s algorithm is a finite state machine whose next action is either local computation on stored support or one stream pass. At each global pass we advance every unfinished copy through local computation until it requests a scan, then scan the original stream once and feed each edge only to the $O(1)$ copies whose interval contains it. A copy that has already finished ignores further scans. The total number of global passes is the maximum of the individual pass bounds.

---

### 5. Composition and final matching

There are two cases.

#### Case 1: all classes are selected

Then $s=L$ or no threshold was reached. No positive edge lies outside $I_0\cup\cdots\cup I_L$, because $R_{L+1}<1$. Applying the Matching Composition Lemma directly to $G$ with the $D$-wide partition $J_0,\dots,J_L$ and outputs $M_i$ gives

$$
\mu_w\!\left(\bigcup_{i=0}^{L}M_i\right)
\ge
(1-O(\theta))\mathrm{OPT}.
\tag{5.1}
$$

With $D=\theta^{-3}$, the $O(\theta\log_D(1/\theta))$ term is $O(\theta)$.

#### Case 2: $s<L$

We apply composition to $G^+$, not to $G$. The partition $J_0,\dots,J_s,J_{s+1}$ is $D$-wide after reversing indices. For $G^+$:

- for $i\le s$, $G^+[I_i]=G[I_i]=H_i$;
- $G^+[I_{s+1}]=H^\star$;
- for $i\ge s+2$, $G^+[I_i]=\varnothing$, because

  $$
  R_{s+2}=\frac{U}{\theta D^{s+2}}
  =L_s\cdot\frac1{\theta^2D}
  <L_s .
  $$

Thus the outputs $M_0,\dots,M_s,M^\star$ meet the hypotheses of the composition lemma on $G^+$. Hence

$$
\mu_w\!\left(\bigcup_{i=0}^{s}M_i\cup M^\star\right)
\ge
(1-O(\theta))\mu_w(G^+).
\tag{5.2}
$$

We now show that ignoring $G^-$ is cheap. Let $S=\sum_{i=0}^{s}a_i$. By selection and (3.1),

$$
S\ge \sum_{i=0}^{s}g_i\ge T.
\tag{5.3}
$$

Let

$$
B:=\max_{0\le i\le s} L_i a_i .
$$

Each $H_i$ has all weights at least $L_i$, so $\mu_w(G^+)\ge B$. Also $L_i=L_0/D^i$, hence $a_i\le B/L_i$, and therefore

$$
T\le S
\le
\sum_{i=0}^{s}\frac{B}{L_i}
=
\frac{B}{L_0}\sum_{i=0}^{s}D^i
\le
\frac{B}{L_0}\cdot\frac{D^{s+1}}{D-1}.
$$

Thus

$$
B\ge
\frac{T L_0(D-1)}{D^{s+1}}.
$$

Every edge of $G^-$ has weight $<L_s=L_0/D^s$, so

$$
\mu_w(G^-)\le \frac n2 L_s
=\frac{nL_0}{2D^s}.
$$

Therefore

$$
\frac{\mu_w(G^-)}{\mu_w(G^+)}
\le
\frac{\mu_w(G^-)}{B}
\le
\frac{nL_0}{2D^s}
\cdot
\frac{D^{s+1}}{T L_0(D-1)}
=
\frac{nD}{2T(D-1)}
\le
\frac nT
\le
\frac{\theta}{16}.
\tag{5.4}
$$

Consequently

$$
\mu_w(G^+)
\ge
\frac{1}{1+\theta/16}\,\mathrm{OPT}.
\tag{5.5}
$$

Combining (5.2) and (5.5),

$$
\mu_w\!\left(\bigcup_{i=0}^{s}M_i\cup M^\star\right)
\ge
\frac{1-O(\theta)}{1+\theta/16}\,\mathrm{OPT}.
$$

Choosing $K$ large enough in the definition of $\theta$ makes this at least $(1-\varepsilon)\mathrm{OPT}$. Case 1 is identical with $G^+=G$.

Finally, to output an actual matching, run exact offline MWM on the stored union $\mathcal U$ of the produced $M_i$’s (and $M^\star$ if present). The union has

$$
|\mathcal U|
\le \sum_{i\le s}\mu(H_i)+\mu(H^\star)
$$

edges. This is small enough to store explicitly, and the exact offline computation returns a matching of weight $\mu_w(\mathcal U)$, which by the inequalities above is the required approximation. In the all-selected case the same conclusion holds from (5.1).

For exact offline MWM we may use the standard strong-polynomial Edmonds/Gabow implementation. In the large branch the stored union has $O(n/\theta)$ edges, so Gabow’s $O(n+m)$-word implementation fits within the target $O_\varepsilon(n\log n)$ bit bound; see [Gab18], where the space is explicitly $O(m)$. In the small branch we already have $O(n^2)$ stored, which is allowed by definition of that branch.

---

### 6. Resource bounds

#### 6.1 Passes

The small branch uses one pass.

In the large branch:

- one pass to find $W$;
- one pass for the greedy estimates $g_i$;
- parallel runs of Chen’s lemma with accuracy $\theta/2$ and rescaled maximum $W_\mathrm{base}=128\theta^{-6}$.

By Chen’s lemma, the last step uses

$$
O\!\left((\theta/2)^{-2}\log W_\mathrm{base}\right)
=
O\!\left(\theta^{-2}\log(1/\theta)\right)
$$

passes. Absorbing $\log(1/\theta)\le \theta^{-1}$ for $\theta<1/2$, and $\theta^{-1}=O(\varepsilon^{-1})$, the total pass bound is

$$
O(\varepsilon^{-3}).
$$

Thus $a=3$ suffices.

#### 6.2 Space

The estimation table has $n(L+1)$ bits. Since $W\le (n+2)^{c_0}$ and $D=\theta^{-3}$,

$$
L=O\!\left(\frac{\log W}{\log D}\right)
=O_{c_0}(\log n).
$$

For $\theta<1/2$, $\log D\ge 3$, so the table is $O(c_0 n\log n)$ bits.

Let $A=\sum_{i\in S}a_i$ be the total cardinality matching number of selected padded classes. If the threshold was not reached, then by greediness $A\le 2T$. If it was reached at $s$, then by (3.2) and (3.1),

$$
A\le 2\sum_{i=0}^{s}g_i < 2T+n.
$$

The boundary class has matching number at most $a_s\le A$. Hence the total matching number over all Chen instances is at most

$$
2A \le 4T+2n = O(n/\theta).
\tag{6.1}
$$

Chen’s space per instance is

$$
O\!\left(\mu(H)\,\theta^{-2}\log W_\mathrm{base}\log n\right)
=
O\!\left(\mu(H)\,\theta^{-2}\log(1/\theta)\log n\right).
$$

Summing over instances and using (6.1) gives

$$
O\!\left(n\,\theta^{-3}\log(1/\theta)\log n\right)
$$

bits for all parallel states and outputs. Since $\log(1/\theta)\le \theta^{-1}$, this is

$$
O(n\theta^{-4}\log n)
=
O(n\varepsilon^{-4}\log n),
$$

with a constant depending on $K$.

The final union and its offline exact computation use $O((n+|\mathcal U|)\log n)$ bits, and $|\mathcal U|=O(n/\theta)$, so they are dominated.

The small branch uses $O(n^2\log n)\le O(nW_\mathrm{base}^{q}\log n)=O(n\varepsilon^{-6q}\log n)$ bits.

Thus the theorem holds with, for example,

$$
b=\max\{4,\,6\lceil1/c_0\rceil\}+O(1).
$$

#### 6.3 Time

The estimation pass does $O(1)$ table operations per stream edge. Each edge belongs to $O(1)$ padded classes; alternatively one may loop over all $L=O(\log n)$ classes, still polynomial.

Chen’s implementation is polynomial: in [Chen26, Section 4] all numerical operations are fixed-point, all one-pass subroutines are polynomial, and all stored supports have $O_\varepsilon(n)$ edges. The final offline blossom computation is polynomial. Therefore total work is polynomial in the input size and $1/\varepsilon$.

#### 6.4 Randomness and output

The algorithm is deterministic, so success probability is $1$. The final output is a subset of stored edges; after the offline step the auxiliary supports may be discarded, so output storage is included in the bound.

---

### References

- **[BCD+25]** Aaron Bernstein, Jiale Chen, Aditi Dudeja, Zachary Langley, Aaron Sidford, and Ta-Wei Tu. *Matching Composition and Efficient Weight Reduction in Dynamic Matching*. arXiv:2410.18936. We use Lemma 3.2 (Matching Composition Lemma).
- **[Chen26]** Jiale Chen. *Faster Semi-Streaming and Dynamic Approximate Maximum Weight Matchings in General Graphs: A Unified Framework*. arXiv:2611.02105. We use Lemma 4.4, the weight-dependent semi-streaming MWM bound with $O(\mu(G)\alpha^{-2}\log W\log n)$ bits.
- **[Gab18]** Harold N. Gabow. *Data Structures for Weighted Matching and Extensions to $b$-matching and $f$-factors*. ACM Transactions on Algorithms 14(3), Article 39, 2018; arXiv:1611.07541. The weighted blossom algorithm runs in strongly polynomial time with linear working space; Edmonds’ original blossom algorithm may also be used for the small branch.

## Source

Jiale Chen, *Faster Semi-Streaming and Dynamic Approximate Maximum Weight Matchings in General Graphs: A Unified Framework*, public STOC 2027 submission #244 (2026), Theorem 1.1(2), PDF p. 3; Lemma 4.4, PDF pp. 20-21; Section 4.2, Lemma 4.5 and proof of Theorem 1.1, PDF p. 21; arXiv:2611.02105v1.

[arXiv:2611.02105v1](https://arxiv.org/abs/2611.02105v1)

Aaron Bernstein, Jiale Chen, Aditi Dudeja, Zachary Langley, Aaron Sidford, and Ta-Wei Tu, *Matching Composition and Efficient Weight Reduction in Dynamic Matching*, SODA 2025, Section 6.2, Theorem 6.11, arXiv:2410.18936v2.

[arXiv:2410.18936v2](https://arxiv.org/abs/2410.18936v2)

Sepehr Assadi, *A Simple $(1-\varepsilon)$-Approximation Semi-Streaming Algorithm for Maximum (Weighted) Matching*, SOSA 2024; TheoretiCS 4 (2025), Article 16, Table 1, PDF p. 3; Result 1.2, PDF p. 5; Section 6, PDF p. 22.

[Publisher PDF](https://theoretics.episciences.org/16269/pdf)
