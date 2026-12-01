# HYM120 · Improving the privacy exponent for interactive local triangle counting

*HY4*

## Problem

Let $G$ be a simple undirected graph on the public vertex set $[n]$, and let $t(G)$ be its number of unordered triangles. Vertex $v$ is a party holding only its adjacency vector. An untrusted server may interact with the parties through local randomizers, with fresh private randomness; there is no shared secret or trusted curator.

The complete public transcript $\Pi$ must satisfy pure local **edge** differential privacy: for any two graphs differing by one edge and any measurable transcript event $B$,

$$
\Pr[\Pi(G)\in B]\le e^\varepsilon\Pr[\Pi(G')\in B].
$$

Each message is produced by a local randomizer applied to its party's adjacency vector and the preceding public transcript. Conditional on every such history, a randomizer assigned budget $\varepsilon_{v,t}$ must be $\varepsilon_{v,t}$-differentially private under a change to one adjacency bit. Require $\sum_t\varepsilon_{v,t}\le\varepsilon/2$ for every party $v$ on every transcript. Budgets may depend on public history. Thus the two endpoints of any changed edge together spend at most $\varepsilon$. All parties use independent private coins; there is no private inter-party communication.

Do there exist absolute constants $\eta\in(0,1]$, $a\ge0$, and $C>0$, and a polynomial-time interactive protocol such that, for every $n\ge3$, every graph $G$ and every $0<\varepsilon\le1$, it outputs $\widehat t$ with

$$
\Pr\left[|\widehat t-t(G)|\le C\min\left\{n^3,\frac{n^{3/2}\log^a(2n/\varepsilon)}{\varepsilon^{3-\eta}}\right\}\right]\ge\frac23?
$$

Privacy is required on all graphs; no degree or sparsity promise is imposed. The number of interaction rounds may be polynomial. The target is a fixed-power improvement in $1/\varepsilon$ while preserving the optimal $n^{3/2}$ scaling, rather than improving a fixed small example.

## Solution

### Answer

Fix $n\ge3$ and $0<\varepsilon\le1$, as in the problem statement.

**Yes.** The construction below is polynomial-time, has three interaction stages, and satisfies the stated per-party budget and complete-transcript privacy requirements on **every** graph on these $n$ vertices. It proves the requested statement with

$$
\boxed{\eta=\frac12,\qquad a=1}
$$

and a sufficiently large absolute constant $C$, specified at the end.

The only external probabilistic inequality used in the proof is Hoeffding's inequality, stated below; its independence and boundedness hypotheses are checked explicitly. Pure-DP composition and the Laplace mechanism estimates are proved inline, so that no convention-dependent graph-DP theorem is used as a black box.

#### Relation to known work

The relevant context is as follows; none of these results is needed as an assumption in the proof.

- Jacob Imola, Takao Murakami, and Kamalika Chaudhuri, *Communication-Efficient Triangle Counting under Local Differential Privacy*, USENIX Security 2022. Their two-round algorithms use clipping or degree-related utility parameters. Those utility hypotheses are unavailable in the present no-promise setting, so their theorems are not invoked here.
- Talya Eden, Quanquan C. Liu, Sofya Raskhodnikova, and Adam Smith, *Triangle Counting with Local Edge Differential Privacy*, ICALP 2023 (arXiv:2305.02263). This gives the noninteractive randomized-response analysis and noninteractive/interactive lower bounds. In particular, noninteractive RR has variance of order

  $$
  \Theta\!\left(C_4(G)/\varepsilon^2+n^3/\varepsilon^6\right),
  $$

  and there is an $\Omega(n^2)$ noninteractive lower bound. Conventionally each endpoint spends $\varepsilon$, whereas here each spends at most $\varepsilon/2$; this changes constants, not exponents.
- Quentin Hillebrand, Vorapong Suppakitpaisarn, and Tetsuo Shibuya, *Cycle Counting under Local Differential Privacy for Degeneracy-Bounded Graphs*, STACS 2025 (arXiv:2409.16688). Its triangle utility depends on a public degeneracy bound/order. Taking the vacuous degeneracy bound $n$ does not give the requested $n^{3/2}$-scaling.
- Xian Chen and Pan Peng, *The Power of Interaction in Locally Edge-Private Subgraph Counting*, arXiv:2611.05038 (2026). Their linear-noise-cancellation method gives a pure-LEDP triangle bound $O(n^{3/2}/\varepsilon^3)$. The construction below is inspired by the idea of cancelling linear RR error but uses **two independent debiased RR copies**, together with transcript-dependent exact local sensitivities. This gives the claimed fixed-power improvement in $1/\varepsilon$, subject to the public cap needed in the very-small-$\varepsilon$ regime.

---

### 1. Preliminaries

All logarithms are natural. For a graph $G$, write $A$ for its symmetric adjacency matrix and

$$
\mathcal O=\{(u,v,w):u,v,w\in[n]\text{ are pairwise distinct}\}.
$$

Then

$$
t(G)=\frac16\sum_{(u,v,w)\in\mathcal O}A_{uv}A_{uw}A_{vw}.
\tag{1}
$$

Let

$$
\alpha=\frac{\varepsilon}{8}\le\frac18,\qquad
\Lambda=\log\frac{2n}{\varepsilon},
$$

so $\Lambda\ge\log(2n)\ge\log 6$.

#### Debiased randomized response

For $b\in\{0,1\}$, let

$$
R_\alpha(b)=
\begin{cases}
b,&\text{with probability }p=\dfrac{e^\alpha}{1+e^\alpha},\\[1ex]
1-b,&\text{with probability }1-p,
\end{cases}
$$

and define the debiasing function and output by

$$
\psi_\alpha(r)=\frac{(1+e^\alpha)r-1}{e^\alpha-1},
\qquad
Y_\alpha(b)=\psi_\alpha(R_\alpha(b)).
\tag{2}
$$

Direct calculation gives, for both $b=0$ and $b=1$,

$$
\mathbb EY_\alpha(b)=b,\qquad
\operatorname{Var}Y_\alpha(b)
=\sigma_\alpha^2:=\frac{e^\alpha}{(e^\alpha-1)^2}.
\tag{3}
$$

For $0<\alpha\le1$ put $K=e$. Since $e^\alpha-1\ge\alpha$ and $e^\alpha\le e$,

$$
|Y_\alpha(b)|\le \frac K\alpha,\qquad
\sigma_\alpha^2\le \frac K{\alpha^2}.
\tag{4}
$$

The raw response $R_\alpha$ is $\alpha$-DP: its two likelihood ratios are $e^\alpha$ and $e^{-\alpha}$. Since $Y_\alpha$ is a deterministic one-to-one function of $R_\alpha$, it is also $\alpha$-DP.

#### Constants used below

Set

$$
K=e,\qquad
K_4=\frac{2K+1+4K^2}{6},\qquad
K_6=5K+\sqrt{48}\,K_4,
$$

and finally

$$
\boxed{C=1024K_6}.
\tag{5}
$$

These are absolute constants for the real-valued estimates. The finite-bit implementation below uses an absolute multiple of this value of $C$.

---

### 2. The protocol

The server first computes publicly

$$
B=n^{3/2}\Lambda\,\varepsilon^{-5/2}.
\tag{6}
$$

If $B\ge n^3$, it immediately outputs $\widehat t=0$ and makes no private calls.

Assume henceforth that $B<n^3$. The protocol has three stages.

#### Stage 1: two independent vector RR releases

For every $i<j$, party $i$ samples two independent raw-response bits

$$
r^P_{ij},r^X_{ij}\ \overset{\mathrm{ind}}{\sim}\ R_\alpha(A_{ij})
$$

using fresh private coins for every coordinate $j$ and for the two copies. It publishes the debiased values

$$
P_{ij}=\psi_\alpha(r^P_{ij}),\qquad
X_{ij}=\psi_\alpha(r^X_{ij}).
$$

Thus $P_{ij}$ and $X_{ij}$ are independent executions of $Y_\alpha(A_{ij})$. Extend both symmetrically:

$$
P_{ji}=P_{ij},\quad X_{ji}=X_{ij},\qquad P_{ii}=X_{ii}=0.
$$

This entire vector is one local randomizer for party $i$, assigned budget $2\alpha$. Party $n$ has no upper coordinates and is not called in Stage 1.

Thus, conditional on $A$,

$$
\{P_{ij}\}_{i<j},\quad \{X_{ij}\}_{i<j}
$$

are two mutually independent families, and each family has independent entries indexed by unordered edges.

#### Stage 2: one private scalar at each vertex

Party $w$ computes

$$
Q_w=
\frac13\sum_{\substack{i<j\\w\notin\{i,j\}}}
P_{ij}A_{wi}A_{wj}.
\tag{7}
$$

For fixed public $P$, define the public quantity

$$
\Delta_w^Q=
\frac13\max_{\ell\ne w}
\max_{S\subseteq[n]\setminus\{w,\ell\}}
\left|\sum_{j\in S}P_{\ell j}\right|.
\tag{8}
$$

Party $w$ releases

$$
\widehat Q_w=Q_w+\operatorname{Lap}\!\left(\frac{\Delta_w^Q}{\alpha}\right)
\tag{9}
$$

using fresh private coins. This call is assigned budget $\alpha$. If $\Delta_w^Q=0$, $\operatorname{Lap}(0)$ denotes the point mass at $0$.

#### Stage 3: the correction at each vertex

Party $u$ computes

$$
R_u=
\frac16\sum_{\substack{v,w\ne u\\v\ne w}}
(A_{uv}-P_{uv})A_{uw}X_{wv}.
\tag{10}
$$

The restrictions $v,w\ne u$ and $v\ne w$ are essential. For fixed public $P,X$, define

$$
\Delta_u^R=
\frac16\max_{\ell\ne u}
\max_{S\subseteq[n]\setminus\{u,\ell\}}
\left|
2\sum_{v\in S}X_{\ell v}
-
\sum_{v\ne u,\ell}P_{uv}X_{\ell v}
\right|.
\tag{11}
$$

Party $u$ releases

$$
\widehat R_u=R_u+\operatorname{Lap}\!\left(\frac{\Delta_u^R}{\alpha}\right)
\tag{12}
$$

with fresh private coins. This call is assigned budget $\alpha$, with the same zero-scale convention.

#### Output

On the nontrivial branch $B<n^3$, output

$$
\widehat t=\widehat T_0:=\sum_{w=1}^n\widehat Q_w+\sum_{u=1}^n\widehat R_u.
\tag{13}
$$

There is no final clipping or additional noise.

#### Polynomial running time

The quantities $Q_w$ and $R_u$ are evaluated in $O(n^3)$ total time.

Each inner maximum in (8) and (11) is computable in $O(n)$ time. Indeed,

$$
\max_{S\subseteq I}\left|\sum_{v\in S}c_v\right|
$$

is obtained by taking either all positive $c_v$'s or all negative $c_v$'s. For (11), write the expression as

$$
2\sum_{v\in S}X_{\ell v}-D_{u\ell},\qquad
D_{u\ell}=\sum_{v\ne u,\ell}P_{uv}X_{\ell v},
$$

and maximize the linear subset part by taking either all positive or all negative $X_{\ell v}$'s. There are $O(n^2)$ pairs $(u,\ell)$, so all sensitivities take $O(n^3)$ time. Sampling and communication take $O(n^2)$. Thus the protocol is polynomial time.

##### Implementation with unbiased private bits

The same estimates hold for finite binary messages. Choose a power of two $\delta$ with $\varepsilon/128<\delta\le\varepsilon/64$, put $\gamma=4\delta$ and $e_0=8\gamma$, and use the integer $h=\lceil\log_2(2n/e_0)\rceil$ in the public branch test (6) with $e_0$ in place of $\varepsilon$. The comparison can be squared and done with integers. This test differs from the stated threshold by at most an absolute factor. On the branch that sends messages, $1/\gamma=O(n^{3/5})$. The dyadic scale needs only the leading binary digit of the public privacy parameter.

In Stage 1 use $p=1/2+\delta$, sampled exactly, and debias the bit $r$ by $(r-(1-p))/(2p-1)$. This is randomized response with parameter $\beta=\log(p/(1-p))$, where $\gamma\le\beta\le5\delta<\varepsilon/8$. Its two possible values are $1/2\pm1/\gamma$, so (3)–(4) give the same mean and bounds with $\gamma$ in place of $\alpha$. All the scalar statistics $c$ in (7), (10) and their public sensitivities $\Delta$ in (8), (11) can now be computed exactly. Their denominators divide $24$. For a zero sensitivity send the rounded statistic deterministically.

For $\Delta>0$, consider rounding $c+\operatorname{Lap}(\Delta/\gamma)$ to the nearest integer and clipping to $[-M,M]$. Choose the public bounds

$$
J=\lceil4n^2(1+1/\gamma)^2\rceil,\qquad
M=\lceil J+(J/\gamma)\lceil\log_2(2000n)\rceil+2\rceil .
$$

Then $|c|,\Delta\le J$. This discrete distribution is $\gamma$-private by postprocessing. Each of its $2M+1$ probabilities is at least

$$
\frac{\gamma}{2J}\exp\!\bigl(-24\gamma(M+J+1)\bigr),
$$

by integrating the Laplace density across the unit cell of the corresponding integer and using $\Delta\ge1/24$. Put $\zeta=\min\{\delta/8,1/(1000n)\}$. Compute its cumulative probabilities at the half-integers from the Laplace distribution function and round them to multiples of $2^{-b}$, preserving their order and the final value $1$. Choosing $b$ so that $4\cdot2^{-b}$ is at most $\zeta$ times the displayed lower bound suffices: approximate each cumulative probability within $2^{-b}$, round down to the grid and take prefix maxima. Each resulting cell probability is within a factor $1\pm\zeta$ of its ideal value. All exponents and the required precision are polynomially bounded on this branch, so range reduction and the Taylor series for the exponential suffice in polynomial bit time. A uniform $b$-bit integer samples this dyadic distribution exactly. Its one-bit likelihood ratio is at most $e^\gamma(1+\zeta)/(1-\zeta)\le e^{\varepsilon/8}$, including near the clipping endpoints. Thus the full-transcript accounting in Section 3 applies to the binary implementation.

For utility, couple each dyadic draw to its rounded, clipped Laplace draw. Their total variation distance is at most $\zeta$ per call. Before clipping, the chance that any given rounded draw leaves $[-M,M]$ is at most $1/(2000n)$ by the Laplace tail bound. Except on an event of probability at most $2n(\zeta+1/(2000n))$, the sum of the binary messages differs from the ideal sum by at most $n$. The proof in Sections 5–9 uses only the unbiasedness and bounds (4) for Stage 1 and the independent scalar Laplace variances for the later stages. It therefore gives the same $7/8$ utility guarantee before rounding with $\gamma$ replacing $\alpha$. Since $e_0$ is within a constant factor of $\varepsilon$ and $n$ is absorbed by the stated error, enlarging the absolute $C$ preserves the target probability $2/3$.


---

### 3. Privacy

We first verify the two local sensitivity formulae.

#### Stage 1

Fix party $i$. Changing one bit $A_{i\ell}$ of its row changes only the two independent coordinates $P_{i\ell},X_{i\ell}$ when $\ell>i$, each by an $\alpha$-DP randomizer. If $\ell<i$, party $i$ has no upper coordinate for that edge and its Stage-1 distribution is unchanged. Therefore the Stage-1 vector release is $2\alpha$-DP as required.

#### Sensitivity of $Q_w$

Condition on a fixed public realization of $P$. If row bit $A_{w\ell}$ changes by $\delta\in\{-1,1\}$ and $x_j=A_{wj}$ denotes the old row, then from (7),

$$
Q_w(x+\delta e_\ell)-Q_w(x)
=
\frac{\delta}{3}\sum_{j\ne w,\ell}P_{\ell j}x_j.
$$

The set $S=\{j\ne w,\ell:x_j=1\}$ gives exactly the bound in (8). Importantly, $\Delta_w^Q$ is a function only of public $P$, not of $A_w$. Consequently the usual Laplace likelihood-ratio calculation, conditional on $P$, shows that (9) is $\alpha$-DP. If $\Delta_w^Q=0$, then $Q_w$ is invariant under every one-bit row change, and deterministic release is $0$-DP.

#### Sensitivity of $R_u$

Condition on fixed public realizations of $P,X$. Again let $x_v=A_{uv}$ and change $x_\ell$ by $\delta\in\{-1,1\}$. In (10), terms with $v=\ell$ and terms with $w=\ell$ change. Their combined change is

$$
\begin{aligned}
R_u(x+\delta e_\ell)-R_u(x)
&=
\frac{\delta}{6}
\left[
\sum_{w\ne u,\ell}x_wX_{\ell w}
+
\sum_{v\ne u,\ell}(x_v-P_{uv})X_{\ell v}
\right]\\
&=
\frac{\delta}{6}
\sum_{v\ne u,\ell}(2x_v-P_{uv})X_{\ell v}.
\end{aligned}
\tag{14}
$$

Putting $S=\{v\ne u,\ell:x_v=1\}$ gives precisely the quantity bounded by (11). This also covers the reverse neighboring change: the variables $x_v$ for $v\ne\ell$ are identical in the two rows.

Thus $\Delta_u^R$ is an upper bound on every one-bit row sensitivity of $R_u$, conditional on the public transcript. It depends on $P$ and $X$, but **not** on the current row $A_u$. This distinction matters. For any fixed prior $(P,X)$, the scale in (12) is a constant, and the conditional Laplace density-ratio argument gives $\alpha$-DP. This remains valid even when some $P_{uv}$ was generated earlier by the same party $u$: conditioning on that realized public value, the Stage-3 mechanism is an $\alpha$-DP mechanism with a fixed scale. The Stage-1 likelihood ratio is accounted for separately by composition.

#### Budgets and complete-transcript privacy

Every party is called at most once per stage. Its assigned budgets are

$$
\varepsilon_{v,1}\le2\alpha,\qquad
\varepsilon_{v,2}=\alpha,\qquad
\varepsilon_{v,3}=\alpha.
$$

Hence

$$
\sum_r\varepsilon_{v,r}\le4\alpha=\frac{\varepsilon}{2}
\tag{15}
$$

on every transcript. In the trivial branch there are no calls and the sum is $0$. The budgets themselves are fixed public constants and do not depend on private data. The server's choices and the Laplace scales are functions only of the preceding public transcript, as required.

It remains to verify the global edge guarantee. Let $G,G'$ differ in the single edge $\{i,j\}$, with $i<j$. Rows other than $i,j$ are identical. All private coins are independent, so the transcript likelihood factorizes stage by stage and party by party.

- In Stage 1, only party $i$ has an upper coordinate for $\{i,j\}$. Its ratio is at most $e^{2\alpha}$; party $j$'s Stage-1 output is unchanged.
- In Stage 2, for every fixed prior transcript, parties $i$ and $j$ each have likelihood ratio at most $e^\alpha$; all other parties have ratio $1$.
- In Stage 3 the same statement holds, including when a scale uses an earlier transcript value.

Therefore, for every transcript,

$$
\frac{\Pr[\Pi(G)\in d\pi]}{\Pr[\Pi(G')\in d\pi]}
\le e^{2\alpha}e^{2\alpha}e^{2\alpha}
=e^{6\alpha}
=e^{3\varepsilon/4}
\le e^\varepsilon.
\tag{16}
$$

Here the factorization is exactly the elementary proof of adaptive sequential composition; its hypothesis is that the private coins of all calls are fresh and conditionally independent, which holds by construction. Equation (16) is the required pure local **edge** DP for the entire public transcript.

---

### 4. Unbiasedness and the algebraic cancellation

Write

$$
L_Q=\sum_w(\widehat Q_w-Q_w),\qquad
L_R=\sum_u(\widehat R_u-R_u).
$$

These are sums of fresh Laplace variables with public scales. Before adding noise, let

$$
T_0=\sum_wQ_w+\sum_uR_u.
$$

Direct reordering of (7) gives

$$
\sum_wQ_w
=
\frac16\sum_{(u,v,w)\in\mathcal O}
P_{uv}A_{uw}A_{vw}.
\tag{17}
$$

Condition on $P$ and $A$. Since $\mathbb EX_{wv}=A_{wv}$ and $X$ is independent of $P$,

$$
\mathbb E_X\!\left[\sum_uR_u\mid P,A\right]
=
\frac16\sum_{(u,v,w)\in\mathcal O}
(A_{uv}-P_{uv})A_{uw}A_{vw}.
\tag{18}
$$

Adding (17) and (18), and using (1), yields the key identity

$$
\sum_wQ_w+
\mathbb E_X\!\left[\sum_uR_u\mid P,A\right]
=t(G).
\tag{19}
$$

Now put

$$
Z_{ij}=P_{ij}-A_{ij},\qquad W_{ij}=X_{ij}-A_{ij},
$$

with both matrices symmetric. Then $\mathbb EZ_{ij}=\mathbb EW_{ij}=0$, and (10) gives

$$
\begin{aligned}
\sum_uR_u-\mathbb E_X\!\left[\sum_uR_u\mid P,A\right]
&=
\frac16\sum_{\mathcal O}(A_{uv}-P_{uv})A_{uw}W_{wv}\\
&=
-\frac16\sum_{\mathcal O}Z_{uv}A_{uw}W_{wv}.
\end{aligned}
$$

Therefore on the nontruncated branch

$$
\widehat t-t(G)
=
-\frac16\sum_{\mathcal O}Z_{uv}A_{uw}W_{wv}
+L_Q+L_R.
\tag{20}
$$

This is the whole point of the construction: its RR error is purely quadratic. There is no degree-three all-noise term.

---

### 5. The RR residual

Let

$$
U=-\frac16\sum_{\mathcal O}Z_{uv}A_{uw}W_{wv}.
$$

For two ordered triples $q=(u,v,w)$ and $q'=(u',v',w')$, the $Z$-edge is $\{u,v\}$ and the $W$-edge is $\{w,v\}$. These two edges intersect in exactly $v$.

If $q\ne q'$, at least one of

$$
\{u,v\}\ne\{u',v'\},\qquad
\{w,v\}\ne\{w',v'\}
$$

holds. The $Z$'s are independent across unordered edges, the $W$'s are independent across unordered edges, and the whole $Z$-family is independent of the whole $W$-family. Hence

$$
\operatorname{Cov}\!\left(
Z_{uv}A_{uw}W_{wv},
Z_{u'v'}A_{u'w'}W_{w'v'}
\right)=0.
$$

Indeed, if both unordered edge equalities held, their intersections would give $v=v'$, and then the $Z$-equality would give $u=u'$ and the $W$-equality would give $w=w'$, contradicting $q\ne q'$.

Consequently, with $m=|E(G)|$,

$$
\begin{aligned}
\operatorname{Var}U
&=
\frac1{36}
\sum_{\mathcal O}
\mathbb E[Z_{uv}^2]\mathbb E[W_{wv}^2]A_{uw}\\
&=
\frac{\sigma_\alpha^4}{36}
\sum_{\mathcal O}A_{uw}\\
&=
\frac{\sigma_\alpha^4}{36}\,2m(n-2)\\
&\le
\frac{e^2}{36}\frac{n^3}{\alpha^4}.
\end{aligned}
\tag{21}
$$

The third equality counts, for each of the $m$ unordered edges $\{u,w\}$, its two orientations and the $n-2$ choices of $v$. This corrected count is important: the variance is $O(mn/\alpha^4)$, not $O(t(G)/\alpha^4)$.

By Chebyshev's inequality, which applies because (21) is finite,

$$
\Pr\left[
|U|>
\frac{K n^{3/2}}{\alpha^2}
\right]
\le\frac1{K^2}\frac{e^2}{36}
=\frac1{36},
\tag{22}
$$

since $K=e$.

---

### 6. The Stage-2 Laplace contribution

By (4) and (8),

$$
\Delta_w^Q\le\frac{Kn}{3\alpha}.
$$

Conditional on $P$, the variables $\widehat Q_w-Q_w$ are independent and have variances $2(\Delta_w^Q/\alpha)^2$. Therefore

$$
\operatorname{Var}(L_Q\mid P)
=
2\sum_w\left(\frac{\Delta_w^Q}{\alpha}\right)^2
\le
\frac{2K^2}{9}\frac{n^3}{\alpha^4}.
$$

Chebyshev gives

$$
\Pr\left[
|L_Q|>
\frac{4K n^{3/2}}{\alpha^2}
\mid P
\right]
\le
\frac{2K^2/9}{16K^2}
=\frac1{72},
\tag{23}
$$

uniformly over $P$, and hence also unconditionally.

---

### 7. The Stage-3 scales and Laplace contribution

#### A concentration event

Fix distinct $u,\ell$ and define

$$
B_{u\ell}=\sum_{v\ne u,\ell}P_{uv}X_{\ell v}.
$$

The summands are independent. To see this, note that as $v$ varies, the edges $\{u,v\}$ form distinct $P$-coordinates and the edges $\{\ell,v\}$ form distinct $X$-coordinates. A $P$-edge cannot equal an $X$-edge here because $u\ne\ell$ and $v\notin\{u,\ell\}$. Even if two coordinates are produced by the same party for $v<\min\{u,\ell\}$, Stage 1 explicitly uses independent coins for distinct coordinates and for the two copies.

We use Hoeffding's inequality:

> If $Y_1,\dots,Y_s$ are independent and $a_i\le Y_i\le b_i$, then
>
> $$
> \Pr\left[\left|\sum_i(Y_i-\mathbb EY_i)\right|>x\right]
> \le
> 2\exp\left(-\frac{2x^2}{\sum_i(b_i-a_i)^2}\right).
> $$
>
> (W. Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*, JASA 58 (1963), 13–30.)

Here independence was verified above, and by (4),

$$
-\frac{K^2}{\alpha^2}
\le P_{uv}X_{\ell v}\le
\frac{K^2}{\alpha^2}.
$$

Also,

$$
\mathbb EB_{u\ell}
=
\sum_{v\ne u,\ell}A_{uv}A_{\ell v}
=(A^2)_{u\ell}
\le n.
\tag{24}
$$

Hoeffding with at most $n$ summands and $x=4K^2\sqrt{n\Lambda}/\alpha^2$ gives

$$
\Pr\left[
\left|B_{u\ell}-(A^2)_{u\ell}\right|>
\frac{4K^2\sqrt{n\Lambda}}{\alpha^2}
\right]
\le 2e^{-8\Lambda}.
\tag{25}
$$

Let $\mathcal E$ be the event that none of these deviations occurs for any of the at most $n^2$ pairs $(u,\ell)$. Since $\varepsilon\le1$,

$$
e^\Lambda=\frac{2n}{\varepsilon}\ge2n,
$$

and therefore $e^{3\Lambda}\ge8n^3\ge2n^2$. A union bound gives

$$
\Pr[\mathcal E^c]
\le 2n^2e^{-8\Lambda}
\le e^{-5\Lambda}
\le6^{-5}
<\frac1{24}.
\tag{26}
$$

#### Public scale on this event

On $\mathcal E$,

$$
|B_{u\ell}|
\le n+\frac{4K^2\sqrt{n\Lambda}}{\alpha^2}.
\tag{27}
$$

Moreover, for every $S$,

$$
\left|\sum_{v\in S}X_{\ell v}\right|
\le\sum_{v\ne u,\ell}|X_{\ell v}|
\le\frac{Kn}{\alpha}.
$$

Substituting these bounds into (11), and using $\alpha\le1$ to absorb $n$ into $n/\alpha$, gives

$$
\begin{aligned}
\Delta_u^R
&\le
\frac16\left(
\frac{2Kn}{\alpha}
+n
+\frac{4K^2\sqrt{n\Lambda}}{\alpha^2}
\right)\\
&\le
K_4\left(
\frac n\alpha+\frac{\sqrt{n\Lambda}}{\alpha^2}
\right),
\end{aligned}
\tag{28}
$$

where $K_4=(2K+1+4K^2)/6$.

Conditional on $P,X$, the Stage-3 Laplace variables are independent and

$$
\operatorname{Var}(L_R\mid P,X)
=
2\sum_u\left(\frac{\Delta_u^R}{\alpha}\right)^2.
$$

Chebyshev gives, for the public-history-dependent threshold

$$
\sqrt{48}\,
\frac{\sqrt{\sum_u(\Delta_u^R)^2}}{\alpha},
$$

conditional failure probability at most $1/24$. On $\mathcal E$, by (28),

$$
\sqrt{\sum_u(\Delta_u^R)^2}
\le
K_4\left(
\frac{n^{3/2}}{\alpha}
+\frac{n\sqrt{\Lambda}}{\alpha^2}
\right).
$$

Consequently,

$$
\Pr\left[
\mathcal E\cap
\left\{
|L_R|>
\sqrt{48}K_4
\left(
\frac{n^{3/2}}{\alpha^2}
+\frac{n\sqrt{\Lambda}}{\alpha^3}
\right)
\right\}
\right]
\le\frac1{24}.
\tag{29}
$$

---

### 8. Utility on the nontruncated branch

Combine (22), (23), (26), and (29). Outside a failure event of probability at most

$$
\frac1{36}+\frac1{72}+\frac1{24}+\frac1{24}
=\frac18,
$$

equation (20) gives

$$
\begin{aligned}
|\widehat t-t(G)|
&\le
\left(
K+4K+\sqrt{48}K_4
\right)
\frac{n^{3/2}}{\alpha^2}
+
\sqrt{48}K_4
\frac{n\sqrt{\Lambda}}{\alpha^3}\\
&\le
K_6\left(
\frac{n^{3/2}}{\alpha^2}
+\frac{n\sqrt{\Lambda}}{\alpha^3}
\right),
\end{aligned}
\tag{30}
$$

with $K_6=5K+\sqrt{48}K_4$. Thus the success probability in this branch is at least

$$
1-\frac18=\frac78>\frac23.
\tag{31}
$$

Since $\alpha=\varepsilon/8$ and $\sqrt\Lambda\le\Lambda$,

$$
|\widehat t-t(G)|
\le
512K_6\Lambda
\left(
\frac{n^{3/2}}{\varepsilon^2}
+\frac n{\varepsilon^3}
\right)
\tag{32}
$$

with probability at least $7/8$.

---

### 9. The public cap and comparison with the target

Recall

$$
B=\frac{n^{3/2}\Lambda}{\varepsilon^{5/2}},
\qquad
C=1024K_6.
$$

#### Trivial branch: $B\ge n^3$

The protocol outputs $0$. Since

$$
t(G)\le\binom n3\le\frac{n^3}{6},
$$

and $C>1/6$,

$$
|\widehat t-t(G)|
\le Cn^3
=
C\min\{n^3,B\}.
$$

This branch succeeds with probability $1$.

#### Protocol branch: $B<n^3$

Now $\min\{n^3,B\}=B$. Let

$$
F_1=\Lambda\frac{n^{3/2}}{\varepsilon^2},
\qquad
F_2=\Lambda\frac n{\varepsilon^3}.
$$

First,

$$
\frac{F_1}{B}
=
\frac{\Lambda n^{3/2}\varepsilon^{-2}}
     {n^{3/2}\Lambda\varepsilon^{-5/2}}
=
\varepsilon^{1/2}
\le1.
\tag{33}
$$

Second,

$$
\frac{F_2}{B}
=
n^{-1/2}\varepsilon^{-1/2}.
\tag{34}
$$

The branch condition $B<n^3$ says

$$
\Lambda n^{3/2}\varepsilon^{-5/2}<n^3,
$$

or

$$
\Lambda\varepsilon^{-5/2}<n^{3/2}.
$$

Raising both sides to the power $1/5$ gives

$$
\Lambda^{1/5}\varepsilon^{-1/2}<n^{3/10},
$$

hence

$$
\varepsilon^{-1/2}<\frac{n^{3/10}}{\Lambda^{1/5}}.
\tag{35}
$$

Substituting (35) into (34),

$$
\frac{F_2}{B}
<
n^{-1/2}n^{3/10}\Lambda^{-1/5}
=
n^{-1/5}\Lambda^{-1/5}
\le1.
\tag{36}
$$

By (32)–(36), on an event of probability at least $7/8$,

$$
|\widehat t-t(G)|
\le
512K_6(F_1+F_2)
\le
1024K_6B
=
CB
=
C\min\{n^3,B\}.
$$

Both branches are therefore successful with probability at least $7/8\ge2/3$.

Finally, with $\eta=1/2$,

$$
\varepsilon^{3-\eta}=\varepsilon^{5/2},
$$

and with $a=1$,

$$
\Lambda=\log(2n/\varepsilon)=\log^a(2n/\varepsilon).
$$

Thus $B$ is exactly the second term in the requested minimum. The theorem follows with the absolute constants

$$
\boxed{\eta=\frac12,\qquad a=1,\qquad
C=1024\left(5e+\frac{\sqrt{48}}6(2e+1+4e^2)\right)}.
$$

The constants are deliberately nonoptimized. Privacy holds on all graphs, with no degree, sparsity, or degeneracy assumption, and at most three interaction stages are used.

## Source

Xian Chen and Pan Peng, *The Power of Interaction in Locally Edge-Private Subgraph Counting*, public STOC 2027 submission #1584 (2026), Theorem 1.1, PDF p. 4; Theorem 1.3 and discussion, PDF pp. 5-6; Definitions 2.13-2.14, PDF p. 19; Theorem 5.3; arXiv:2611.05038.

[Submission PDF](https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1584.pdf) | [arXiv:2611.05038](https://arxiv.org/abs/2611.05038)
