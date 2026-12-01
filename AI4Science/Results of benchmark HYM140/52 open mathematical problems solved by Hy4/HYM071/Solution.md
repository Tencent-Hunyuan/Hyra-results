# HYM071 · Uniqueness and equal-measure pairs in the even dual Minkowski problem

*HY4*

## Problem

Let $n\ge2$ be an integer, let $q\in\mathbb R$, and let $\mu$ be a nonzero finite even Borel measure on $S^{n-1}$. Evenness means that $\mu(\eta)=\mu(-\eta)$ for every Borel set $\eta\subseteq S^{n-1}$.

An origin-symmetric convex body $K\subset\mathbb R^n$ is a compact convex set with nonempty interior satisfying $K=-K$; in particular, the origin lies in its interior. Its radial function is

$$
\rho_K(u)=\max\{t\ge0:tu\in K\},\qquad u\in S^{n-1}.
$$

For a Borel set $\eta\subseteq S^{n-1}$, let $\alpha_K^*(\eta)$ be its reverse radial Gauss image: the set of radial directions $u$ for which the boundary point $\rho_K(u)u$ has an outer unit normal in $\eta$. Define the $q$-th dual curvature measure by

$$
\widetilde C_q(K,\eta)
=\frac1n\int_{\alpha_K^*(\eta)}\rho_K(u)^q\,du,
$$

where $du$ is the usual spherical surface measure, not normalized to have total mass one.

Assume that

$$
\widetilde C_q(K,\cdot)=\mu
$$

has an origin-symmetric convex body solution.

**1. Universal uniqueness.** For each dimension $n\ge2$, determine all real indices $q$ for which this solution is necessarily unique for every such $\mu$.

**2. Failure of uniqueness.** For indices at which universal uniqueness fails, does there exist an admissible measure $\mu$ with two distinct origin-symmetric convex body solutions $K,L$, so that

$$
\widetilde C_q(K,\cdot)=\widetilde C_q(L,\cdot)=\mu?
$$

**3. Endpoint classification.** At $q=0$ and $q=n$, characterize all pairs of origin-symmetric convex bodies $K,L$ having the same dual curvature measure.

Here admissible means that at least one origin-symmetric convex body solution exists. Uniqueness means literal equality of bodies, not equality modulo dilation or another transformation. No smoothness or absolute-continuity assumption on the measure is imposed.

## Solution

Let $\mathcal K_e^n$ denote the class in the question, let $\sigma$ be the **unnormalized** spherical Lebesgue measure, and put

$$
\omega_n=|B^n|=\sigma(S^{n-1})/n,\qquad
\widetilde V_q(K):=\widetilde C_q(K,S^{n-1})=\frac1n\int_{S^{n-1}}\rho_K^q\,d\sigma .
$$

For a positive continuous $f$ on $S^{n-1}$, write

$$
[f]=W[f]:=\bigcap_{u\in S^{n-1}}\{x:x\cdot u\le f(u)\}.
$$

In dimensions $n\ge3$, the uniqueness assertion for $0<q<n$ and the full classification at $q=n$ below use the origin-symmetric equality cases claimed in Theorems 1.1 and 1.3 of Liu–Sun–Xiong. The authors describe their argument as a proposed proof awaiting independent verification. These two conclusions in this solution are conditional on that input. The planar classification, the negative range, the classification at $q=0$, and the examples of nonuniqueness do not require it. [Liu–Sun–Xiong, Theorems 1.1 and 1.3 and authors’ note](https://arxiv.org/html/2610.10152v2)

With this qualification, the classification is

$$
\boxed{\text{For every }n\ge2,\ \text{universal uniqueness holds exactly for }
q\in(-\infty,0)\cup(0,n).}
$$

At every other $q$, nonuniqueness occurs for an admissible even $\mu$. Moreover,

$$
\boxed{\widetilde C_0(K,\cdot)=\widetilde C_0(L,\cdot)\iff L=cK\quad(c>0);}
$$

and

$$
\boxed{\widetilde C_n(K,\cdot)=\widetilde C_n(L,\cdot)}
$$

holds exactly when $K,L$ admit a common direct-sum decomposition

$$
\mathbb R^n=E_1\oplus\cdots\oplus E_r,\quad
K=K_1\oplus\cdots\oplus K_r,\quad
L=a_1K_1\oplus\cdots\oplus a_rK_r
$$

with $K_i\subset E_i$ origin-symmetric and full dimensional in $E_i$, $a_i>0$, and

$$
\prod_{i=1}^r a_i^{\dim E_i}=1.
$$

---

### 1. Elementary facts

Two elementary identities will be used repeatedly.

#### 1.1 Homogeneity

For $t>0$, $\rho_{tK}=t\rho_K$ and the normal fan is unchanged. Hence

$$
\boxed{\widetilde C_q(tK,\cdot)=t^q\widetilde C_q(K,\cdot).}
\tag{1}
$$

In particular, for $q\ne0$, equality of the unnormalized measures rules out a nontrivial dilation among two solutions; for $q=0$, every dilation has the same dual curvature measure.

#### 1.2 Evenness

If $K=-K$, then $\rho_K(-u)=\rho_K(u)$ and the normal cone at $-x$ is the negative of the normal cone at $x$. Thus

$$
\alpha_K^*(-\eta)=-\alpha_K^*(\eta).
$$

Since $\rho_K$ and $\sigma$ are even,

$$
\boxed{\widetilde C_q(K,-\eta)=\widetilde C_q(K,\eta).}
\tag{2}
$$

Also $\rho_K$ is bounded above and below by positive constants, so $\widetilde C_q(K,\cdot)$ is a nonzero finite Borel measure for every $q\in\mathbb R$.

#### 1.3 Endpoint identities

Let $K^\circ$ be the polar body. Huang–Lutwak–Yang–Zhang prove the set identity

$$
\alpha_K^*(\eta)=\alpha_{K^\circ}(\eta),
\tag{3}
$$

where on the right $\alpha_{K^\circ}(\eta)$ is the radial Gauss image; see [HLYZ, Lemma 2.5]. Consequently their Lemma 3.8 gives

$$
\boxed{\widetilde C_0(K,\eta)=\frac1n\sigma(\alpha_{K^\circ}(\eta)),\qquad
\widetilde C_n(K,\eta)=V_K(\eta),}
\tag{4}
$$

where

$$
dV_K=\frac1n h_K\,dS_K,\qquad V_K(S^{n-1})=|K|,
$$

is the usual **unnormalized** cone-volume measure.

---

### 2. External results and hypothesis checks

We use the following literature input; this is precisely where the recent advances enter.

#### Theorem A (negative indices)

If $q<0$, $K,L\in\mathcal K_o^n$, and

$$
\widetilde C_q(K,\cdot)=\widetilde C_q(L,\cdot),
$$

then $K=L$.

This is Y. Zhao, *The dual Minkowski problem for negative indices*, Calc. Var. PDE **56** (2017), Paper No. 18, Theorem 5.2; arXiv:1703.00524, DOI $10.1007/s00526-017-1124-x$. Its hypotheses are $q<0$ and bodies containing the origin in their interiors. Our symmetric bodies satisfy the latter. No smoothness or absolute continuity is required.

#### Theorem B (logarithmic Brunn–Minkowski theorem with equality)

Let $A,B$ be centered convex bodies in $\mathbb R^n$, $n\ge2$. Then, for $0<t<1$,

$$
\bigl|[h_A^{1-t}h_B^t]\bigr|\ge |A|^{1-t}|B|^t,
\tag{5}
$$

and equality holds if and only if there are nonzero complementary linear subspaces $E_1,\dots,E_r$, centered convex bodies $A_i\subset E_i$, and numbers $a_i>0$ such that

$$
\mathbb R^n=E_1\oplus\cdots\oplus E_r,\quad
A=A_1\oplus\cdots\oplus A_r,\quad
B=a_1A_1\oplus\cdots\oplus a_rA_r.
\tag{6}
$$

This is Liu–Sun–Xiong, *The centered logarithmic Brunn–Minkowski inequality*, arXiv:2610.10152v2 (2026), Theorem 1.1. Its hypotheses require $n\ge2$ and centroid at the origin. An origin-symmetric convex body has centroid $0$, so it applies to all bodies in this problem; no boundary regularity and no absolute continuity is assumed.

We also use their Theorem 1.3: for centered $A,B$,

$$
\overline V_A=\overline V_B,\qquad \overline V_A:=V_A/|A|,
$$

if and only if (6) holds.

#### Theorem C (transfer to dual quermassintegrals)

Assume the logarithmic Brunn–Minkowski inequality with the equality condition (6). Let $0<q<n$ and $A,B\in\mathcal K_e^n$. Then for every $0<\lambda<1$,

$$
\widetilde V_q([h_A^{1-\lambda}h_B^\lambda])
\ge \widetilde V_q(A)^{1-\lambda}\widetilde V_q(B)^\lambda,
\tag{7}
$$

and equality holds if and only if $A$ and $B$ are positive dilates.

This is Xiong–Yang, *The uniqueness and non-uniqueness of solutions to the even dual Minkowski problem*, arXiv:2608.01912v1 (2026), Lemma 3.3. Its hypotheses are exactly $0<q<n$, symmetry, and Theorem B; no smoothness or absolute continuity is assumed.

#### Theorem D (nonuniqueness above the dimension)

For every $q>n\ge2$, there are distinct $K,L\in\mathcal K_e^n$ with

$$
\widetilde C_q(K,\cdot)=\widetilde C_q(L,\cdot).
$$

They may even be chosen $C^\infty_+$. This is Xiong–Yang, Theorem 1.2 and Remark 4.2 in the same preprint. It uses the same unnormalized convention for $\widetilde C_q$.

#### Theorem E (Gauss-image uniqueness)

Let $\lambda=\sigma$, and define $\lambda(P,\eta)=\sigma(\alpha_P(\eta))$ for $P\in\mathcal K_o^n$. If

$$
\lambda(P,\cdot)=\lambda(Q,\cdot),
$$

then $P$ and $Q$ are positive dilates.

This is Böröczky–Lutwak–Yang–Zhang–Zhao, *The Gauss image problem*, Comm. Pure Appl. Math. **73** (2020), 1406–1452, Lemma 3.8, DOI $10.1002/cpa.21898$. Here $\lambda$ is unnormalized spherical Lebesgue measure, which is absolutely continuous and strictly positive on every nonempty open subset. No smoothness of $P,Q$ is assumed.

---

### 3. The negative range $q<0$

This is immediate from Theorem A. Thus $\widetilde C_q(K,\cdot)=\mu=\widetilde C_q(L,\cdot)$ forces $K=L$ for every admissible $\mu$ when $q<0$.

---

### 4. The endpoint $q=0$

By (4),

$$
n\widetilde C_0(K,\eta)=\sigma(\alpha_{K^\circ}(\eta))
=\lambda(K^\circ,\eta).
$$

Suppose $\widetilde C_0(K,\cdot)=\widetilde C_0(L,\cdot)$. Then

$$
\lambda(K^\circ,\cdot)=\lambda(L^\circ,\cdot).
$$

Theorem E gives $K^\circ=tL^\circ$ for some $t>0$, and polarity gives

$$
K=t^{-1}L.
$$

Conversely, if $L=cK$, then $\alpha_L^*(\eta)=\alpha_K^*(\eta)$ and $\rho_L^0=\rho_K^0=1$, so

$$
\widetilde C_0(L,\cdot)=\widetilde C_0(K,\cdot).
$$

Therefore

$$
\boxed{\widetilde C_0(K,\cdot)=\widetilde C_0(L,\cdot)
\iff L=cK\ \text{for some }c>0.}
\tag{8}
$$

In particular, literal uniqueness fails at $q=0$: for example,

$$
K=B^n,\qquad L=2B^n,\qquad
\mu=\frac1n\sigma,
$$

because $\alpha_{rB^n}^*(\eta)=\eta$ for every $r>0$ and $\rho^0=1$. The measure $\mu$ is finite, nonzero and even.

---

### 5. The range $0<q<n$

Theorems B and C give (7), with equality only for dilates.

Let $K,L\in\mathcal K_e^n$ and suppose

$$
\widetilde C_q(K,\cdot)=\widetilde C_q(L,\cdot)=:\mu.
\tag{9}
$$

Then $\widetilde V_q(K)=\widetilde V_q(L)=\mu(S^{n-1})>0$.

Define

$$
K_t=[h_K^{1-t}h_L^t],\qquad
F(t)=\log\left(\frac{\widetilde V_q(K_t)}{\omega_n}\right)^{1/q},
\quad 0\le t\le1.
$$

We first note that $F$ is concave. Indeed, if $0\le s<t\le1$ and $r=(1-\theta)s+\theta t$, then

$$
h_{K_s}^{1-\theta}h_{K_t}^{\theta}
\le h_K^{1-r}h_L^r.
$$

Taking Wulff bodies and using monotonicity of $\widetilde V_q$, then applying (7) to $K_s,K_t$, gives

$$
\widetilde V_q(K_r)
\ge
\widetilde V_q([h_{K_s}^{1-\theta}h_{K_t}^{\theta}])
\ge
\widetilde V_q(K_s)^{1-\theta}\widetilde V_q(K_t)^\theta.
$$

Thus $F$ is concave.

We use the Aleksandrov variational formula of Huang–Lutwak–Yang–Zhang, also recorded as formula (2.2) in Xiong–Yang: for $A\in\mathcal K_o^n$, $g\in C(S^{n-1})$, and $A_t=[h_Ae^{tg}]$,

$$
\left.\frac{d}{dt}\right|_{t=0}\widetilde V_q(A_t)
=q\int_{S^{n-1}}g\,d\widetilde C_q(A,\cdot).
\tag{10}
$$

This formula requires no smoothness of $A$.

Put

$$
g=\log\frac{h_L}{h_K},\qquad
I:=\int_{S^{n-1}}g\,d\mu.
$$

Applying (10) to $K_t$ at $t=0$, and using $\widetilde V_q(K)=\mu(S^{n-1})$, gives

$$
F'_+(0)=\frac{I}{\mu(S^{n-1})}.
\tag{11}
$$

Concavity and $F(0)=F(1)$ imply

$$
F'_+(0)\ge F(1)-F(0)=0,
$$

so $I\ge0$. Reversing the roles of $K$ and $L$ replaces $g$ by $-g$, while the endpoints again have equal $\widetilde V_q$. Hence $-I\ge0$, so $I=0$. Thus $F'_+(0)=0$.

For a concave function the right derivative is nonincreasing, so $F'_+(t)\le0$ for every $t>0$; hence $F(t)\le F(0)$. On the other hand, concavity and $F(0)=F(1)$ gives the chord inequality

$$
F(t)\ge(1-t)F(0)+tF(1)=F(0).
$$

Therefore $F(t)=F(0)$ for all $t\in[0,1]$. In particular (7) is equality for any $0<\lambda<1$. Its equality case yields $L=cK$ for some $c>0$. By (1) and (9),

$$
\mu=\widetilde C_q(L,\cdot)=c^q\widetilde C_q(K,\cdot)=c^q\mu.
$$

Since $q>0$ and $\mu\ne0$, $c=1$, so $K=L$.

Thus universal uniqueness holds for every $0<q<n$.

---

### 6. Failure at $q=n$

By (4), $\widetilde C_n(K,\cdot)=V_K(\cdot)$ and its total mass is $|K|$. We give an explicit counterexample in every $n\ge2$. For $a=(a_1,\dots,a_n)\in(0,\infty)^n$ let

$$
R_a=\prod_{i=1}^n[-a_i,a_i].
$$

The cone over the facet with normal $\sigma e_i$, $\sigma=\pm1$, has base $(n-1)$-volume $2^{n-1}\prod_{j\ne i}a_j$ and height $a_i$. Hence

$$
V_{R_a}(\{\sigma e_i\})
=\frac1n\,a_i\,2^{n-1}\prod_{j\ne i}a_j
=\frac{2^{n-1}}n\prod_{j=1}^n a_j.
\tag{12}
$$

All other normals have zero mass because the corresponding reverse radial images have $\sigma$-measure zero. Thus $V_{R_a}$ is the atomic measure with the same mass $(2^{n-1}/n)\prod_ja_j$ at each of the $2n$ points $\pm e_i$.

Take

$$
a=(2,\tfrac12,1,\dots,1),\qquad b=(1,\dots,1).
$$

Then $\prod a_i=\prod b_i=1$, while $R_a\ne R_b$. Therefore

$$
\widetilde C_n(R_a,\cdot)=\widetilde C_n(R_b,\cdot),
$$

and the common measure is finite, nonzero and even. Hence universal uniqueness fails at $q=n$.

---

### 7. Endpoint classification at $q=n$

Let $V_K=\widetilde C_n(K,\cdot)$.

Suppose first that $V_K=V_L$. Evaluating on $S^{n-1}$ gives $|K|=|L|$. Hence the normalized cone-volume measures agree:

$$
\overline V_K=\frac{V_K}{|K|}=\frac{V_L}{|L|}=\overline V_L.
$$

Since $K,L\in\mathcal K_e^n$, they are centered. Theorem B (more precisely Theorem 1.3 of Liu–Sun–Xiong) yields a decomposition

$$
\mathbb R^n=E_1\oplus\cdots\oplus E_r,\quad
K=K_1\oplus\cdots\oplus K_r,\quad
L=a_1K_1\oplus\cdots\oplus a_rK_r.
\tag{13}
$$

The theorem gives centered factors. Because $0\in K_i$ and the decomposition is direct, if $P_i$ is the projection onto $E_i$ with kernel $\oplus_{j\ne i}E_j$, then $K_i=P_iK$. Since $K=-K$, each $K_i$ is actually origin-symmetric. Let $d_i=\dim E_i$. Choose a linear map $T$ from an orthogonal coordinate decomposition $F_1\oplus\cdots\oplus F_r$ onto $E_1\oplus\cdots\oplus E_r$, and write $A_i=T^{-1}K_i\subset F_i$. Then

$$
|K|=|\det T|\prod_i|A_i|,\qquad
|L|=|\det T|\prod_i a_i^{d_i}|A_i|.
$$

Since $|K|=|L|$,

$$
\boxed{\prod_i a_i^{d_i}=1.}
\tag{14}
$$

Conversely, suppose (13) holds with $K_i\in\mathcal K_e^{d_i}(E_i)$ and (14). The converse direction of Theorem 1.3 of Liu–Sun–Xiong gives

$$
\overline V_K=\overline V_L.
$$

By (14), $|L|=|K|$. Therefore

$$
V_K=|K|\overline V_K=|L|\overline V_L=V_L.
$$

This proves the claimed endpoint classification.

Notice the normalization is essential. For normalized cone-volume data, $r=1$ would allow arbitrary $L=cK$. For the unnormalized measure $V_K$ used here, (14) forces $a_1^n=1$, hence $K=L$, when $r=1$. Thus a distinct pair at $q=n$ necessarily has $r\ge2$.

---

### 8. Failure at every $q>n$

By Theorem D, for each $q>n\ge2$ there are distinct $K,L\in\mathcal K_e^n$ with

$$
\widetilde C_q(K,\cdot)=\widetilde C_q(L,\cdot).
$$

Set $\mu=\widetilde C_q(K,\cdot)$. By §1.2, $\mu$ is finite, nonzero and even. It is admissible because $K$ is a solution, and $L\ne K$ is a second solution. Thus universal uniqueness fails for every $q>n$.

---

### 9. Completion of Parts 1 and 2

Combining §§3–8 under the stated hypothesis in dimensions $n\ge3$ gives the following ranges.

* $q<0$: universal uniqueness by Zhao.
* $q=0$: failure, with the entire solution set a dilation orbit by (8).
* $0<q<n$: universal uniqueness by Theorems B and C and the variational argument in §5.
* $q=n$: failure by the explicit boxes in §6; all pairs are classified in §7.
* $q>n$: failure by Theorem D.

Therefore, for every $n\ge2$,

$$
\boxed{\text{universal uniqueness holds precisely when }
q\in(-\infty,0)\cup(0,n).}
\tag{15}
$$

For every $q\notin(-\infty,0)\cup(0,n)$, an admissible even finite measure with two distinct solutions exists:

$$
\begin{cases}
q=0:&K=B^n,\ L=2B^n,\\
q=n:&K=[-2,2]\times[-\tfrac12,\tfrac12]\times[-1,1]^{n-2},\
L=[-1,1]^n,\\
q>n:&\text{Xiong--Yang, Theorem 1.2.}
\end{cases}
$$

This answers Parts 1 and 2.

---

### 10. Endpoint classification summary

For $q=0$: by (8),

$$
\boxed{\widetilde C_0(K,\cdot)=\widetilde C_0(L,\cdot)
\iff L=cK\ \text{for some }c>0.}
$$

For $q=n$, under the equality classification used in §7, write $d_i=\dim E_i$. Then

$$
\boxed{
\widetilde C_n(K,\cdot)=\widetilde C_n(L,\cdot)
\iff
\begin{array}{l}
\mathbb R^n=E_1\oplus\cdots\oplus E_r,\\
K=K_1\oplus\cdots\oplus K_r,\quad
L=a_1K_1\oplus\cdots\oplus a_rK_r,\\
K_i=-K_i\ \text{in }E_i,\quad a_i>0,\quad
\prod_{i=1}^r a_i^{d_i}=1.
\end{array}}
$$

This includes $K=L$ as $r=1$, $a_1=1$.

---

### Bibliographic note

The endpoint and positive-range arguments above use two 2026 preprints:

* G. Xiong and K.-W. Yang, arXiv:2608.01912, DOI $10.48550/\mathrm{arXiv}.2608.01912$.
* Y. Liu, Q. Sun and G. Xiong, arXiv:2610.10152v2, DOI $10.48550/\mathrm{arXiv}.2610.10152$.

For the planar inputs one may use Böröczky, Lutwak, Yang and Zhang, *The log-Brunn–Minkowski inequality*, Adv. Math. **231** (2012), Theorems 1.3 and 1.4, together with the uniqueness argument of Xiong–Yang. The higher-dimensional dependence on Liu–Sun–Xiong is stated with the classification above.

### References

1. Y. Huang, E. Lutwak, D. Yang, G. Zhang, *Geometric measures in the dual Brunn–Minkowski theory*, Acta Math. **216** (2016), 325–388. DOI: $10.1007/s11511{-}016{-}0140{-}6$. Lemmas 2.5, 3.3 and 3.8.
2. Y. Zhao, *The dual Minkowski problem for negative indices*, Calc. Var. Partial Differential Equations **56** (2017), Paper No. 18. DOI: $10.1007/s00526{-}017{-}1124{-}x$. Theorem 5.2.
3. K. J. Böröczky, E. Lutwak, D. Yang, G. Zhang, Y. Zhao, *The Gauss image problem*, Comm. Pure Appl. Math. **73** (2020), 1406–1452. DOI: $10.1002/cpa.21898$. Lemma 3.8.
4. G. Xiong and K.-W. Yang, *The uniqueness and non-uniqueness of solutions to the even dual Minkowski problem*, arXiv:2608.01912 (2026). Theorems 1.1, 1.2 and Lemma 3.3.
5. Y. Liu, Q. Sun and G. Xiong, *The centered logarithmic Brunn–Minkowski inequality*, arXiv:2610.10152v2 (2026). Theorems 1.1 and 1.3.

## Source

This is the supplied combined uniqueness-and-classification formulation of the **even dual Minkowski problem**, rather than a verbatim numbered conjecture from a single paper.

Yong Huang, Erwin Lutwak, Deane Yang, and Gaoyong Zhang, *Geometric measures in the dual Brunn–Minkowski theory and their associated Minkowski problems*, **Acta Mathematica 216(2) (2016), 325–388**, DOI **10.1007/s11511-016-0140-6**. In the accessible **arXiv:2502.05436v1** version, Definition 3.2 and Equation (3.17), PDF p. 21, give the dual curvature measure for every real index; §5, PDF p. 35, formulates the dual Minkowski problem. Lemma 3.8, PDF p. 24, identifies the cases $q=0$ and $q=n$ with the integral curvature measure of the polar body, up to the factor $1/n$, and the cone-volume measure, respectively. These page numbers refer to the arXiv PDF, not the journal pagination.

Yiming Zhao, *The dual Minkowski problem for negative indices*, **Calculus of Variations and Partial Differential Equations 56 (2017), Article 18**, DOI **10.1007/s00526-017-1124-x**; **arXiv:1703.00524v1**, §1, PDF pp. 2–4, explicitly discusses the uniqueness question and its relation to the endpoint problems.

[Dual curvature measure (PDF, p. 21)](https://arxiv.org/pdf/2502.05436v1#page=21) · [Dual Minkowski problem (PDF, p. 35)](https://arxiv.org/pdf/2502.05436v1#page=35) · [Endpoint identities (PDF, p. 24)](https://arxiv.org/pdf/2502.05436v1#page=24) · [Uniqueness discussion (PDF, p. 2)](https://arxiv.org/pdf/1703.00524v1#page=2) · [Original journal article](https://doi.org/10.1007/s11511-016-0140-6)
