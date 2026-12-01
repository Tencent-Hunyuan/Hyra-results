# HYM040 · Counting nice bases of direct sums of Heisenberg Lie algebras

*HY4*

## Problem

Let $\mathfrak h_3$ be the real three-dimensional Heisenberg Lie algebra with basis $x,y,z$ and only nonzero bracket, up to skew-symmetry, $[x,y]=z$. For an integer $k\ge1$, put

$$
\mathfrak g_k=\mathfrak h_3^{\oplus 2k}.
$$

A basis $B=(e_1,\ldots,e_{6k})$ of $\mathfrak g_k$, with structure constants defined by

$$
[e_i,e_j]=\sum_r c_{ij}^{r}e_r,
$$

is **nice** if both of the following hold:

1. For each pair $i,j$, there is at most one $r$ with $c_{ij}^{r}\ne0$.
2. If $c_{ij}^{r}\ne0$ and $c_{st}^{r}\ne0$, then either $\{i,j\}=\{s,t\}$ or $\{i,j\}\cap\{s,t\}=\varnothing$.

Two nice bases $B=(e_i)$ and $B'=(e'_i)$ are equivalent if there are a Lie algebra automorphism $A$, a permutation $\sigma$, and nonzero real scalars $a_i$ such that

$$
A(e_i)=a_i e'_{\sigma(i)}\qquad\text{for all }i.
$$

Determine the exact number of equivalence classes of nice bases of $\mathfrak g_k$ for every integer $k\ge1$.

## Solution

Let $\nu(\mathfrak g)$ denote the number of equivalence classes of nice bases of a real Lie algebra $\mathfrak g$, in the sense of the question.  Put $r=2k$, so that $\mathfrak g_k=\mathfrak h_3^{\oplus r}$.  The answer is

$$
\boxed{\ \nu(\mathfrak g_k)=b(2k)\ }
$$

where $b(n)$ is the binary partition function, i.e.

$$
b(n)=\#\{(m_0,m_1,m_2,\ldots)\in \mathbb N^{(\infty)}:\ n=\sum_{j\ge0}m_j2^j\},
$$

equivalently

$$
\sum_{n\ge0}b(n)t^n=\prod_{j\ge0}\frac1{1-t^{2^j}}.
$$

Thus $\nu(\mathfrak g_k)$ is the number of unordered partitions of $2k$ into powers of $2$.

---

### 1. Literature and external results

The notion of nice basis and the equivalence relation are those of Conti--Rossi, *Construction of nice nilpotent Lie groups*, J. Algebra 525 (2019), 311--340, arXiv:1803.09248.  Their six-dimensional classification gives $\nu(\mathfrak h_3^{\oplus2})=2$, agreeing with the formula below.

Gorbatsevich, *On some classes of bases in finite-dimensional Lie algebras*, Math. Notes 114 (2023), 165--171, proved finiteness over $\mathbb R$ and gave lower bounds for these direct sums.  Deré--Gantois, *Nice bases for Lie algebras*, arXiv:2603.16540 (2026), use the same definition and record that the exact number was not known.  The proof below does not rely on their classification theorems.

The only standard external result used is **Hall's marriage theorem**.  We apply it to a finite family of nonempty subsets $U_a$ of a finite set $S$.  Its hypothesis

$$
|\{a:U_a\subset T\}|\le |T|\quad(T\subset S)
$$

is verified below from the linear independence of the central basis vectors.

---

### 2. Adapted representatives and coordinate arrays

For $\mathfrak g_k=\mathfrak h_3^{\oplus r}$, one has

$$
[\mathfrak g_k,\mathfrak g_k]=Z(\mathfrak g_k)
$$

and both spaces have dimension $r$.  If $c_{ij}^a\ne0$, then $e_a\in[\mathfrak g_k,\mathfrak g_k]$.  The set of indices $a$ which occur therefore consists of basis vectors lying in $Z(\mathfrak g_k)$ and spanning $Z(\mathfrak g_k)$; hence it has exactly $r$ elements and is precisely the set of central basis vectors.

Reorder the basis as

$$
e_1,\ldots,e_{2r}\notin Z,\qquad e_{2r+1},\ldots,e_{3r}\in Z.
$$

Write $W=\mathfrak g_k/Z$.  The quotient classes of the first $2r$ vectors form a basis of $W$.  Any map of the form

$$
u+z\longmapsto u+z+\alpha(u),\qquad \alpha\in\operatorname{Hom}(W,Z),
$$

is a Lie algebra automorphism.  Choosing $\alpha$ to subtract the central parts of $e_1,\ldots,e_{2r}$, every equivalence class has an adapted representative

$$
B=(v_1,\ldots,v_{2r};f_1,\ldots,f_r),\qquad v_i\in W,\ f_a\in Z.
$$

It is useful to record equivalence in coordinate form.  Two bases with the same structure constants are related by an automorphism; multiplying basis vectors by nonzero scalars and permuting them is exactly the action of the monomial group on the structure array.  Hence equivalence classes in the question are exactly monomial orbits of structure arrays isomorphic to $\mathfrak g_k$.

Choose an isomorphism with a standard model

$$
W=\bigoplus_{p=1}^r P_p,\qquad Z=\bigoplus_{p=1}^r Z_p,\qquad
[P_p,P_p]=Z_p,\quad [P_p,P_q]=0\ (p\ne q).
$$

For $v_i$ and $f_a$ define

$$
S_i=\{p:\pi_{P_p}v_i\ne0\},\qquad
U_a=\{p:\pi_{Z_p}f_a\ne0\}.
$$

Let $I_i$ be the set of colours incident with $i$.  Since the $f_a$'s are independent,

$$
\operatorname{im}\operatorname{ad}_{v_i}
=\operatorname{span}\{f_a:a\in I_i\}.
$$

On the other hand $\operatorname{rank}\operatorname{ad}_{v_i}=|S_i|$ and the image is $\bigoplus_{p\in S_i}Z_p$.  Therefore

$$
|I_i|=|S_i|,\qquad
I_i=\{a:U_a\subset S_i\}.
\tag{2.1}
$$

---

### 3. Components are direct sums

Let $G(B)$ be the graph on the $2r$ noncentral basis vectors: $\{i,j\}$ is an edge if $[v_i,v_j]\ne0$.

Let $C$ be a connected component of $G(B)$, and put $U_C=\operatorname{span}\{v_i:i\in C\}$.  There are no brackets between distinct components, and the $U_C$'s form a direct sum equal to $W$.

Fix $p$.  The projections $\pi_p(U_C)$ span $P_p$.  If two different components $C,D$ had nonzero projection to $P_p$, then for every $i\in C$ and $j\in D$,

$$
0=[v_i,v_j]=\sum_q [\pi_qv_i,\pi_qv_j],
$$

so $[\pi_pv_i,\pi_pv_j]=0$ for all $i,j$.  In the symplectic plane $P_p$ this forces all nonzero $\pi_pv_i$ with $i\in C$ and all nonzero $\pi_pv_j$ with $j\in D$ to lie on the same line, contradicting the fact that all projections together span $P_p$.  Hence exactly one component meets $P_p$, and for that component the projection is all of $P_p$.

Let $T_C=\{p:\pi_p(U_C)\ne0\}$.  The $T_C$'s are disjoint and cover $\{1,\ldots,r\}$.  The $U_C$'s form a direct sum equal to $W$, so

$$
\sum_C\dim U_C=2r=\sum_C2|T_C|.
$$

Since $U_C\subset W_{T_C}:=\bigoplus_{p\in T_C}P_p$, we have $\dim U_C\le2|T_C|$; hence equality holds for every $C$, and therefore

$$
U_C=W_{T_C}.
$$

In particular distinct components have disjoint $T_C$'s.

If colour $a$ occurs inside $C$, then $U_a\subset S_i\subset T_C$ for an edge endpoint $i\in C$.  Hence $f_a\in\bigoplus_{p\in T_C}Z_p$.  The same colour cannot occur in another component, because that would put some $p\in U_a$ in two different $T_C$'s.  Also

$$
[\operatorname{span}\{v_i:i\in C\},\operatorname{span}\{v_i:i\in C\}]
=\Omega(\Lambda^2U_C)=\bigoplus_{p\in T_C}Z_p,
$$

so the colours occurring in $C$ span $\bigoplus_{p\in T_C}Z_p$.  Since those colours are distinct basis vectors $f_a$, there are exactly $|T_C|$ of them.  Thus every connected component is a nice basis on $\mathfrak h_3^{\oplus |T_C|}$.

Monomial equivalence only permutes vertices and colours, so it cannot merge or split connected components.  Let $c_s$ be the number of connected equivalence classes of nice bases on $\mathfrak h_3^{\oplus s}$.  Then

$$
\sum_{n\ge0}\nu(\mathfrak h_3^{\oplus n})t^n
=\prod_{s\ge1}(1-t^s)^{-c_s}.
\tag{3.1}
$$

It remains to determine $c_s$.

---

### 4. Connected bases

Let $B$ be a connected adapted nice basis on $\mathfrak h_3^{\oplus s}$.  By Section 3, after restricting to the component and renaming its Heisenberg factors, we may take $S=\{1,\ldots,s\}$ as the set of canonical summands involved.

#### 4.1 Hall normalization

For $T\subset S$ set

$$
\mathcal C(T)=\{a:U_a\subset T\},\qquad
X(T)=\{i:S_i\subset T\}.
$$

Because the $f_a$'s with $a\in\mathcal C(T)$ are linearly independent inside $\bigoplus_{p\in T}Z_p$,

$$
|\mathcal C(T)|\le |T|.
$$

For $T=S_i$, (2.1) gives $\mathcal C(S_i)=I_i$ and $|I_i|=|S_i|$, so equality holds for every vertex support.  Each $U_a$ is nonempty because $f_a\ne0$.  Hall's theorem therefore gives a system of distinct representatives; relabel colours so that $a\in U_a$.  Then for each $i$,

$$
\mathcal C(S_i)\subset S_i
$$

as labels, and both sets have the same size, so

$$
\mathcal C(S_i)=S_i.
$$

Hence

$$
a\in I_i
\Longleftrightarrow U_a\subset S_i
\Longleftrightarrow a\in S_i.
\tag{4.1}
$$

In particular each $S_i$ is upward closed for the directed graph

$$
p\to q\quad\Longleftrightarrow\quad q\in U_p:
$$

if $p\in S_i$, then $U_p\subset S_i$, hence every $q\in U_p$ lies in $S_i$.

#### 4.2 A separation criterion

Suppose $T\subset S$ satisfies

$$
|X(T)|=2|T|.
\tag{4.2}
$$

Then $\{v_i:i\in X(T)\}$ is a basis of $W_T=\bigoplus_{p\in T}P_p$.

Fix $i\in X(T)$.  Since $S_i\subset T$,

$$
\operatorname{ad}_{v_i}(W_T)=\bigoplus_{p\in S_i}Z_p.
$$

Using the basis $\{v_j:j\in X(T)\}$ of $W_T$, the brackets $[v_i,v_j]$ with $j\in X(T)$ span $\bigoplus_{p\in S_i}Z_p$.  Each nonzero bracket is a scalar multiple of one central basis vector.  Therefore, for every colour $a\in S_i=I_i$, there is $j_a\in X(T)$ with

$$
[v_i,v_{j_a}]\in\mathbb R^\times f_a.
$$

For fixed $i$ and $a$, niceness condition 2 forbids a second such index: two pairs $\{i,j\}$ and $\{i,k\}$ with the same colour share $i$.  Hence no vector outside $X(T)$ has colour $a$ with $i$.  Since every colour occurring in $[v_i,y]$ would satisfy $U_a\subset S_i$, hence $a\in S_i$, we get $[v_i,y]=0$ for every $y\notin X(T)$.  Thus

> if $|X(T)|=2|T|$, then $X(T)$ is a union of connected components of $G(B)$.

#### 4.3 All supports are full

Let $F=(F_{ap})$ be the central basis matrix, $f_a=\sum_pF_{ap}Z_p$, and let $L=F^{-T}$.  The dual colour form is

$$
\eta_a=\sum_p L_{ap}\,\omega_p,
$$

where $\omega_p$ is the area form on $P_p$.  Hence

$$
\operatorname{rank}\eta_a=2\,\operatorname{wt}(L_a).
$$

Because the edges of a fixed colour form a matching, and because of (4.1),

$$
\operatorname{rank}\eta_a
=2(\text{number of edges of colour }a)
=\#\{i:a\in S_i\}.
\tag{4.3}
$$

For $a\in S$, define

$$
A_a=\{q:q\text{ has a directed path to }a\}.
$$

Then $S\setminus A_a$ is upward closed.  Indeed, if $p\notin A_a$ and $p\to q$, then $q\notin A_a$, otherwise $p$ would reach $a$.  Order the rows and columns of $F$ with $S\setminus A_a$ first.  There are no entries $F_{pq}$ with $p\in S\setminus A_a$ and $q\in A_a$; otherwise $p\to q$ and $p$ would reach $a$.  Thus $F$ is block lower triangular, and the same is true for $F^{-1}$.  Since row $a$ of $L=F^{-T}$ is column $a$ of $F^{-1}$, and $a\in A_a$, we have

$$
\operatorname{supp}L_a\subset A_a.
\tag{4.4}
$$

Because $S_i$ is upward closed,

$$
S_i\subset S\setminus A_a\quad\Longleftrightarrow\quad a\notin S_i.
$$

Thus, writing $n_a=\#\{i:a\in S_i\}$,

$$
|X(S\setminus A_a)|=2s-n_a.
$$

The vectors counted by $X(S\setminus A_a)$ are independent in $W_{S\setminus A_a}$, so

$$
2s-n_a\le 2|S\setminus A_a|=2(s-|A_a|).
$$

Together with (4.3) and (4.4),

$$
n_a=2\,\operatorname{wt}(L_a)\le 2|A_a|,
$$

so equality holds everywhere.  In particular

$$
|X(S\setminus A_a)|=2|S\setminus A_a|.
$$

By the separation criterion, $X(S\setminus A_a)$ is a union of connected components.  It is not all vertices, because $a\in A_a$ hence $S\setminus A_a\ne S$.  Since $G(B)$ is connected, $X(S\setminus A_a)=\varnothing$, and then $|S\setminus A_a|=0$.  Therefore $A_a=S$ for every $a$: every vertex of the directed support graph reaches every colour label.

Now choose any $i$ and any $q\in S_i$.  For every $a$, $q\in A_a$, so there is a directed path

$$
q=q_0\to q_1\to\cdots\to q_m=a.
$$

Since $S_i$ is upward closed and contains $q_0$, it contains every $q_t$, in particular $a$.  Thus $S_i=S$.  We have proved:

#### Lemma 4.1
In a connected adapted nice basis of $\mathfrak h_3^{\oplus s}$, every noncentral basis vector has full support.  $\square$

#### 4.4 Classification in the connected full-support case

Assume $B$ is connected.  By Lemma 4.1, every support is $S$.  Hence every vertex has degree $s$, so each of the $s$ colours occurs at every vertex; each colour class is a perfect matching.

For full-support vertices $v_i,v_j$,

$$
[v_i,v_j]=0
\quad\Longleftrightarrow\quad
\pi_pv_i\text{ and }\pi_pv_j\text{ are proportional for every }p.
\tag{4.5}
$$

This relation is transitive.  Each vertex has $2s-1-s=s-1$ non-neighbours, so each equivalence class has size $s$.  Hence there are exactly two classes $L,R$, each of size $s$, and all pairs across are edges.  Thus $G(B)=K_{s,s}$.

For each $p$, all vectors in $L$ have the same line $L_p\subset P_p$, and all vectors in $R$ have the same line $R_p\subset P_p$; these lines are distinct because the total quotient basis spans $P_p$.  After a block-diagonal automorphism we may write

$$
v_{\ell}=\sum_p a_{\ell p}u_p\quad(\ell\in L),\qquad
v_{\rho}=\sum_p b_{\rho p}v_p\quad(\rho\in R),
$$

where $[u_p,v_p]=Z_p$.  All coefficients are nonzero and the matrices $A=(a_{\ell p})$, $B=(b_{\rho p})$ are invertible.

Write bars for classes in

$$
P=(\mathbb R^\times)^s/\mathbb R^\times.
$$

Then

$$
\overline{A_\ell}\,\overline{B_\rho}
=
\overline{f_{L(\ell,\rho)}}.
\tag{4.6}
$$

Let $\mathcal A,\mathcal B,\mathcal F$ be the projective row sets of $A,B,F$, where $F$ is the central basis matrix.  Each has size $s$.  Fix $\ell_0,\rho_0$, and put $M=\overline{B_{\rho_0}}^{-1}\mathcal B$; thus $1\in M$.  For each $\ell$,

$$
\overline{A_\ell}\mathcal B=\mathcal F=\overline{A_{\ell_0}}\mathcal B,
$$

so $g_\ell=\overline{A_\ell}\,\overline{A_{\ell_0}}^{-1}$ satisfies $g_\ell M=M$.  Since $1\in M$, $g_\ell\in M$.  The $g_\ell$'s are $s$ distinct elements, hence $\overline{A_{\ell_0}}^{-1}\mathcal A=M$.  Therefore

$$
\mathcal A=\overline{A_{\ell_0}}M,\quad
\mathcal B=\overline{B_{\rho_0}}M,\quad
\mathcal F=\overline{A_{\ell_0}}\,\overline{B_{\rho_0}}M.
$$

Apply a diagonal automorphism $u_p\mapsto d_pu_p$, $v_p\mapsto e_pv_p$, $Z_p\mapsto d_pe_pZ_p$, with projective classes $\overline d=\overline{A_{\ell_0}}^{-1}$ and $\overline e=\overline{B_{\rho_0}}^{-1}$.  Then the three projective row sets all become $M$.  Equation (4.6) now implies that $M$ is closed under multiplication.  Since $M$ is finite and contains $1$, it is a subgroup: for $x\in M$, two powers $x^i=x^j$ with $i<j$ imply $x^{j-i}=1$ by cancellation in the ambient group, so $x^{-1}=x^{j-i-1}\in M$.

If $\overline g\in P$ has finite order, then $g^n=c(1,\ldots,1)$.  Taking absolute values shows $|g_1|=\cdots=|g_s|$; hence every element of a finite subgroup of $P$ is represented by a sign vector.  Thus $M$ is an elementary $2$-group.  Since $|M|=s$, we must have $s=2^m$.

Choose the representative of each class of $M$ in $\{\pm1\}^s$ whose first coordinate is $1$, and multiply individual basis vectors by scalars so that the rows of $A$, $B$, and $F$ are those representatives.  Then $M\subset\{\pm1\}^s$ is literally a group under coordinatewise multiplication.  Label the rows by group elements $\gamma\in M$; after permuting rows and colours, (4.6) becomes

$$
A_\gamma=\gamma,\qquad B_\delta=\delta,\qquad F_{\gamma\delta}=\gamma\delta.
$$

For each coordinate $p$, the map $\gamma\mapsto \gamma_p$ is a real character of the finite group $M\cong(\mathbb Z/2)^m$.  The rows of $F$ are linearly independent, so the $s$ columns of this character matrix are independent; in particular the characters $\gamma\mapsto\gamma_p$ are distinct.  There are exactly $s$ characters of $M$, so they all occur once.

If two connected classes of size $s$ yield groups $M$ and $M'$, choose a group isomorphism $\phi:M'\to M$.  Relabel the $L$-vertices, the $R$-vertices and the colours by $\phi$.  The array with multiplication $\alpha'\beta'$ in $M'$ becomes the array with multiplication $\phi(\alpha')\phi(\beta')=\phi(\alpha'\beta')$ in $M$.  Hence all connected classes of this size have the same structure array up to permutation of basis vectors and colours.  This proves uniqueness for each $s=2^m$.

Conversely, let $s=2^m$ and let $G=(\mathbb Z/2)^m$.  Index the standard Heisenberg summands by $\gamma\in G$, with standard pairs $u_\gamma,v_\gamma,Z_\gamma$.  For characters $\alpha,\beta,\theta\in\widehat G$ define

$$
E_\alpha=\sum_{\gamma\in G}\alpha(\gamma)u_\gamma,\qquad
F_\beta=\sum_{\gamma\in G}\beta(\gamma)v_\gamma,\qquad
Z'_\theta=\sum_{\gamma\in G}\theta(\gamma)Z_\gamma.
$$

The character table is invertible, so these form a basis.  Moreover

$$
[E_\alpha,F_\beta]=Z'_{\alpha\beta},
\qquad [E_\alpha,E_\beta]=[F_\alpha,F_\beta]=0.
$$

For fixed $\theta$, the pairs $(\alpha,\beta)$ with $\alpha\beta=\theta$ form a perfect matching.  Therefore this is a nice basis, and its graph is $K_{s,s}$, hence connected.  Thus:

#### Proposition 4.2
There is a connected nice basis on $\mathfrak h_3^{\oplus s}$ if and only if $s$ is a power of $2$, and for each power $s=2^m$ there is exactly one connected class.  $\square$

---

### 5. Counting all bases

Proposition 4.2 gives

$$
c_s=\begin{cases}
1,&s=2^m\text{ for some }m\ge0,\\
0,&\text{otherwise.}
\end{cases}
$$

By the component product formula (3.1),

$$
\sum_{n\ge0}\nu(\mathfrak h_3^{\oplus n})t^n
=\prod_{m\ge0}\frac1{1-t^{2^m}}.
$$

Thus

$$
\nu(\mathfrak h_3^{\oplus n})=b(n),
$$

the number of partitions of $n$ into powers of $2$.  For the algebra in the question, $n=r=2k$, so

$$
\boxed{\nu(\mathfrak g_k)=b(2k)
=[t^{2k}]\prod_{m\ge0}\frac1{1-t^{2^m}}.}
$$

The first values are

$$
\nu(\mathfrak g_1)=b(2)=2,\quad
\nu(\mathfrak g_2)=b(4)=4,\quad
\nu(\mathfrak g_3)=b(6)=6,\quad
\nu(\mathfrak g_4)=b(8)=10.
$$

Representatives are disjoint sums of Walsh--Hadamard blocks: a partition

$$
2k=\sum_{m\ge0}a_m2^m
$$

means taking $a_m$ connected blocks of size $2^m$.  Blocks of different sizes give different connected components of the diagram, and equal-size blocks are interchangeable by a permutation, so unordered partitions are exactly the equivalence classes.

This completes the proof.

## Source

Jonas Deré and Jeroen Gantois, *Nice bases for Lie algebras*, **arXiv:2603.16540v1**, §1, **the unnumbered discussion immediately after Question 1.3, p. 2**, which singles out $\bigoplus_{i=1}^{2k}\mathfrak h_3$ and states that its exact number of nice bases is unknown in general. Nice bases and their equivalence are Definitions 1.1–1.2, pp. 1–2.

[Selected family (PDF, p. 2)](https://arxiv.org/pdf/2603.16540v1#page=2) · [arXiv:2603.16540v1](https://arxiv.org/abs/2603.16540v1)
