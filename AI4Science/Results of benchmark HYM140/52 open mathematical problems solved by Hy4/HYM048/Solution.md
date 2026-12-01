# HYM048 · Achievability of the boundary of a Cantorval

*HY4*

## Problem

For a positive summable sequence $u=(u_n)_{n\ge1}$, define

$$
E(u)=\left\{\sum_{n=1}^{\infty}\varepsilon_nu_n:
\varepsilon_n\in\{0,1\}\right\}.
$$

A set of this form is called **achievable**. A **Cantorval** here is a compact subset of $\mathbb R$ homeomorphic to the set obtained by adjoining to the ternary Cantor set all open intervals removed at odd-numbered construction steps. Finite unions of closed intervals are excluded.

If $E(x)$ is an achievable Cantorval, must there exist a positive summable sequence $y=(y_n)_{n\ge1}$ such that

$$
\partial E(x)=E(y),
$$

where $\partial E(x)$ is the topological boundary in $\mathbb R$?

## Solution

**Answer: No.** The following explicit positive summable sequence $x$ gives an achievable Cantorval $E(x)$ whose boundary is not an achievement set. This answers negatively Problem 19 of the recent survey by Głąb and Prus-Wiśniowski.

### 1. External input and elementary facts

We use the Guthrie–Nymann classification theorem, in the corrected form due to Nymann and Sáenz.

> **Guthrie–Nymann–Sáenz classification theorem.** Let $u=(u_n)$ be positive and summable, with infinitely many nonzero terms, and let
>
> $$
> E(u)=\left\{\sum_{n\ge1}\varepsilon_nu_n:\varepsilon_n\in\{0,1\}\right\}.
> $$
>
> Then $E(u)$ is of exactly one of the following topological types: a finite union of closed intervals; a Cantor set; or the model Cantorval obtained from the ternary Cantor set by adjoining all open intervals removed at odd-numbered construction steps.

This is Theorem 1 of J. A. Guthrie and J. E. Nymann, *The topological structure of the set of subsums of an infinite series*, Colloquium Mathematicum **55** (1988), 323–327; the original proof had a gap, repaired by J. E. Nymann and R. A. Sáenz, *On a paper of Guthrie and Nymann on subsums of infinite series*, Colloquium Mathematicum **83** (2000), 1–4. We will use the explicit formulation with the model Cantorval as quoted in A. Bartoszewicz, M. Filipczak, S. Głąb, F. Prus-Wiśniowski and J. Swaczyna, *On generating regular Cantorvals connected with geometric Cantor sets*, Chaos, Solitons & Fractals **114** (2018), 468–473 (arXiv:1706.03523), Theorem 1 and the paragraph following it; see also S. Głąb and F. Prus-Wiśniowski, *Achievement sets — current results and open problems* (arXiv:2512.17285), Section 1.

For the sequence constructed below, $u_n>0$ for all $n$ and $\sum u_n<\infty$, so the hypotheses are satisfied.

We shall also use three elementary facts, proved here for completeness.

1. $E(u)$ is compact: the map $\{0,1\}^{\mathbb N}\to\mathbb R$, $(\varepsilon_n)\mapsto\sum\varepsilon_nu_n$, is continuous by absolute summability, and its domain is compact.
2. $E(u)$ is unchanged by permuting the terms of $u$.
3. If $T=\sum u_n$, then $E(u)=T-E(u)$, since $\varepsilon\mapsto(1-\varepsilon_n)$ is an involution of $\{0,1\}^{\mathbb N}$.

Thus for compact $E=E(u)$ we have $\partial E=E\setminus\operatorname{int}E$.

By a **gap** of a compact set $K$ we mean an open interval $(a,b)$ such that $a,b\in K$ and $(a,b)\cap K=\varnothing$. Such an interval is a bounded component of $\mathbb R\setminus K$.

### 2. The example

Let $q=\frac16$, and define

$$
x_{3n-2}=4q^n,\qquad x_{3n-1}=3q^n,\qquad x_{3n}=2q^n\qquad(n\ge1).
$$

Thus

$$
x=\left(\frac23,\frac12,\frac13,\frac19,\frac1{12},\frac1{18},\ldots\right),
$$

positive and summable. Put $E=E(x)$.

For one block the possible subset-sum coefficients are

$$
\Sigma=\{0,2,3,4,5,6,7,9\},
$$

so, grouping the three terms in each block,

$$
E=\left\{\sum_{n=1}^{\infty}\sigma_nq^n:\sigma_n\in\Sigma\right\}.
$$

Let

$$
A=\sum_{n\ge1}2q^n=\frac25,\qquad
C=\sum_{n\ge1}7q^n=\frac75,\qquad
S=\sum_{n\ge1}9q^n=\frac95.
$$

Then $S=\sum x_n$ and $C=S-A$.

#### 2.1. A large interval in $E$

Since $\Sigma$ contains every integer from $2$ to $7$,

$$
[A,C]\subset E.
$$

Indeed, if $t\in[A,C]$, write $v=t-A\in[0,1]$. Choose a base-$6$ expansion

$$
v=\sum_{n\ge1}p_nq^n,\qquad p_n\in\{0,1,2,3,4,5\},
$$

using the expansion $0.555\ldots$ for $1$. Then

$$
t=\sum_{n\ge1}(2+p_n)q^n,
$$

and $2+p_n\in\{2,3,4,5,6,7\}\subset\Sigma$. Hence $[A,C]\subset E$, and therefore

$$
(A,C)\subset\operatorname{int}E.
$$

#### 2.2. Infinitely many gaps accumulating at $A$

For $n\ge1$, define

$$
P_n=\sum_{j<n}2q^j+\sum_{j>n}9q^j,\qquad
Q_n=\sum_{j\le n}2q^j.
$$

The numbers $P_n,Q_n$ belong to $E$: $P_n$ is obtained by taking coefficients $2$ before $n$, $0$ at $n$, and $9$ after $n$; $Q_n$ is obtained by taking $2$ up to $n$ and $0$ afterwards.

Since $\sum_{j>n}q^j=q^n/5$, we have

$$
Q_n-P_n
=2q^n-\sum_{j>n}9q^j
=\left(2-\frac95\right)q^n
=\frac15q^n>0,
$$

$$
A-Q_n=\sum_{j>n}2q^j=\frac25q^n>0,
$$

and

$$
A-P_n
=2q^n+\sum_{j>n}2q^j-\sum_{j>n}9q^j
=\left(2-\frac75\right)q^n
=\frac35q^n>0.
$$

Thus $P_n<Q_n<A$ and $P_n,Q_n\to A$.

We verify that $(P_n,Q_n)$ is a gap. Choose an arbitrary digit sequence $(\sigma_j)\in\Sigma^{\mathbb N}$ and put

$$
z=\sum_{j\ge1}\sigma_jq^j\in E.
$$

It is enough to show that this $z$ is never in $(P_n,Q_n)$; quantifying over digit sequences also handles any non-uniqueness of expansions.

Suppose first that some $j<n$ is the first index for which $\sigma_j\ne2$. Then either $\sigma_j=0$ or $\sigma_j\ge3$.

If $\sigma_j=0$, then

$$
z\le \sum_{i<j}2q^i+\sum_{i>j}9q^i=:M_j^-.
$$

Now

$$
P_n-M_j^-
=
2q^j-7\sum_{i=j+1}^{n-1}q^i-9q^n
\ge
2q^j-9\sum_{i>j}q^i
=
\left(2-\frac{9q}{1-q}\right)q^j
=
\frac15q^j>0.
$$

Hence $z<P_n$.

If $\sigma_j\ge3$, then

$$
z\ge \sum_{i<j}2q^i+3q^j=:M_j^+,
$$

and

$$
M_j^+-Q_n
=
q^j-2\sum_{i=j+1}^{n}q^i
\ge
q^j-2\sum_{i>j}q^i
=
\left(1-\frac{2q}{1-q}\right)q^j
=
\frac35q^j>0.
$$

Hence $z>Q_n$.

If no such $j<n$ exists, then $\sigma_i=2$ for $i<n$. At the $n$th digit, either $\sigma_n=0$, in which case

$$
z\le \sum_{i<n}2q^i+\sum_{i>n}9q^i=P_n,
$$

or $\sigma_n\ge2$, in which case

$$
z\ge \sum_{i\le n}2q^i=Q_n.
$$

Thus $E\cap(P_n,Q_n)=\varnothing$; since $P_n,Q_n\in E$, this is a gap.

Moreover,

$$
P_{n+1}-Q_n=\sum_{j>n+1}9q^j>0,
$$

so the gaps are disjoint and ordered:

$$
P_1<Q_1<P_2<Q_2<\cdots<A.
$$

In particular, $E$ has infinitely many bounded complementary components. Therefore $E$ is not a finite union of closed intervals. It is also not a Cantor set, because it contains the non-degenerate interval $[A,C]$, whereas a Cantor set is totally disconnected. By the Guthrie–Nymann–Sáenz classification theorem, $E=E(x)$ is a Cantorval in the sense of the problem.

The gaps $(P_n,Q_n)$ approach $A$ from the left, so $A\in\partial E$. Since $S-E=E$, the reflection $r\mapsto S-r$ maps $\partial E$ onto itself; hence $C=S-A\in\partial E$. Also $(A,C)\subset\operatorname{int}E$. Therefore, for

$$
B:=\partial E,
$$

we have

$$
A,C\in B,\qquad (A,C)\cap B=\varnothing.
$$

### 3. A lemma on very large central gaps

The following elementary obstruction is the key.

> **Lemma.** Let $F=E(z)$ for a positive summable sequence $z$, and let $T=\sum z_n$. Suppose $a,b\in F$, $(a,b)\cap F=\varnothing$, $a=T-b$, and $d=b-a>T/2$. Then
>
> $$
> F\cap[0,a]=a-(F\cap[0,a]).
> $$

**Proof.** We may assume, after permuting $z$, that $z_1\ge z_2\ge\cdots>0$. Since $a\in F$, $a\ge0$, and $T=a+b$. The inequality $d=b-a>T/2=(a+b)/2$ gives $b>3a$, hence certainly $b>2a$.

First, some term satisfies $z_i\ge d$. Otherwise choose a representation of $b\in F$ and remove any used term $z_i$: then $0<z_i<d=b-a$, so $b-z_i\in F\cap(a,b)$, contradicting the lack of $F$-points in the gap.

Since $2d>T$, at most one term is $\ge d$; after the rearrangement,

$$
z_1\ge d>z_2.
$$

A representation of $b$ cannot omit $z_1$, because its value would then be at most

$$
T-z_1\le T-d=(a+b)-(b-a)=2a<b.
$$

So every representation of $b$ uses $z_1$. If such a representation also used some $z_i$ with $i\ge2$, then $z_i<d$, and removing $z_i$ would again give an $F$-point strictly between $a$ and $b$, impossible. Hence $b=z_1$.

Let

$$
F_0=E(z_2,z_3,\ldots).
$$

Then

$$
F=F_0\cup(b+F_0).
$$

The total mass of the tail is $T-z_1=T-b=a$, so $\max F_0=a$. Since $b>a$,

$$
F\cap[0,a]=F_0.
$$

Finally, for every $t=\sum_{i\ge2}\varepsilon_iz_i\in F_0$,

$$
a-t=\sum_{i\ge2}(1-\varepsilon_i)z_i\in F_0.
$$

Thus $F_0$, equivalently $F\cap[0,a]$, is symmetric about $a/2$. $\square$

### 4. The boundary is not achievable

Assume, for contradiction, that $B=\partial E=E(y)$ for some positive summable sequence $y$. Since $E\subset[0,S]$, the right endpoint $S$ belongs to $B$; hence

$$
\max B=S=\frac95.
$$

Therefore $\sum y_n=S$.

We have already seen that $(A,C)$ is a gap of $B$, with

$$
A=\frac25,\qquad C=\frac75,\qquad C-A=1>\frac{S}{2}=\frac9{10},\qquad A=S-C.
$$

Applying the lemma to $F=B$, $a=A$, $b=C$, we conclude that

$$
L:=B\cap[0,A]
$$

must satisfy $L=A-L$.

We now show that it does not. Let

$$
p=P_1=\sum_{j>1}9q^j=\frac{9q^2}{1-q}=\frac3{10}.
$$

Since $(P_1,Q_1)$ is a gap of $E$, $p\in B$. Also $p<A$, so $p\in L$. However

$$
A-p=\frac25-\frac3{10}=\frac1{10}.
$$

On the other hand,

$$
\frac1{10}=q\cdot\frac35,
$$

and $\frac35\in(A,C)$. Since $[A,C]\subset E$, taking block coefficient $\sigma_1=0$ gives

$$
q[A,C]\subset E.
$$

Thus the open interval $q(A,C)$ is contained in $\operatorname{int}E$, and in particular

$$
\frac1{10}\in q(A,C)\subset\operatorname{int}E.
$$

So $\frac1{10}\notin B$, while $p\in L$. This contradicts the required symmetry $L=A-L$.

Therefore no positive summable $y$ can satisfy $\partial E=E(y)$.

### 5. Conclusion

For the positive summable sequence

$$
x_{3n-2}=4\cdot6^{-n},\qquad x_{3n-1}=3\cdot6^{-n},\qquad x_{3n}=2\cdot6^{-n}\quad(n\ge1),
$$

the achievement set $E(x)$ is a Cantorval in the sense of the problem, but $\partial E(x)$ is not achievable. Hence the answer to the question is **no**.

This also gives a negative answer to Problem 19 in Głąb–Prus-Wiśniowski, *Achievement sets — current results and open problems* (arXiv:2512.17285), where the general implication was listed as open.

## Source

Szymon Głąb and Franciszek Prus-Wiśniowski, *Achievement sets — current results and open problems*, **arXiv:2512.17285v1**, **Problem 19, PDF p. 9**.

[Problem 19 (PDF, p. 9)](https://arxiv.org/pdf/2512.17285v1#page=9) · [arXiv:2512.17285v1](https://arxiv.org/abs/2512.17285v1)
