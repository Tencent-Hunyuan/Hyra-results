# HYM046 · Two achievable Cantorvals whose union is an interval

*HY4*

## Problem

For a positive summable sequence $u=(u_n)_{n\ge1}$, meaning $u_n>0$ and $\sum_{n=1}^\infty u_n<\infty$, define its achievement set by

$$
E(u)=\left\{\sum_{n=1}^{\infty}\varepsilon_nu_n:
\varepsilon_n\in\{0,1\}\right\}.
$$

A **Cantorval** here is a compact subset of $\mathbb R$ homeomorphic to the set obtained by adjoining to the ternary Cantor set all open intervals removed at odd-numbered construction steps. Finite unions of closed intervals are excluded.

Do there exist positive summable sequences $x=(x_n)_{n\ge1}$ and $y=(y_n)_{n\ge1}$ such that both $E(x)$ and $E(y)$ are Cantorvals and

$$
E(x)\cup E(y)=[0,S]
$$

for some $S>0$? In this setting the two sequences must have the same sum:

$$
\sum_{n=1}^{\infty}x_n=\sum_{n=1}^{\infty}y_n=S.
$$

## Solution

**Answer: yes.** In fact one may take the common total sum to be $S=1$. The construction below is explicit.

### 1. The only external result used, and one elementary lemma

We use the standard topological classification of achievement sets: if $u\in \ell^1\setminus c_{00}$, then $E(u)$ is exactly one of the following:

1. a finite union of closed intervals;
2. a set homeomorphic to the ternary Cantor set;
3. a Cantorval, i.e. a set homeomorphic to the ternary Cantor set with the open middle thirds removed at odd construction stages adjoined.

This is the Guthrie–Nymann theorem, with the gap in its original proof corrected by Nymann–Sáenz; we use the formulation recorded as Theorem 1 of Bartoszewicz–Filipczak–Szymonik, where the third alternative is explicitly identified with the Cantorval model used in this problem. See the references at the end.

We shall avoid needing the converse Kakeya criterion, which is often stated under an additional strict-decrease hypothesis; our first sequence has repeated terms. The following elementary sufficient criterion for not being a finite union of intervals is enough.

**Lemma 1 (infinitely many strict tail gaps).** Let $u=(u_n)$ be positive, summable and non-increasing, and write $r_n=\sum_{k>n}u_k$. If $u_n>r_n$ for infinitely many $n$, then $E(u)$ is not a finite union of closed intervals.

**Proof.** For any $n$ with $u_n>r_n$, the open interval $(r_n,u_n)$ is disjoint from $E(u)$: indeed, using any term $u_i$ with $i<n$ already gives a sum at least $u_n$; avoiding all such terms and taking $\varepsilon_n=1$ again gives a sum at least $u_n$; while avoiding all such terms and taking $\varepsilon_n=0$ gives a sum at most $r_n$. Since $u_n\to0$, such missing open intervals occur arbitrarily close to $0$. But $0\in E(u)$ is not isolated, because $u_n\in E(u)$ and $u_n\to0$. A finite union of closed intervals containing $0$ non-isolatedly must contain an initial interval $[0,\delta]$, contradiction. $\square$

We shall also use two standard identities, both immediate from the definition. If $c>0$, then $E(cu)=cE(u)$. If $T=\sum_n u_n<\infty$, then

$$
E(u)=T-E(u),
$$

because every subsum is complemented by the subsum of the remaining terms.

Finally, for positive summable $u$, compactness of $E(u)$ follows since $E(u)$ is the continuous image of the compact product $\{0,1\}^{\mathbb N}$ under $\varepsilon\mapsto\sum_n\varepsilon_nu_n$.

---

### 2. The construction

Let

$$
q=\frac16,\qquad \beta=\frac5{42},
$$

and let $a=(a_n)$ be the unscaled block sequence

$$
a_{3j+1}=3q^j,\qquad
a_{3j+2}=a_{3j+3}=2q^j\qquad (j=0,1,2,\dots).
$$

Thus

$$
a=(3,2,2,\tfrac36,\tfrac26,\tfrac26,\tfrac3{6^2},\tfrac2{6^2},\tfrac2{6^2},\dots).
$$

It is positive, non-increasing and

$$
\sum_{n\ge1}a_n=\sum_{j\ge0}7q^j=\frac7{1-q}=\frac{42}{5}.
$$

Put $A=E(a)$, and normalize by

$$
x_n=\beta a_n.
$$

Equivalently,

$$
x_{3j+1}=\frac5{14}\,6^{-j},\qquad
x_{3j+2}=x_{3j+3}=\frac5{21}\,6^{-j}\qquad (j\ge0).
$$

Then $x$ is positive, non-increasing, and $\sum_n x_n=1$. Write $X=E(x)=\beta A$.

Now set

$$
\mu=\frac25,\qquad c=1-\mu=\frac35,
$$

and define

$$
y=(c,\mu x_1,\mu x_2,\mu x_3,\dots).
$$

Since $c=3/5>\mu x_1=1/7$, and the tail $\mu x$ is a scalar multiple of a non-increasing sequence, $y$ is also positive and non-increasing. Moreover

$$
\sum_{n\ge1}y_n=c+\mu\sum_{n\ge1}x_n=\frac35+\frac25=1.
$$

Finally, by separating the first digit of $y$,

$$
Y:=E(y)=\{0,c\}+\mu X
      =\{0,\tfrac35\}+\tfrac25X. \tag{1}
$$

We will prove:

* $X$ and $Y$ are Cantorvals;
* $X\cup Y=[0,1]$.

---

### 3. A large interval inside $A$

The key self-contained observation is that, despite being a Cantorval, $A$ contains a fairly long central interval.

**Lemma 2.** With the notation above,

$$
A\supset \left[\frac{12}{5},\,6\right].
$$

Consequently,

$$
X\supset \left[\frac27,\frac57\right]. \tag{2}
$$

**Proof.** Let

$$
D=\{0,2,3,4,5,7\}
$$

be the set of subsums of one block $(3,2,2)$. Then

$$
A=D+qA.
$$

For $N\ge1$, define the finite-stage approximant

$$
A_N=\sum_{j=0}^{N-1}q^jD+\left[0,q^N\sum_n a_n\right]
   =\sum_{j=0}^{N-1}q^jD+\left[0,\frac{42}{5}\,6^{-N}\right].
$$

The tail lengths tend to $0$, so

$$
A=\bigcap_{N\ge1}A_N. \tag{3}
$$

Multiply $A_N$ by $6^{N-1}$. Since

$$
6^{N-1}\cdot \frac{42}{5}\,6^{-N}=\frac75,
$$

we get

$$
6^{N-1}A_N=\bigcup_{P\in\mathcal P_N}\left[P,P+\frac75\right],
$$

where

$$
\mathcal P_N=\left\{\sum_{j=0}^{N-1}d_j6^{N-1-j}:\ d_j\in D\right\}.
$$

We claim that

$$
\{m_N,m_N+1,\dots,6^N-1\}\subseteq\mathcal P_N,
\qquad
m_N:=\frac{2(6^N-1)}5. \tag{4}
$$

For $N=1$, $m_1=2$, and $\mathcal P_1=D$ contains $2,3,4,5$, so (4) holds. Suppose it holds for $N$. Let

$$
K\in\{m_{N+1},m_{N+1}+1,\dots,6^{N+1}-1\},
$$

and write $K=6Q+r$ with $0\le r\le5$. Since

$$
m_{N+1}=6m_N+2,
$$

we have $Q=\lfloor K/6\rfloor\in\{m_N,\dots,6^N-1\}$. If $r\neq1$, then $r\in D$, so $K=6Q+r\in\mathcal P_{N+1}$. If $r=1$, the same lower bound gives $6Q+1\ge6m_N+2$, hence $Q\ge m_N+1$. Therefore $Q-1\in\{m_N,\dots,6^N-1\}$, and

$$
K=6Q+1=6(Q-1)+7\in\mathcal P_{N+1},
$$

because $7\in D$. This proves (4).

From (4), consecutive starts $m_N,m_N+1,\dots,6^N-1$ with interval length $7/5>1$ give

$$
A_N\supset
\left[
\frac{m_N}{6^{N-1}},\
\frac{6^N-1+7/5}{6^{N-1}}
\right]
=
\left[
\frac{12}{5}-\frac{2}{5\cdot6^{N-1}},\
6+\frac{2}{5\cdot6^{N-1}}
\right].
$$

The intersection over $N$ of these nested intervals is exactly $[12/5,6]$. By (3),

$$
A\supset\left[\frac{12}{5},6\right].
$$

Multiplying by $\beta=5/42$ gives

$$
X\supset
\frac5{42}\left[\frac{12}{5},6\right]
=
\left[\frac27,\frac57\right],
$$

which is (2). $\square$

We also record the self-similarity consequence used below. Since $0\in D$,

$$
qA\subset A,
$$

so $q^kJ\subset A$ for every $k\ge0$ and every $J\subset A$. After normalization,

$$
q^kX\subset X. \tag{5}
$$

---

### 4. Both achievement sets are Cantorvals

#### The set $X$

By (2), $X$ contains the non-degenerate interval $[2/7,5/7]$, so it has non-empty interior.

Now compute strict tail gaps. For $j\ge0$,

$$
x_{3j+3}=\frac5{21}\,6^{-j},
$$

while the tail after this term is

$$
r_{3j+3}
=
\sum_{\ell>j}\left(\frac5{14}+\frac5{21}+\frac5{21}\right)6^{-\ell}
=
\sum_{\ell>j}\frac56\,6^{-\ell}
=
6^{-(j+1)}.
$$

Since

$$
\frac5{21}>\frac16,
$$

we have $x_{3j+3}>r_{3j+3}$ for every $j$. Lemma 1 shows that $X$ is not a finite union of closed intervals.

Thus $X$ has non-empty interior but is not a finite union of intervals. By the Guthrie–Nymann/Nymann–Sáenz classification, $X$ cannot be of Cantor type either (a Cantor set has empty interior). Hence $X$ is a Cantorval in the sense of the problem.

#### The set $Y$

By (1), $\mu X\subset Y$. Since $\mu>0$ and $X$ contains $[2/7,5/7]$, the set $Y$ contains

$$
\mu\left[\frac27,\frac57\right]
=
\left[\frac4{35},\frac27\right],
$$

so $Y$ has non-empty interior.

Let $s_n$ denote the tail after $y_n$. The first term already satisfies

$$
y_1=\frac35>\frac25=\sum_{n\ge2}y_n.
$$

More importantly, for every $j\ge0$, the term of $y$ corresponding to $x_{3j+3}$ is

$$
y_{3j+4}=\mu x_{3j+3}=\frac{2}{21}\,6^{-j},
$$

and its tail is exactly $\mu$ times the corresponding tail of $x$:

$$
s_{3j+4}=\mu\,6^{-(j+1)}=\frac{1}{15}\,6^{-j}.
$$

Since

$$
\frac2{21}>\frac1{15},
$$

we again have infinitely many strict inequalities $y_n>s_n$. Lemma 1 shows that $Y$ is not a finite union of closed intervals.

As before, $Y$ has non-empty interior and is not a finite union of intervals; by the classification theorem it is therefore a Cantorval.

---

### 5. The union is the whole interval

We first show that the lower half of $[0,1]$ is already covered by $X$ and the scaled copy $\mu X\subset Y$.

Let

$$
I=\left[\frac27,\frac57\right].
$$

By (2), $I\subset X$, and by (5), $q^kI\subset X$ for every $k\ge0$. Also $\mu I\subset\mu X$. Since

$$
\mu\cdot\frac57=\frac27,
$$

the two intervals $\mu q^kI$ and $q^kI$ meet, and

$$
q^k(\mu I\cup I)
=
\left[
\frac4{35}q^k,\ \frac57 q^k
\right]
\subset X\cup\mu X.
$$

Call this last interval $C_k$. Consecutive $C_k$'s overlap because

$$
\max C_{k+1}
=
\frac57\,q^{k+1}
=
\frac5{42}\,q^k
>
\frac4{35}\,q^k
=
\min C_k
$$

(the inequality is $5/42>4/35$). Hence

$$
\bigcup_{k\ge0}C_k=(0,\tfrac57].
$$

Also $0\in X$. Since $5/7>1/2$,

$$
[0,\tfrac12]\subset X\cup\mu X\subset X\cup Y. \tag{6}
$$

Both $X$ and $Y$ have total sum $1$, so they are symmetric:

$$
X=1-X,\qquad Y=1-Y.
$$

Let $t\in[1/2,1]$. Then $1-t\in[0,1/2]$, so by (6), $1-t\in X$ or $1-t\in Y$. Applying symmetry of $X$ or $Y$, respectively, gives $t\in X$ or $t\in Y$. Thus

$$
[\tfrac12,1]\subset X\cup Y.
$$

Together with (6),

$$
X\cup Y=[0,1].
$$

Since $X,Y\subseteq[0,1]$ automatically, this is an equality. Both are Cantorvals and both sums are $1$, so the requested $S$ may be taken as $S=1$.

---

### 6. Explicit answer

One convenient normalized pair is:

$$
x_{3j+1}=\frac5{14}\,6^{-j},\qquad
x_{3j+2}=x_{3j+3}=\frac5{21}\,6^{-j}\quad(j\ge0),
$$

i.e.

$$
x=\left(\frac5{14},\frac5{21},\frac5{21},
\frac5{84},\frac5{126},\frac5{126},\dots\right),
$$

and

$$
y=\left(\frac35,\frac25x_1,\frac25x_2,\frac25x_3,\dots\right)
=
\left(\frac35,\frac17,\frac2{21},\frac2{21},
\frac1{42},\frac1{63},\frac1{63},\dots\right).
$$

Then

$$
\sum_n x_n=\sum_n y_n=1,
$$

$E(x)$ and $E(y)$ are Cantorvals, and

$$
E(x)\cup E(y)=[0,1].
$$

---

### References

* J. A. Guthrie and J. E. Nymann, *The topological structure of the set of subsums of an infinite series*, Colloq. Math. **55** (1988), 323–327.
* J. E. Nymann and R. A. Sáenz, *On a paper of Guthrie and Nymann on subsums of infinite series*, Colloq. Math. **83** (2000), 1–4.
* A. Bartoszewicz, M. Filipczak and E. Szymonik, *Multigeometric sequences and Cantorvals*, Cent. Eur. J. Math. **12** (2014), 1000–1007; arXiv:1304.4218. Theorem 1 there records the classification in the form used above and explicitly identifies the third representative with the Cantorval model from the problem statement.
* S. Głąb and F. Prus-Wiśniowski, *Achievement sets—current results and open problems*, arXiv:2512.17285. The question answered here appears there as Problem 20.

## Source

Szymon Głąb and Franciszek Prus-Wiśniowski, *Achievement sets — current results and open problems*, **arXiv:2512.17285v1**, **Problem 20, PDF p. 9**.

[Problem 20 (PDF, p. 9)](https://arxiv.org/pdf/2512.17285v1#page=9) · [arXiv:2512.17285v1](https://arxiv.org/abs/2512.17285v1)
