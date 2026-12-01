# HYM001 · A formula for non-k-gonal-pyramidal numbers

*HY4*

## Problem

For an integer $k\ge9$, define the $k$-gonal-pyramidal numbers by

$$
P_k(m)=\frac{m(m+1)((k-2)m-(k-5))}{6},\qquad m\ge1.
$$

Let $a(n)$ be the $n$-th positive integer, in increasing order, that is not equal to $P_k(m)$ for any positive integer $m$. For each positive integer $n$, put

$$
h=\left\lfloor\left(\frac{6n}{k-2}\right)^{1/3}\right\rfloor.
$$

Prove or disprove that, for every integer $k\ge9$ and every positive integer $n$,

$$
a(n)=
\begin{cases}
n+h+1,&6n\ge h^3(k-2)+3h^2(k-1)+h(2k-1)+6,\\
n+h-1,&6n\le h(h-1)\bigl(h(k-2)+k+1\bigr),\\
n+h,&\text{otherwise}.
\end{cases}
$$

## Solution

### Literature note

The displayed formula is exactly the formula proposed as **Conjecture 1** for $k\ge 9$ by Chai Wah Wu in *Algorithms for Complementary Sequences*, **INTEGERS 25 (2025), A95**; Wu proves it for $3\le k\le 8$ in Theorem 9, Equation (6). The complement-rank lemma also appears in the work of Lambek–Moser and Mortici (Mortici, *Remarks on Complementary Sequences*, Theorem 2.2).  In the cited form its hypotheses are $B_0=0<B_1<\cdots$ and $B_m-m\to\infty$; these hold here by (1) and (2) below.  The short proof of the lemma is included, so no external theorem is used as a black box.  References:

- C. W. Wu, “Algorithms for Complementary Sequences,” <https://math.colgate.edu/~integers/z95/z95.pdf>, DOI <https://doi.org/10.5281/zenodo.17535229>, arXiv <https://arxiv.org/abs/2409.05844>.
- J. Lambek and L. Moser, “Inverse and Complementary Sequences of Natural Numbers,” *Amer. Math. Monthly* 61(7) (1954), 454–458, DOI <https://doi.org/10.2307/2308078>.
- C. Mortici, “Remarks on Complementary Sequences,” <https://www.fq.math.ca/Papers1/48-4/Mortici.pdf>.

Below I prove the needed rank lemma from scratch, so the argument is self-contained.

### Proof

Write $A=k-2$; thus $A\ge 7$.  Extend the definition by setting $P_k(0)=0$.  In terms of $A$,

$$
P_k(m)=\frac{m(m+1)(Am-A+3)}6
      =\frac{A m^3+3m^2+(3-A)m}{6}\qquad(m\ge 0),
$$

and

$$
P_k(m+1)-P_k(m)=\frac{(m+1)(Am+2)}2>0\qquad(m\ge 0).
\tag{1}
$$

Define

$$
D_m:=P_k(m)-m\qquad(m\ge 0).
$$

From (1),

$$
D_{m+1}-D_m
=\frac{(m+1)(Am+2)}2-1
$$

is $0$ for $m=0$ and positive for $m\ge1$.  Hence $D_0=D_1=0$, the sequence $D_m$ is nondecreasing and unbounded.  Also

$$
D_m=\frac{m(m-1)(Am+A+3)}6
    =\frac{m(m-1)\bigl(m(k-2)+k+1\bigr)}6.
\tag{2}
$$

#### Complement-rank lemma

For fixed $n\ge1$, let

$$
r:=\max\{m\ge0:D_m<n\}.
$$

This set is nonempty (it contains $0$ and $1$) and finite ($D_m\to\infty$), and $r\ge1$.  By maximality,

$$
D_r<n\le D_{r+1}.
\tag{3}
$$

The left inequality gives $P_k(r)<n+r$; the right gives
$n+r<P_k(r+1)$.  Therefore the positive integers $\le n+r$ contain exactly
$r$ pyramidal numbers, namely $P_k(1),\dots,P_k(r)$, and $n+r$ itself is not
pyramidal.  Consequently exactly $n$ non-pyramidal integers are $\le n+r$,
and $n+r$ is one of them.  Thus

$$
a(n)=n+r.
\tag{4}
$$

This is the positive-index form of the standard Lambek–Moser/Mortici lemma; the
short proof above verifies all hypotheses directly.

#### Locating $r$

Let

$$
h=\left\lfloor\left(\frac{6n}{A}\right)^{1/3}\right\rfloor.
$$

Equivalently,

$$
A h^3\le 6n < A(h+1)^3.
\tag{5}
$$

Let $L$ and $U$ denote the two threshold expressions in the statement:

$$
L=h(h-1)\bigl(Ah+k+1\bigr),
$$

$$
U=A h^3+3(k-1)h^2+(2k-1)h+6.
$$

Using $k=A+2$ and (2),

$$
L=6D_h,
\tag{6}
$$

while

$$
\begin{aligned}
U
&=A h^3+(3A+3)h^2+(2A+3)h+6\\
&=h(h+1)(Ah+2A+3)+6\\
&=6D_{h+1}+6
 =6(D_{h+1}+1).
\end{aligned}
\tag{7}
$$

Since $D$ is nondecreasing, $D_{h+1}\ge D_h$, so $U=L+6(D_{h+1}-D_h)+6>L$.  Thus the first two alternatives are disjoint.

We shall use two consequences of (5).

**Lower bracketing.**  If $h\ge2$, then

$$
\begin{aligned}
Ah^3-6P_k(h-1)
&=Ah^3-h(h-1)(Ah-2A+3)\\
&=h\bigl((3A-3)h-(2A-3)\bigr)>0,
\end{aligned}
$$

because $A\ge7$ and, for $h\ge2$, the factor is at least
$2(3A-3)-(2A-3)=4A-3>0$.  Hence $P_k(h-1)<Ah^3/6\le n$.  Since $h-1>0$,

$$
D_{h-1}=P_k(h-1)-(h-1)<n.
\tag{8}
$$

**Upper bracketing.**  For every $h\ge0$, formula (2) with $m=h+2$ gives

$$
\begin{aligned}
6D_{h+2}-A(h+1)^3
&=(h+2)(h+1)(Ah+3A+3)-A(h+1)^3\\
&=(3A+3)h^2+(8A+9)h+5A+6>0.
\end{aligned}
$$

Together with the strict upper inequality in (5),

$$
D_{h+2}>\frac{A(h+1)^3}{6}>n.
\tag{9}
$$

Now examine the three branches.

1. Suppose $6n\ge U$.  By (7), $n\ge D_{h+1}+1>D_{h+1}$.  By (9),
   $D_{h+2}>n$.  Thus

   $$
   D_{h+1}<n<D_{h+2}.
   $$

   Since $D$ is nondecreasing, the largest $m$ with $D_m<n$ is
   $r=h+1$.  By (4), $a(n)=n+h+1$.

2. Suppose $6n\le L$.  Then $h\neq0,1$,
   since $L=0$ in those cases while $6n>0$; hence $h\ge2$.  By (6),
   $n\le D_h$, and by (8), $D_{h-1}<n$.  Therefore

   $$
   D_{h-1}<n\le D_h,
   $$

   so $r=h-1$, and (4) gives $a(n)=n+h-1$.

3. Suppose neither of the first two inequalities holds.  From $6n<U$ and
   (7),

   $$
   n<D_{h+1}+1.
   $$

   As $n$ and $D_{h+1}$ are integers, $n\le D_{h+1}$.  From $6n>L$
   and (6), $n>D_h$.  Hence

   $$
   D_h<n\le D_{h+1},
   $$

   so $r=h$, and (4) gives $a(n)=n+h$.

These are exactly the three alternatives in the statement.  Therefore the
proposed formula is true for every integer $k\ge9$ and every positive integer
$n$.

## Source

Chai Wah Wu, *Algorithms for Complementary Sequences*, **Integers 25 (2025), A95**, §2.2.4, Conjecture 1, pp. 11–12, referring to Equation (6) in Theorem 9. Here $h$ abbreviates the repeated floor expression in that equation.

[Journal article (PDF)](https://math.colgate.edu/~integers/z95/z95.pdf) · [arXiv:2409.05844](https://arxiv.org/abs/2409.05844)
