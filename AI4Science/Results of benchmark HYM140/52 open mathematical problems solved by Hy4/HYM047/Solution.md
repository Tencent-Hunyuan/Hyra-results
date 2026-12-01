# HYM047 · Finite representation counts with no uniform bound

*HY4*

## Problem

Let $x=(x_n)_{n\ge1}$ be a sequence of positive real numbers with $\sum_{n=1}^\infty x_n<\infty$. Define its achievement set and representation-count function by

$$
E(x)=\left\{\sum_{n=1}^{\infty}\varepsilon_nx_n:
\varepsilon_n\in\{0,1\}\right\},
$$

$$
F_x(t)=\#\left\{\varepsilon\in\{0,1\}^{\mathbb N}:
\sum_{n=1}^{\infty}\varepsilon_nx_n=t\right\},\qquad t\in E(x).
$$

Does there exist such a sequence $x$ for which

$$
F_x(t)<\infty\quad\text{for every }t\in E(x),
\qquad
\sup_{t\in E(x)}F_x(t)=\infty?
$$

Thus every subsum must have finitely many representations, while these finite counts are unbounded. Both countably infinite and continuum-sized sets of representations are excluded.

## Solution

The answer to the question is **yes**. The construction below is self-contained.

The exact question was recorded as open by Głąb and Marchwicki, *Cardinal functions of purely atomic measures*, Results Math. **75** (2020), article 141, Problem 2.12 (arXiv:1911.01206), and was again recorded as open by Marchwicki and Żmija, *Bounded ranges of cardinal functions*, arXiv:2508.13016. Those papers are cited here only for context; no external theorem is used in the proof below.

---

### 1. A representation-count reformulation

It is convenient to index the forthcoming sequence by a countable set rather than by $\mathbb N$. This is harmless: any bijection to $\mathbb N$ leaves $F_x$ unchanged.

For a representation $C\subseteq I$ of a value $t=\sum_{a\in C}x_a$, put $B=C$ and $A=I\setminus B$. Another representation $C'$ of the same $t$ is uniquely encoded by

$$
D=C'\setminus C\subseteq A,\qquad E=C\setminus C'\subseteq B,
$$

and the equality of the two subsums is exactly

$$
\sum_{a\in D}x_a=\sum_{a\in E}x_a.
$$

Thus, if

$$
\mathcal Z_x=\left\{z\in\{-1,0,1\}^I:\sum_{a\in I}z_ax_a=0\right\},
$$

with

$$
P_z=\{a:z_a=1\},\qquad N_z=\{a:z_a=-1\},
$$

then

$$
F_x\!\left(\sum_{a\in B}x_a\right)
=
\#\{z\in\mathcal Z_x:P_z\subseteq I\setminus B,\ N_z\subseteq B\}.
\tag{1}
$$

We shall construct $x$ for which $\mathcal Z_x$ has a very simple description.

---

### 2. The incidence space

Let

$$
I=\{(p,q,i,j):1\le p<q,\ 1\le i\le p,\ 1\le j\le q\}.
$$

For $n\ge1$ and $1\le i\le n$, define

$$
G_{n,i}
=
\{(p,n,j,i):p<n,\ 1\le j\le p\}
\cup
\{(n,q,i,j):q>n,\ 1\le j\le q\}.
\tag{2}
$$

Thus $G_{n,i}$ consists of all coordinates in which the level $n$ appears with label $i$. We shall use the following elementary facts:

$$
G_{n,i}\cap G_{n,k}=\varnothing\quad(i\ne k),
\tag{3}
$$

and, if $p<q$,

$$
G_{p,i}\cap G_{q,j}=\{(p,q,i,j)\}.
\tag{4}
$$

For a vector $y=(y_a)_{a\in I}$ with absolutely summable coordinates, write

$$
S_{n,i}(y)=\sum_{a\in G_{n,i}}y_a.
$$

Let

$$
\mathcal W=\{y\in \ell^1(I): S_{n,i}(y)=S_{n,k}(y)
\text{ for all }n\text{ and all }1\le i,k\le n\}.
$$

So $y\in\mathcal W$ means that, for each $n$, all sets $G_{n,i}$ have the same $y$-mass.

We shall construct $x\in\ell^1_+(I)\cap\mathcal W$ with two properties:

1. for every $p$, the sets $G_{p,1},\dots,G_{p,p}$ are genuine representations of the same positive number $a_p$;
2. the only sign relations in $\mathcal Z_x$ are the forced ones of the following form: for one level $p$ and numbers $\beta_i\in\{-1,0,1\}$ with $\sum_i\beta_i=0$, set

   $$
   z_{(p,q,i,j)}=\beta_i,\qquad z_{(h,p,j,i)}=\beta_i,
   $$

   and set all other coordinates of $z$ equal to $0$.

Then $F_x(a_p)=p$, while every fiber is finite.

---

### 3. A positive generic realization inside $\mathcal W$

Let $\mathcal W_{\mathrm{fin}}^{\mathbb Z}$ be the set of all nonzero, finitely supported, integer-valued vectors $u$ such that $u\in\mathcal W$. This set is countable.

For each block $(p,q)$, let

$$
P_{p,q}=\sum_{i=1}^p\sum_{j=1}^q \mathbf 1_{\{(p,q,i,j)\}}.
$$

Then $P_{p,q}\in\mathcal W_{\mathrm{fin}}^{\mathbb Z}$: on level $p$, every $G_{p,i}$ receives mass $q$, and on level $q$, every $G_{q,j}$ receives mass $p$.

Choose an enumeration $(u_m)_{m\ge1}$ of $\mathcal W_{\mathrm{fin}}^{\mathbb Z}$ with the following property:

$$
\text{if }u_m\text{ has a negative coordinate in the block }(p,q),
\text{ then }P_{p,q}\text{ occurs earlier in the enumeration.}
\tag{5}
$$

Such an enumeration exists. Indeed, fix any enumeration $v_1,v_2,\dots$ of $\mathcal W_{\mathrm{fin}}^{\mathbb Z}$ and list the blocks as $B_1,B_2,\dots$. At stage $s$, first output $P_{B_s}$ if it has not yet been output; then output, in order of their original indices, all still unoutput $v_j$ with $j\le s$ whose negative-coordinate block indicators have already been output. Every $v_j$ is eventually output, because it has only finitely many negative-coordinate blocks, and the required block indicators are output after finitely many stages.

Now define positive coefficients $\eta_m$ by

$$
A_m=\prod_{\ell=1}^m(1+\|u_\ell\|_1),
\qquad
\eta_m=\frac{3^{-m}}{A_m}.
\tag{6}
$$

Then $\eta_m\|u_m\|_1\le 3^{-m}$, so

$$
\sum_{m=1}^{\infty}\eta_m\|u_m\|_1<\infty.
$$

Hence

$$
x=\sum_{m=1}^{\infty}\eta_m u_m
\tag{7}
$$

is a well-defined element of $\ell^1(I)$. Since each $u_m\in\mathcal W$ and the series converges absolutely, $x\in\mathcal W$.

We check positivity. Fix a coordinate $a$ lying in a block $B$. Let $m_B$ be the index at which $P_B$ was enumerated. By (5), no $u_\ell$ with $\ell<m_B$ has a negative coordinate at $a$. Also, from (6),

$$
\sum_{\ell>m}\eta_\ell\|u_\ell\|_1<\frac{\eta_m}{2}
\qquad\text{for every }m.
\tag{8}
$$

Indeed, for $\ell>m$,

$$
\eta_\ell\|u_\ell\|_1
=
\frac{3^{-\ell}\|u_\ell\|_1}{A_\ell}
<
\frac{3^{-\ell}}{A_m},
$$

and summing over $\ell>m$ gives (8). Hence

$$
x_a
\ge
\eta_{m_B}
-
\sum_{\ell>m_B}\eta_\ell |(u_\ell)_a|
>
\frac{\eta_{m_B}}2>0.
$$

Thus $x\in\ell^1_+(I)$.

The same dominance estimate gives the key separation property. If $z\in\{-1,0,1\}^I$ and $z\cdot u_m\ne0$ for some $m$, let $m_0$ be the least such $m$. Since $u_{m_0}$ has integer coefficients, $z\cdot u_{m_0}$ is a nonzero integer, so $|z\cdot u_{m_0}|\ge1$. By minimality and (8),

$$
\left|
z\cdot x
\right|
\ge
\eta_{m_0}|z\cdot u_{m_0}|
-
\sum_{m>m_0}\eta_m|z\cdot u_m|
\ge
\eta_{m_0}
-
\sum_{m>m_0}\eta_m\|u_m\|_1
>
\frac{\eta_{m_0}}2>0.
\tag{9}
$$

Therefore

$$
z\in\mathcal Z_x
\quad\Longrightarrow\quad
z\cdot u=0\text{ for every }u\in\mathcal W_{\mathrm{fin}}^{\mathbb Z}.
\tag{10}
$$

The converse will follow from the classification in the next section.

---

### 4. Classification of the unavoidable sign relations

Let $z\in\{-1,0,1\}^I$ satisfy

$$
z\cdot u=0\qquad\text{for every }u\in\mathcal W_{\mathrm{fin}}^{\mathbb Z}.
\tag{11}
$$

We shall show that $z$ is supported on one level.

Set

$$
\beta_{1,1}=0,
\qquad
\beta_{n,i}=z_{(1,n,1,i)}\quad(n>1).
\tag{12}
$$

We claim that

$$
z_{(p,q,i,j)}=\beta_{p,i}+\beta_{q,j}
\qquad(p<q).
\tag{13}
$$

This is already true for $p=1$ by definition. Let $1<p<q$.

First, fix $i\in\{2,\dots,p\}$ and $j\in\{1,\dots,q\}$. Consider the finitely supported integer vector $u$ with coefficients

$$
u_{(1,p,1,i)}=1,\quad
u_{(1,p,1,1)}=-1,\quad
u_{(p,q,i,j)}=-1,\quad
u_{(p,q,1,j)}=1.
$$

All level sums $S_{n,\ell}(u)$ are $0$, so $u\in\mathcal W_{\mathrm{fin}}^{\mathbb Z}$. Applying (11) gives

$$
z_{(1,p,1,i)}-z_{(1,p,1,1)}-z_{(p,q,i,j)}+z_{(p,q,1,j)}=0.
\tag{14}
$$

Second, consider the vector $v$ with coefficients

$$
v_{(1,p,1,1)}=1,\quad
v_{(1,q,1,j)}=1,\quad
v_{(p,q,1,j)}=-1.
$$

Again $v\in\mathcal W_{\mathrm{fin}}^{\mathbb Z}$ (level $1$ has only one label; on levels $p$ and $q$ the relevant level sums vanish). Thus

$$
z_{(1,p,1,1)}+z_{(1,q,1,j)}-z_{(p,q,1,j)}=0.
\tag{15}
$$

Using (12), equation (15) gives

$$
z_{(p,q,1,j)}=\beta_{p,1}+\beta_{q,j}.
$$

Inserting this into (14) yields

$$
z_{(p,q,i,j)}=\beta_{p,i}+\beta_{q,j}.
$$

So (13) is proved.

Next, for any block $(p,q)$, the positive block vector $P_{p,q}$ belongs to $\mathcal W_{\mathrm{fin}}^{\mathbb Z}$. Hence

$$
0=z\cdot P_{p,q}
=
\sum_{i=1}^p\sum_{j=1}^q(\beta_{p,i}+\beta_{q,j})
=
q\sum_{i=1}^p\beta_{p,i}
+
p\sum_{j=1}^q\beta_{q,j}.
\tag{16}
$$

Taking $p=1$ gives

$$
\sum_{j=1}^q\beta_{q,j}=0
\qquad(q>1),
\tag{17}
$$

and also $\beta_{1,1}=0$. Therefore

$$
\sum_{i=1}^n\beta_{n,i}=0\quad\text{for every }n.
\tag{18}
$$

Now fix $n>1$. Since $z_{(1,n,1,i)}=\beta_{n,i}\in\{-1,0,1\}$, and the sum of the $\beta_{n,i}$'s is $0$, either all $\beta_{n,i}=0$, or the set $\{\beta_{n,1},\dots,\beta_{n,n}\}$ contains both $1$ and $-1$.

Suppose two distinct levels $p<q$ are nonzero. Then level $p$ contains indices $i_+,i_-$ with

$$
\beta_{p,i_+}=1,\qquad \beta_{p,i_-}=-1.
$$

For any $j$, (13) gives

$$
\beta_{p,i_+}+\beta_{q,j}\in\{-1,0,1\},
\qquad
\beta_{p,i_-}+\beta_{q,j}\in\{-1,0,1\}.
$$

Thus

$$
1+\beta_{q,j}\in\{-1,0,1\}
\quad\text{and}\quad
-1+\beta_{q,j}\in\{-1,0,1\},
$$

whose intersection forces $\beta_{q,j}=0$. Hence level $q$ is zero, a contradiction.

So at most one level is nonzero. Conversely, if one level $p$ carries values $\beta_i\in\{-1,0,1\}$ with $\sum_i\beta_i=0$, and all other levels are zero, then the corresponding $z$ satisfies $z\cdot u=0$ for every $u\in\mathcal W$; indeed,

$$
z\cdot u
=
\sum_{i=1}^p \beta_i S_{p,i}(u)
=
\left(\sum_{i=1}^p\beta_i\right)S_{p,1}(u)
=
0.
$$

Combining this with (9) and (10), we have proved:

> **Classification of sign relations.**  
> $\mathcal Z_x$ consists exactly of those $z$ for which there is one level $p$ and $\beta_i\in\{-1,0,1\}$ with $\sum_i\beta_i=0$ such that
>
> $$
> z_{(p,q,i,j)}=\beta_i,\qquad z_{(h,p,j,i)}=\beta_i,
> $$
>
> and all other coordinates are $0$.

In particular, nontrivial elements of $\mathcal Z_x$ are supported at exactly one level, and at that level they have equally many $+1$'s and $-1$'s.

---

### 5. Every fiber is finite

Let $C\subseteq I$ be any representation, with value $t=\sum_{a\in C}x_a$. Put $B=C$ and $A=I\setminus B$. By (1), $F_x(t)$ is the number of sign relations $z\in\mathcal Z_x$ such that

$$
P_z\subseteq A,\qquad N_z\subseteq B.
$$

For each level $n$, define

$$
Z_n(C)=\{i:G_{n,i}\cap C=\varnothing\},
\qquad
O_n(C)=\{i:G_{n,i}\subseteq C\}.
\tag{19}
$$

A relation supported at level $n$ and accepted by the orientation $C$ is obtained by choosing

$$
D\subseteq Z_n(C),\qquad E\subseteq O_n(C),
\qquad |D|=|E|,
\tag{20}
$$

and putting $\beta_i=1$ on $D$, $\beta_i=-1$ on $E$, and $\beta_i=0$ otherwise.

We claim that at most one level $n$ can have both $Z_n(C)$ and $O_n(C)$ nonempty. Suppose $p<q$ and both levels are of this kind. Choose

$$
i_0\in Z_p(C),\quad i_1\in O_p(C),\quad
j_0\in Z_q(C),\quad j_1\in O_q(C).
$$

By (4), the coordinate $(p,q,i_0,j_1)$ lies in both $G_{p,i_0}$ and $G_{q,j_1}$. But $G_{p,i_0}\subseteq A$ and $G_{q,j_1}\subseteq B$, a contradiction.

Hence only one level can contribute nonempty accepted relations. If no level contributes, then $F_x(t)=1$. If level $n$ is the unique contributing level, the two sets $Z_n(C)$ and $O_n(C)$ are disjoint subsets of $\{1,\dots,n\}$, and

$$
F_x(t)
=
\sum_{k\ge0}
\binom{|Z_n(C)|}{k}\binom{|O_n(C)|}{k}
\le
2^{|Z_n(C)|+|O_n(C)|}
\le 2^n<\infty.
\tag{21}
$$

Therefore $F_x(t)<\infty$ for every $t\in E(x)$.

---

### 6. The finite multiplicities are unbounded

Because $x\in\mathcal W$, for every $p$ the common value

$$
a_p=\sum_{a\in G_{p,i}}x_a
\qquad(1\le i\le p)
$$

is well-defined and positive. We show that

$$
F_x(a_p)=p
\qquad(p\ge2).
\tag{22}
$$

Take $C=G_{p,1}$. Then $t=\sum_{a\in C}x_a=a_p$.

For the same level $p$, the sets $G_{p,i}$ are pairwise disjoint by (3), so

$$
O_p(C)=\{1\},
\qquad
Z_p(C)=\{2,\dots,p\}.
$$

If $q\ne p$, then every $G_{q,j}$ meets $G_{p,1}$ in exactly one point by (4), and no $G_{q,j}$ is contained in $G_{p,1}$. Thus

$$
Z_q(C)=O_q(C)=\varnothing
\qquad(q\ne p).
$$

So only level $p$ contributes. Formula (21) gives

$$
F_x(a_p)
=
\sum_{k\ge0}\binom{p-1}{k}\binom{1}{k}
=
1+(p-1)=p.
$$

As $p\to\infty$, these finite values are unbounded. Finally choose any bijection $I\to\mathbb N$ and transport the coordinates $x_a$ to a usual sequence $(x_n)$. This does not change $E(x)$ or any representation count.

Thus the required sequence exists.

$$
\boxed{\text{Yes.}}
$$

## Source

Szymon Głąb and Jacek Marchwicki, *Cardinal functions of purely atomic measures*, **arXiv:1911.01206v1**, **Problem 2.12, PDF p. 7**. Published in **Results in Mathematics 75 (2020), Article 141**.

Restated in Szymon Głąb and Franciszek Prus-Wiśniowski, *Achievement sets — current results and open problems*, **arXiv:2512.17285v1**, **Problem 30, PDF p. 11**.

[Original Problem 2.12 (PDF, p. 7)](https://arxiv.org/pdf/1911.01206v1#page=7) · [Survey Problem 30 (PDF, p. 11)](https://arxiv.org/pdf/2512.17285v1#page=11)
