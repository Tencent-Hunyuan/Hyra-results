# HYM082 · The growth of the Ohba number of K(3,b)

*HY4*

## Problem

For a finite simple graph $G$, its list chromatic number $\chi_\ell(G)$ is the least integer $r$ such that, for every assignment of a list of $r$ available colours to each vertex, there is a proper vertex colouring choosing each vertex's colour from its list. Write $\chi(G)$ for the ordinary chromatic number.

Let $b\ge1$ be an integer. Write $K_{3,b}$ for the complete bipartite graph with parts of sizes $3$ and $b$. For $t\ge0$, the join $K_t\vee K_{3,b}$ is obtained by taking a disjoint complete graph $K_t$ and adding every edge between it and $K_{3,b}$; $K_0$ is the empty graph.

Define

$$
\tau_0(3,b)=\min\{t\in\mathbb Z_{\ge0}:
\chi_\ell(K_t\vee K_{3,b})=\chi(K_t\vee K_{3,b})\}.
$$

Is

$$
\tau_0(3,b)=\Theta(\sqrt b)\qquad\text{as }b\to\infty?
$$

Explicitly, do there exist constants $c,C>0$ and an integer $b_0$ such that

$$
c\sqrt b\le\tau_0(3,b)\le C\sqrt b
\qquad\text{for all integers }b\ge b_0?
$$

## Solution

### Answer

**Yes.** More precisely,

$$
\frac16\sqrt b\leq \tau_0(3,b)\leq
\bigl\lfloor\sqrt{1323b}\bigr\rfloor+1
\le 38\sqrt b
$$

for every $b\geq36$. Hence $\tau_0(3,b)=\Theta(\sqrt b)$.

### Literature context

The question is exactly the case $s=0,\ a=3$ of Question 14 in

> K. Cano, E. Gutknecht, G. Kappaganthula, G. Miller, J. A. Mudrock, and E. Thornburgh, *On the Ohba Number and Generalized Ohba Numbers of Complete Bipartite Graphs*, Graphs and Combinatorics **42** (2026), paper 44. DOI: `10.1007/s00373-026-03039-3`; arXiv: `2403.06291v3`.

Their Theorems 8 and 9, specialized to $s=0$ and $a=3$, say that, for every integer $\ell\geq2$,

$$
\tau_0(3,b)\geq\ell
\quad\text{provided}\quad
b\geq 1+(\ell+1)\left\lceil\frac{\ell+1}{2}\right\rceil.
\tag{1}
$$

The hypotheses do hold: $s=0$ is nonnegative, $a=3>s+2=2$, $\ell\ge2$, and the displayed bound in (1) is at least $7$, so their additional hypothesis $b\geq a$ is automatic. To see the specialization:

- if $\ell$ is odd, then $2\mid\ell+1$, and Theorem 8 gives

  $$
  1+\binom{\ell+1}{\ell}\frac{\ell+1}{2}
  =1+(\ell+1)\frac{\ell+1}{2};
  $$

- if $\ell$ is even, then $q=\ell/2$ and $u=q$ in Theorem 9; since $\binom{u}{\ell}=0$, its bound is

  $$
  1+(\ell+1)(q+1)
  =1+(\ell+1)\frac{\ell+2}{2}.
  $$

Noel–Reed–Wu’s theorem that
$|V(G)|\leq2\chi(G)+1\Rightarrow\chi_\ell(G)=\chi(G)$
(J. A. Noel, B. A. Reed, H. Wu, *J. Graph Theory* **79** (2015), 86–102, DOI `10.1002/jgt.21819`) applies to all finite graphs. For the present graph it only gives $t\geq b-2$, a linear bound, so it does not settle the question. The proof below is self-contained: we prove (1) and the new matching upper bound, rather than using either as an unverified black box.

### 1. Preliminaries

Write

$$
J_{t,b}=K_t\vee K_{3,b}.
$$

Since $b\geq1$, $\chi(K_{3,b})=2$, and the chromatic number of a join is the sum of the chromatic numbers, so

$$
\chi(J_{t,b})=t+2.
\tag{2}
$$

Throughout the upper-bound argument put

$$
n=t+2.
$$

Let the clique be $W=\{w_1,\dots,w_t\}$, let the part of size $3$ be
$X=\{x_1,x_2,x_3\}$, and let the part of size $b$ be $Y=\{y_1,\dots,y_b\}$.

We first record the standard monotonicity fact used for the lower bound. For any graph $H$, let

$$
d(H)=\chi_\ell(H)-\chi(H).
$$

Then

$$
d(K_1\vee H)\leq d(H).
\tag{3}
$$

Indeed, if $\chi(H)=m$ and $d(H)=d$, take any $(m+d+1)$-assignment on $K_1\vee H$, give the new vertex any colour $c$ from its list, and delete $c$ from all other lists. At least $m+d$ colours remain at every old vertex, so $H$ can be coloured. Also $\chi(K_1\vee H)=m+1$, which proves (3). Consequently, if
$\chi_\ell(K_p\vee K_{3,b})>\chi(K_p\vee K_{3,b})$, then the same strict inequality holds for every $r\leq p$.

### 2. The lower bound

We prove (1) directly. Fix $\ell\ge2$, put $n=\ell+1$ and $t=n-2=\ell-1$. Let $Q$ be an $n$-set. Choose disjoint subsets $P_1,P_2\subseteq Q$ with

$$
|P_1|=|P_2|=\lfloor n/2\rfloor,
$$

and let $R=Q\setminus(P_1\cup P_2)$. Thus $R$ is empty if $n$ is even and has one element if $n$ is odd. Let $O$ be a disjoint set with

$$
|O|=\lceil n/2\rceil.
$$

Give every clique vertex the list $Q$, and set

$$
L(x_1)=P_2\cup O,\qquad
L(x_2)=P_1\cup O,\qquad
L(x_3)=Q.
\tag{4}
$$

These are all $n$-lists. On $Y$, use the following

$$
1+n|O|=1+n\lceil n/2\rceil
$$

distinct lists:

$$
\mathcal B=
\{Q\}\cup
\bigl\{(Q\setminus\{q\})\cup\{o\}:q\in Q,\ o\in O\bigr\}.
\tag{5}
$$

If $b$ is larger than this number, assign these lists to distinct vertices of $Y$ and give all remaining vertices of $Y$ the list $Q$. We claim that $J_{t,b}$ has no proper $L$-colouring.

A proper colouring of $W$ uses a set

$$
C=Q\setminus M
$$

for some $M\subseteq Q$ with $|M|=2$, because $|W|=n-2$. The residual lists on $X$ are

$$
U_1=(P_2\cap M)\cup O,\qquad
U_2=(P_1\cap M)\cup O,\qquad
U_3=M.
\tag{6}
$$

The vertex $x_3$ always receives some $m\in M$.

If the three vertices of $X$ use both colours of $M$, the range on $W\cup X$ contains
$C\cup M=Q$, so the $Y$-vertex with list $Q$ cannot be coloured.

Otherwise exactly one colour $m\in M$ is used on $X$; let $m'$ be the other element of $M$. We claim that at least one of $x_1,x_2$ must use a colour from $O$. Indeed, if $m\in P_1$, then $m\notin L(x_1)$; if $m\in P_2$, then $m\notin L(x_2)$; and if $m\in R$, it belongs to neither $L(x_1)$ nor $L(x_2)$. Since $x_3=m$ and neither $x_1$ nor $x_2$ may use $m'$, at least one of them is forced into $O$. Thus the range on $W\cup X$ contains

$$
C\cup\{m,o\}=(Q\setminus\{m'\})\cup\{o\}
$$

for some $o\in O$, which is one of the lists in (5). Hence no colouring exists.

Thus $J_{\ell-1,b}$ is not $(\ell+1)$-choosable whenever

$$
b\ge1+n\lceil n/2\rceil
 =1+(\ell+1)\left\lceil\frac{\ell+1}{2}\right\rceil.
$$

By (3), $J_{r,b}$ is not chromatic-choosable for every $0\le r\le\ell-1$, and therefore

$$
\tau_0(3,b)\ge\ell.
\tag{7}
$$

Now let $b\ge36$, put $x=\sqrt b/3\ge2$, and choose

$$
\ell=\lfloor x\rfloor.
$$

Then $\ell\ge2$. Moreover

$$
1+(\ell+1)\left\lceil\frac{\ell+1}{2}\right\rceil
\le
1+\frac{(\ell+1)(\ell+2)}2
\le
1+\frac{(x+1)(x+2)}2
\le b,
$$

where the last inequality follows from $x+1\le2x$, $x+2\le2x$, and $1\le x^2/4$, valid for $x\ge2$. By (7),

$$
\tau_0(3,b)\ge\ell=\left\lfloor\frac{\sqrt b}{3}\right\rfloor
\ge\frac{\sqrt b}{6}.
\tag{8}
$$

### 3. A local covering lemma for the upper bound

We now suppose that $t\ge14$ and that $L$ is an $n$-assignment of $J_{t,b}$ with no proper $L$-colouring. We shall prove a lower bound on $b$.

First, we may assume that the lists assigned to the vertices of $Y$ are pairwise distinct. If $y,y'$ have the same list and $J_{t,b}$ is uncolourable, then $J_{t,b}-y'$ is also uncolourable: any colouring of the latter would leave a colour in $L(y)=L(y')$ outside the range on $W\cup X$, and hence would extend to $y'$. Deleting duplicates therefore preserves uncolourability and can only decrease $b$. A lower bound on the reduced number of $Y$-vertices gives the same lower bound for the original one.

Also,

$$
L(x_1)\cap L(x_2)\cap L(x_3)=\varnothing.
\tag{9}
$$

For if a colour $c$ belongs to all three lists, colour all $x_i$ with $c$. Each clique list still has at least $n-1=t+1$ colours different from $c$, so $W$ can be greedily coloured with $t$ distinct colours avoiding $c$. The range on $W\cup X$ then has at most $t+1=n-1$ colours, so every $y\in Y$ has an available colour outside it.

#### Fixed-clique-set lemma

Fix a proper colouring of $W$, and let $C$ be its $t$-element set of colours. Put

$$
U_i=L(x_i)\setminus C.
$$

By (9), every tuple $a=(a_1,a_2,a_3)\in U_1\times U_2\times U_3$ uses at least two distinct colours. Write $D(a)=\{a_1,a_2,a_3\}$.

Let $\mathcal B$ be the set of distinct lists currently assigned to $Y$. Define

$$
\begin{aligned}
\mathcal P(C)&=
 \{B\in\mathcal B:C\subseteq B,\
 B\setminus C\subseteq D(a)\text{ for at least one }a\},\\[2mm]
\mathcal T(C)&=
 \{B\in\mathcal B:|B\cap C|=t-1,\
 B\setminus C=D(a)\text{ for some }a\text{ with }|D(a)|=3\}.
\end{aligned}
\tag{10}
$$

These families cover all tuples. To see this, fix $a$.

- If $|D(a)|=2$, then $C\cup D(a)$ has $n$ colours. Since the whole graph is uncolourable, some $B\in\mathcal B$ must equal $C\cup D(a)$, and this $B\in\mathcal P(C)$.
- If $|D(a)|=3$, a blocking $B$ must satisfy $B\subseteq C\cup D(a)$. Since $|B|=n=t+2$, either $C\subseteq B$, giving an element of $\mathcal P(C)$, or $|B\cap C|=t-1$, in which case $B\setminus C=D(a)$, giving an element of $\mathcal T(C)$.

Let $u_{(1)}\le u_{(2)}\le u_{(3)}$ be the ordered values of $|U_1|,|U_2|,|U_3|$. We claim that

$$
|\mathcal P(C)|+|\mathcal T(C)|
\ge \frac{u_{(1)}u_{(2)}}6.
\tag{11}
$$

Give each tuple weight $1/(6u_{(3)})$. A fixed $B\in\mathcal P(C)$ has a two-element complement $E=B\setminus C$. A tuple containing both colours of $E$ chooses two coordinates and assigns the two colours to them; there are six choices of ordered coordinates, and at most $u_{(3)}$ choices for the remaining coordinate. Hence $B$ covers at most $6u_{(3)}$ tuples. A fixed $B\in\mathcal T(C)$ has a three-element complement, so it covers at most $3!=6$ tuples. Thus every blocker has total weight at most $1$, while the total weight of all tuples is

$$
\frac{|U_1||U_2||U_3|}{6u_{(3)}}=
\frac{u_{(1)}u_{(2)}}6.
$$

Since the blockers cover all tuples, (11) follows.

We shall also use the following immediate consequence of the two-colour case above:

> every attainable two-element value set $D$ forces the distinct list $C\cup D$, and all these lists belong to $\mathcal P(C)$.

\tag{12}

### 4. Choice of many clique colourings

Choose one proper colouring of $W$, with assigned colours

$$
c_h\in L(w_h)\qquad(1\le h\le t)
$$

and range $C_0=\{c_1,\dots,c_t\}$. Since $|L(w_h)|=n=t+2$,

$$
|L(w_h)\setminus C_0|\ge2
\tag{13}
$$

for every $h$.

For each $h$ let

$$
S_h=\{k\in\{1,2,3\}:c_h\in L(x_k)\}.
$$

By (9), $S_h\ne\{1,2,3\}$, so the $S_h$'s fall into at most seven classes. Choose one class $S$ of maximum size and denote its size by $m$. Then

$$
m\ge\frac t7.
\tag{14}
$$

Because $t\ge14$, we have $m\ge2$.

Choose $r=\lfloor m/2\rfloor$ pairwise disjoint pairs $I=\{i,j\}$ whose indices belong to this class. For every such pair, use (13) to choose distinct colours

$$
e_i\in L(w_i)\setminus C_0,\qquad
e_j\in L(w_j)\setminus C_0.
$$

Write

$$
O_I=\{c_i,c_j\},\qquad E_I=\{e_i,e_j\},\qquad
C_I=(C_0\setminus O_I)\cup E_I.
\tag{15}
$$

Reassign only $w_i,w_j$ by $w_i\mapsto e_i,w_j\mapsto e_j$. Since $e_i,e_j\notin C_0$ and are distinct, $C_I$ is another proper clique colour range.

For $k\in\{1,2,3\}$, define

$$
M_k=C_0\setminus L(x_k),\qquad
X_k=L(x_k)\setminus C_0.
$$

Since $|L(x_k)|=n$ and $|C_0|=t=n-2$,

$$
|X_k|=|M_k|+2.
\tag{16}
$$

For a selected pair $I$, the residual list at $x_k$ for clique range $C_I$ is

$$
U_k(C_I)=L(x_k)\setminus C_I
=(X_k\setminus E_I)\cup(O_I\setminus M_k).
\tag{17}
$$

All selected $c_h$ have the same membership set $S$. We split into cases.

#### Case 1: $|S|=2$

Let $S=\{p,q\}$, and let $s$ be the remaining index. Every one of the $m$ colours in the chosen class misses $L(x_s)$, so $|M_s|\ge m$ and $O_I\subseteq M_s$. By (16)–(17),

$$
|U_s(C_I)|=|X_s\setminus E_I|\ge |X_s|-2=|M_s|\ge m.
\tag{18}
$$

Also $O_I\subseteq U_p(C_I)\cap U_q(C_I)$.

For each $\alpha\in O_I$ and $\gamma\in U_s(C_I)$, the two-element set
$\{\alpha,\gamma\}$ is attained: colour $x_p,x_q$ both with $\alpha$ and colour $x_s$ with $\gamma$. Thus (12) gives at least

$$
2|U_s(C_I)|\ge2m
\tag{19}
$$

forced lists of the form $C_I\cup\{\alpha,\gamma\}$. They are distinct for fixed $I$.

We bound their overlap as $I$ varies. If a list contains both $C_I$ and $C_J$ for two of our disjoint index pairs, then it contains

$$
C_I\cup C_J=C_0\cup E_I\cup E_J.
$$

This union has size $t+|E_I\cup E_J|$. Since every list has size $t+2$, this is possible only when $E_I=E_J$, and then the only possible common list is $C_0\cup E_I$. Hence, inside a class of $k$ selected pairs with the same $E_I$, at most one list can occur in more than one forced family, so the overcount is at most $k-1$; different classes do not overlap at all. If there are $K$ such classes, the total overcount is at most $r-K\le r$. Therefore the union of the forced lists has size at least

$$
r(2m)-r=r(2m-1).
\tag{20}
$$

#### Case 2: $|S|=1$

Say $S=\{1\}$. For $k=2,3$, the $m$ chosen colours all lie in $M_k$ and $O_I\subseteq M_k$. Thus, by (16)–(17),

$$
|U_k(C_I)|=|X_k\setminus E_I|\ge |X_k|-2=|M_k|\ge m.
$$

Every residual list has size at least $2$. It follows that the product of the two smallest residual sizes is at least $2m$. Hence (11) gives

$$
|\mathcal P(C_I)|+|\mathcal T(C_I)|\ge \frac m3
\tag{21}
$$

for each selected $I$.

#### Case 3: $|S|=0$

Now all $m$ chosen colours lie in every $M_k$, and (16)–(17) give $|U_k(C_I)|\ge m$ for all $k$. Therefore (11) gives

$$
|\mathcal P(C_I)|+|\mathcal T(C_I)|\ge\frac{m^2}{6}.
\tag{22}
$$

### 5. Multiplicity in Cases 2 and 3

We now show that, when $|S|\le1$, each $B\in\mathcal B$ can belong to
$\mathcal P(C_I)\cup\mathcal T(C_I)$ for only boundedly many selected pairs $I$.

Fix $B\in\mathcal B$ and set

$$
R=C_0\setminus B,\qquad Z=B\setminus C_0.
$$

Since $|C_0|=t$ and $|B|=t+2$,

$$
|Z|=|R|+2.
\tag{23}
$$

For a selected pair $I$, (15) gives

$$
B\setminus C_I=(O_I\setminus R)\cup(Z\setminus E_I).
\tag{24}
$$

Write

$$
a_I=|O_I\cap R|,\qquad k_I=|Z\setminus E_I|.
$$

Then the two parts of (24) are disjoint, so

$$
|B\setminus C_I|=(2-a_I)+k_I.
\tag{25}
$$

Also, because $|E_I|=2$ and by (23),

$$
k_I\ge |Z|-2=|R|.
\tag{26}
$$

If $S=\varnothing$, the two colours of $O_I$ are in no $L(x_k)$, so relevance in (10) requires $a_I=2$. If $|S|=1$, both colours of $O_I$ are available at only one of the three vertices $x_k$, which cannot use both; relevance therefore requires $a_I\ge1$.

Now suppose $|S|=1$.

- If $B\in\mathcal P(C_I)$, its complement in (25) has size $2$, so
  $k_I=a_I$. By (26), $|R|\le a_I\le2$.
- If $B\in\mathcal T(C_I)$, its complement has size $3$, so
  $k_I=a_I+1$. By (26), $|R|\le a_I+1\le3$.

Moreover $R$ meets $O_I$ for every selected $I$ at which $B$ is relevant. The $O_I$'s are pairwise disjoint. If $B$ occurs in at least one $\mathcal P(C_I)$, choose that $I$: then $|R|\le2$, so $B$ is counted for at most two $I$'s. If it occurs only in $\mathcal T(C_I)$'s, choose one: then $|R|\le3$, so it is counted for at most three $I$'s. Therefore

$$
\text{every }B\text{ is counted for at most three selected }I\text{'s when }|S|=1.
\tag{27}
$$

If $S=\varnothing$, then $a_I=2$. For a $\mathcal P$-occurrence, $k_I=2$, so $|R|\le2$ and $O_I\subseteq R$, forcing $R=O_I$. For a $\mathcal T$-occurrence, $k_I=3$, so $|R|\le3$ and again $O_I\subseteq R$. Two disjoint $O_I$'s would require four elements of $R$. Thus

$$
\text{every }B\text{ is counted for at most one selected }I\text{ when }|S|=0.
\tag{28}
$$

### 6. Completion of the upper bound

Let $b'$ denote the number of vertices of $Y$ after duplicate lists were deleted. We prove a lower bound for $b'$.

If $|S|=2$, (20) gives

$$
b'\ge r(2m-1)\ge\frac{rm}{9}.
\tag{29}
$$

If $|S|=1$, then (21) and the multiplicity bound (27) give

$$
b'\ge \frac13\sum_{I} \left(|\mathcal P(C_I)|+|\mathcal T(C_I)|\right)
\ge\frac13\,r\frac m3=\frac{rm}{9}.
\tag{30}
$$

If $|S|=0$, then (22) and (28) give

$$
b'\ge r\frac{m^2}{6}\ge\frac{rm}{9},
\tag{31}
$$

because $m\ge2$. Thus in every case

$$
b'\ge\frac{rm}{9}.
\tag{32}
$$

Since $m\ge2$,

$$
r=\left\lfloor\frac m2\right\rfloor\ge\frac m3,
$$

and by (14),

$$
b'\ge\frac{m^2}{27}\ge
\frac{t^2}{27\cdot49}=\frac{t^2}{1323}.
\tag{33}
$$

The original number $b$ is at least $b'$. We have therefore proved:

> If $t\ge14$ and $J_{t,b}$ has an uncolourable $(t+2)$-assignment, then
>
> $$
> b\ge\frac{t^2}{1323}.
> \tag{34}
> $$

Now, for any $b\ge1$, set

$$
T=\left\lfloor\sqrt{1323b}\right\rfloor+1.
$$

Then $T\ge14$ and $T^2>1323b$, so $b<T^2/1323$. By the contrapositive of (34), every $(T+2)$-assignment of $J_{T,b}$ is colourable. By (2), $\chi(J_{T,b})=T+2$, and always $\chi_\ell\ge\chi$; hence

$$
\chi_\ell(J_{T,b})=\chi(J_{T,b}).
$$

Therefore

$$
\tau_0(3,b)\le T
\le \bigl(\sqrt{1323}+1\bigr)\sqrt b
<38\sqrt b.
\tag{35}
$$

Combining (8) and (35), for all $b\ge36$,

$$
\boxed{\ \frac16\sqrt b\le\tau_0(3,b)\le38\sqrt b\ }.
$$

Thus the answer to the question is **yes**: $\tau_0(3,b)=\Theta(\sqrt b)$.

## Source

Kennedy Cano, Emily Gutknecht, Gautham Kappaganthula, George Miller, Jeffrey A. Mudrock, and Ezekiel Thornburgh, *On the Ohba Number and Generalized Ohba Numbers of Complete Bipartite Graphs*, **arXiv:2403.06291v3**, **Question 14**, specialized to $s=0$ and $a=3$. The general question asks whether $\tau_s(a,b)=\Theta(b^{1/(2s+2)})$ for fixed integers $s\ge0$ and $a\ge s+2$.

[Original paper (Question 14)](https://arxiv.org/html/2403.06291v3) · [arXiv:2403.06291v3](https://arxiv.org/abs/2403.06291v3)
