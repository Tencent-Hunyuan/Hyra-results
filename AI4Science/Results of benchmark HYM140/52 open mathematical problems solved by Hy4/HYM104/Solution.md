# HYM104 · Rigidity of the tree of shifted standard Young tableaux

*HY4*

## Problem

For a strict partition $\lambda=(\lambda_1>\cdots>\lambda_r>0)$, its shifted diagram has $\lambda_i$ boxes in row $i$, starting in column $i$. A standard shifted Young tableau of shape $\lambda$ fills these boxes with $1,\ldots,|\lambda|$, each used once, with entries increasing along every row and column.

Form a rooted tree whose vertices are all such tableaux, together with the empty tableau as the root. The parent of a nonempty tableau is obtained by deleting the box containing its largest entry.

After forgetting the tableau labels of the vertices and retaining only the rooted-tree structure, is every automorphism of this tree the identity? Here an automorphism is a bijection on the vertices that preserves the root and adjacency.

## Solution

**Answer: yes.** Every root-preserving automorphism of the tree is the identity.

**External inputs.** The proof below is self-contained. The exact question is recorded as open in D. R. Worley, *On the combinatorics of tableaux — A notebook of open problems*, arXiv:2509.25446v3, Problem 2; Fomin, *Duality of graded graphs*, J. Algebraic Combin. 3 (1994), 357–404, defines the general tree of saturated chains but gives no automorphism theorem for the present tree. We use no unproved theorem from these sources. The two elementary rooted-tree facts needed below are proved explicitly.

---

### 1. From shifted shapes to compositions

Let $C$ denote the set of finite compositions, that is, finite sequences of positive integers, together with the empty composition $\varnothing$. For a strict partition

$$
\lambda=(\lambda_1>\cdots>\lambda_r>0)
$$

put $\lambda_{r+1}=0$ and define

$$
c(\lambda)=(\lambda_1-\lambda_2,\lambda_2-\lambda_3,\ldots,\lambda_r-\lambda_{r+1}).
$$

This is a composition of $\lambda_1$. Conversely, if $p=(p_1,\ldots,p_r)\in C$ is nonempty, then

$$
\lambda_i(p)=p_i+p_{i+1}+\cdots+p_r\qquad(1\le i\le r)
$$

is a strict partition, and these two maps are inverse. Also

$$
|\lambda(p)|=\sum_{i=1}^r\lambda_i(p)=\sum_{i=1}^r i\,p_i.
$$

For $p\ne\varnothing$, write

$$
L(p)=\sum_i p_i,\qquad W(p)=\sum_i i\,p_i,\qquad \Delta(p)=\binom{L(p)+1}{2}-W(p).
$$

We next describe the one-box covers in this notation. Adding to the first row is always allowed and gives

$$
A(p):=(p_1+1,p_2,\ldots,p_r).
$$

For $1\le j<r$, adding to row $j+1$ is allowed exactly when

$$
\lambda_j\ge \lambda_{j+1}+2
\quad\Longleftrightarrow\quad
p_j\ge 2,
$$

and then

$$
p\longmapsto B_j(p):=(p_1,\ldots,p_{j-1},p_j-1,p_{j+1}+1,p_{j+2},\ldots,p_r).
$$

Appending a new last row is allowed exactly when $\lambda_r\ge2$, i.e. $p_r\ge2$, and gives

$$
B_r(p):=(p_1,\ldots,p_{r-1},p_r-1,1).
$$

Thus, uniformly, $B_j$ is allowed iff $p_j\ge2$, with the convention that when $j=r$ the $+1$ appears as a new last part. For the empty composition we set $A(\varnothing)=(1)$ and there are no $B$-moves.

Important: the operations $A,B_j$ are the possible children **from a fixed tableau**, not vertices of a graph of shapes. Distinct words of operations may end at the same composition, just as distinct tableaux may have the same shape.

For $p\in C$, let $\mathcal U(p)$ be the rooted tree whose vertices are finite valid words in the operations $A,B_1,B_2,\ldots$ starting from $p$, ordered by prefix. The root is the empty word. The children of the root are the allowed operations above, and the same rule applies recursively. For $p=\varnothing$, this is the original tree of all shifted tableaux from the empty tableau.

Given a tableau $T$ of shape $\lambda=\lambda(p)$, the descendant subtree of $T$ is canonically isomorphic to $\mathcal U(p)$: subtract $|\lambda|$ from all entries added after $T$, and record the successive one-box additions. This depends only on the shape, because a new largest entry may be placed in any addable box and all earlier entries are smaller.

Two elementary rooted-tree facts will be used.

**Lemma 1.1 (sibling criterion).** If in a rooted tree the descendant subtrees of any two distinct siblings are non-isomorphic as rooted trees, then the rooted automorphism group is trivial.

*Proof.* If an automorphism moves some vertex, choose a moved vertex $v$ of minimal depth. Its parent is fixed, so its image $v'$ is a different sibling of $v$. The restriction of the automorphism to the descendant subtree of $v$ is a rooted isomorphism onto the descendant subtree of $v'$, contradiction. $\square$

**Lemma 1.2 (truncation compactness).** Let $R,S$ be locally finite rooted trees. If their truncations to depth $m$ are isomorphic as rooted trees for every $m$, then $R\cong S$ as rooted trees.

*Proof.* Consider the tree whose level-$m$ vertices are rooted isomorphisms $R_{\le m}\to S_{\le m}$, with edges given by restriction. It is finitely branching, because each truncation is finite, and it has vertices at every level by hypothesis. Starting at its root, repeatedly choose a child that has descendants at arbitrarily large levels; such a child exists because there are only finitely many children. The resulting infinite branch is a compatible family of truncational isomorphisms, and its union is an isomorphism $R\to S$. $\square$

---

### 2. An intrinsic invariant: distance to a one-child vertex

For a nonempty composition $p$, the root of $\mathcal U(p)$ has

$$
1+\#\{j:p_j\ge2\}
$$

children. Hence it has exactly one child iff $p=(1,1,\ldots,1)$. In $\mathcal U(p)$, call such a vertex a one-child vertex (meaning: one child away from the root direction; for non-root vertices this is degree minus one, so it is intrinsic in the rooted tree).

**Lemma 2.1.** For $p\ne\varnothing$, the distance from the root of $\mathcal U(p)$ to the nearest one-child vertex is

$$
\Delta(p)=\binom{L(p)+1}{2}-W(p).
$$

*Proof.* Every operation increases $W$ by $1$: $A$ increases $p_1$, and $B_j$ moves one unit from position $j$ to $j+1$. Also $A$ increases $L$ by $1$, while every $B_j$ leaves $L$ fixed.

A one-child vertex is exactly a composition $q=(1,1,\ldots,1)$ with, say, $K$ parts. A path from $p$ to such a $q$ uses some number of $A$-moves, so $K\ge L(p)$. If its length is $d$, then

$$
d=W(q)-W(p)=\binom{K+1}{2}-W(p).
$$

This is minimized by $K=L(p)$. That minimum is attained: repeatedly apply $B_j$ to any part $p_j\ge2$. This preserves $L$, increases $W$ by $1$, and must stop; when it stops all parts equal $1$, so the final composition is $(1,\ldots,1)$ with $L(p)$ parts. Thus the displayed formula is the desired minimum. $\square$

Consequently $\Delta(p)$ is read off from the rooted-isomorphism type of $\mathcal U(p)$.

For later use, note the child formulas. If $p\ne\varnothing$, then

$$
\Delta(Ap)=\binom{L(p)+2}{2}-(W(p)+1)=\Delta(p)+L(p),
$$

while for every allowed $B_j$,

$$
\Delta(B_jp)=\binom{L(p)+1}{2}-(W(p)+1)=\Delta(p)-1.
$$

Thus the $A$-child is intrinsically identifiable: if there are no $B$-children it is the only child; otherwise it is the unique child whose $\Delta$-value is larger than the $\Delta$-value of the root, whereas all $B$-children have smaller value. Hence every rooted isomorphism

$$
\mathcal U(p)\cong\mathcal U(q),\qquad p,q\ne\varnothing,
$$

sends the $A$-child of $p$ to the $A$-child of $q$. Iterating, it gives

$$
\mathcal U(A^a p)\cong\mathcal U(A^a q)\qquad(a\ge0).
$$

---

### 3. Deleting the first part of the composition

For $p=(p_1,p_2,\ldots,p_r)\ne\varnothing$, write

$$
p^-=(p_2,\ldots,p_r),
$$

which may be empty.

**Lemma 3.1 (tail deletion).** If $p,q\ne\varnothing$ and $\mathcal U(p)\cong\mathcal U(q)$, then

$$
\mathcal U(p^-)\cong\mathcal U(q^-).
$$

*Proof.* Fix $m\ge0$, and choose $a>m$. From the preceding paragraph, $\mathcal U(A^a p)\cong\mathcal U(A^a q)$, and any such isomorphism preserves $A$-edges at every vertex.

Consider inside $\mathcal U(A^a p)$ the rooted subtree/forest consisting of words of length at most $m$ that use no $A$-move. Because $a>m$, before any $B_1$-move within depth $m$ the first part is still at least

$$
p_1+a-(m-1)\ge2,
$$

so $B_1$ is always available within this truncation. Therefore the following word-level map is a bijection onto the valid words of length at most $m$ from $p^-$:

$$
B_1\longleftrightarrow A,\qquad B_j\longleftrightarrow B_{j-1}\quad(j\ge2).
$$

When $p^-=\varnothing$, the first $B_1$ corresponds to the special move $A(\varnothing)=(1)$, by our convention. For $j\ge2$, availability of $B_j$ from $A^a p$ is exactly availability of $B_{j-1}$ from $p^-$. Hence the non-$A$ truncation of depth $m$ in $\mathcal U(A^a p)$ is isomorphic to $\mathcal U(p^-)_{\le m}$, and similarly for $q$.

Since our isomorphism preserves $A$-edges, it restricts to these non-$A$ truncations. Thus

$$
\mathcal U(p^-)_{\le m}\cong \mathcal U(q^-)_{\le m}
$$

for every $m$. The trees are locally finite, so Lemma 1.2 gives $\mathcal U(p^-)\cong\mathcal U(q^-)$. $\square$

---

### 4. The descendant subtree determines the shifted shape

We prove the stronger statement

$$
\mathcal U(p)\cong\mathcal U(q)\quad\Longrightarrow\quad p=q
$$

for all finite compositions $p,q$, including $\varnothing$.

First, $\mathcal U(\varnothing)$ is not isomorphic to any $\mathcal U(p)$ with $p\ne\varnothing$. Indeed, in $\mathcal U(\varnothing)$ the root has one child and that child, corresponding to $(1)$, also has one child. If $p\ne\varnothing$ has one child, then $p=(1,\ldots,1)$, and its unique child is $A p=(2,1,\ldots,1)$, which has two children. If $p$ has more than one child, it already fails the root condition. Thus the rooted-isomorphism type of $\mathcal U(\varnothing)$ is distinct from all nonempty cases.

Now use induction on $n=\max(\ell(p),\ell(q))$, where $\ell(\varnothing)=0$. The case $n=0$ is trivial. Assume the claim for smaller $n$. If exactly one of $p,q$ is empty, the preceding paragraph rules out an isomorphism. If both are nonempty, Lemma 3.1 gives

$$
\mathcal U(p^-)\cong\mathcal U(q^-).
$$

The tails have length at most $n-1$, so by induction $p^-=q^-$. Write this common tail as $t=(t_1,\ldots,t_s)$, possibly empty, and write

$$
p=(x,t_1,\ldots,t_s),\qquad q=(y,t_1,\ldots,t_s).
$$

Because $\Delta$ is intrinsic and $\mathcal U(p)\cong\mathcal U(q)$, we have $\Delta(p)=\Delta(q)$. Let $S=\sum_i t_i$ and $C=\sum_{i=1}^s (i+1)t_i$. Then

$$
\Delta(x,t)=\binom{x+S+1}{2}-x-C.
$$

Moreover

$$
\Delta(x+1,t)-\Delta(x,t)
=\binom{x+S+2}{2}-\binom{x+S+1}{2}-1
=x+S>0,
$$

also when $S=0$, since $x\ge1$. Hence the function $x\mapsto\Delta(x,t)$ is strictly increasing, so $\Delta(p)=\Delta(q)$ forces $x=y$. Thus $p=q$, completing the induction.

---

### 5. Rigidity of the tableau tree

Let $\mathcal T$ be the rooted tree in the problem. For a tableau $T$ of shape $\lambda$, let $p=c(\lambda)$. By Section 1 the descendant rooted subtree of $T$ is $\mathcal U(p)$.

We claim that every vertex has pairwise non-isomorphic child subtrees. The root has only one child. At a nonempty tableau of shape $\lambda=\lambda(p)$, the children correspond exactly to $A(p)$ and the allowed $B_j(p)$. These compositions are pairwise distinct: $A$ increases the first part; $B_j$ decreases the $j$-th part; and $B_j,B_k$ with $j<k$ already differ in coordinate $j$. By Section 4, distinct compositions give non-isomorphic rooted trees. Hence the child subtrees at every tableau vertex are pairwise non-isomorphic.

Lemma 1.1 therefore implies that every root-preserving automorphism of $\mathcal T$ is the identity.

So the unlabelled rooted tree is rigid.

## Source

Dale R. Worley, *On the combinatorics of tableaux — A notebook of open problems*, **Problem 2, first part**, in the **author-maintained version dated 9 October 2026**. Only the rigidity question for the shifted standard Young tableau tree is selected, not the further claim about rank censuses. The notebook is also recorded as **arXiv:2509.25446**.

[Problem 2 (author-maintained PDF)](https://theworld.com/~worley/Math/problem-notebook.pdf#nameddest=problem-2) · [arXiv record](https://arxiv.org/abs/2509.25446)
