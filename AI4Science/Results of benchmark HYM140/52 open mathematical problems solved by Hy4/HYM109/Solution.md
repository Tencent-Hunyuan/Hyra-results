# HYM109 · Sartayev's speciality conjecture for transposed Poisson algebras

*HY4*

## Problem

Let $\Bbbk$ be a field of characteristic zero. A transposed Poisson algebra is a $\Bbbk$-vector space $A$ with a commutative associative bilinear product $\cdot$ and a Lie bracket $[\ ,\ ]$ satisfying

$$
2z\cdot[x,y]=[z\cdot x,y]+[x,z\cdot y]
\qquad(x,y,z\in A).
$$

The product need not have an identity, and $A$ need not be finite-dimensional.

Must there exist a Poisson $\Bbbk$-algebra $P$, a linear map $D:P\to P$ that is a derivation of both its products, and an injective $\Bbbk$-linear map $\iota:A\to P$ satisfying

$$
\iota(x\cdot y)=\iota(x)D(\iota(y)),\qquad
\iota([x,y])=\{\iota(x),\iota(y)\}
\qquad(x,y\in A)?
$$

Here the juxtaposition product on $P$ is commutative and associative, and its Lie bracket $\{\ ,\ \}$ obeys the Poisson identity

$$
\{u,vw\}=\{u,v\}w+v\{u,w\}.
$$

The two derivation requirements are

$$
D(uv)=D(u)v+uD(v),\qquad
D\{u,v\}=\{D(u),v\}+\{u,D(v)\}.
$$

Equivalently, is every transposed Poisson algebra special when viewed as a Gelfand–Dorfman algebra with Novikov product $x\circ y=x\cdot y$, where the target product is $u\circ v=uD(v)$? The ambient algebra $P$ may be infinite-dimensional even when $A$ is finite-dimensional.

## Solution

**Answer: Yes.**

The decisive external input is the very recent theorem of Zhang--Hao--Sun--Chen proving Sartayev's conjecture over $\mathbb C$.  I then remove the restriction to $\mathbb C$, and remove the restriction to free algebras, by two elementary/cited facts: speciality is invariant under extension of the ground field for a fixed algebra, and special Gelfand--Dorfman algebras form a variety.

### 1. Conventions and cited theorems

All algebras are **not assumed unital** and vector spaces may have arbitrary dimension.

For a Poisson algebra $P$ with a derivation $D$ of both operations, write $P(D)$ for the Gelfand--Dorfman algebra on the same vector space with

$$
x\circ y=xD(y),\qquad [x,y]=\{x,y\}.
$$

This is exactly the construction appearing in the question.

We use the following result.

> **Theorem 1 (Kolesnikov--Sartayev, closure under quotients).**  
> If a Gelfand--Dorfman algebra $V$ is special, then every homomorphic image of $V$ is special.

This is Theorem 1 of P. S. Kolesnikov and B. K. Sartayev, *On the special identities of Gelfand--Dorfman algebras*, arXiv:2105.13815; published in *Experimental Mathematics* **33** (2024), 165--174, DOI 10.1080/10586458.2022.2041134.  The theorem is stated without finite-dimensional or unital hypotheses; its proof uses the weight grading in the free Poisson algebra with derivation and applies in particular over every characteristic-zero field.

We also use the following recent theorem.

> **Theorem 2 (Zhang--Hao--Sun--Chen).**  
> Over $\mathbb C$, every transposed Poisson algebra is special when regarded as a GD-algebra with $x\circ y=x\cdot y$.

This is Theorem 5.3 of Ziyi Zhang, Zeyu Hao, Yining Sun and Liangyun Chen, *Special Gelfand--Dorfman Algebras*, October 2026 preprint, [authors’ full text, Theorem 5.3](https://www.researchgate.net/publication/417121887_SPECIAL_GELFAND-DORFMAN_ALGEBRAS).  The paper states at the outset that it works over $\mathbb C$, and explicitly proves the conjecture **without any dimension restriction**; its definition of transposed Poisson algebra, as in the standard literature, does not require a unit.  Earlier, B. K. Sartayev had proved that transposed Poisson algebras are precisely commutative GD-algebras and conjectured this speciality statement: *Some generalizations of the variety of transposed Poisson algebras*, arXiv:2305.12869, *Communications in Mathematics* **32** (2024), DOI 10.46298/cm.11346.

For completeness, we first verify the GD-identification directly in our conventions.

### 2. A transposed Poisson algebra is a commutative GD-algebra

Let $A$ be transposed Poisson and put $x\circ y=x\cdot y$, which we abbreviate as $xy$.  Since the product is commutative associative, $(A,\circ)$ is Novikov:

$$
(x\circ y)\circ z=(xy)z=x(yz)=x\circ(y\circ z),
$$

and

$$
(x\circ y)\circ z=(xy)z=(xz)y=(x\circ z)\circ y.
$$

It remains to check the GD identity.  We use the convention of Kolesnikov--Sartayev:

$$
b\circ[a,c]
=
[a,b\circ c]-[c,b\circ a]+[b,a]\circ c-[b,c]\circ a .
$$

After substitution $\circ=\cdot$, the difference of the two sides is

$$
\Phi(a,b,c)
=
[a,bc]-[c,ab]+[b,a]c-[b,c]a-b[a,c].
$$

Using skew-symmetry and commutativity,

$$
\Phi
=
[a,bc]+[ab,c]-[a,b]c+[c,b]a-b[a,c].
$$

The transposed Poisson identity with $z=b,x=a,y=c$ gives

$$
[a,bc]+[ab,c]=2b[a,c],
$$

so

$$
\Phi=b[a,c]-[a,b]c+[c,b]a
     =b[a,c]+c[b,a]+a[c,b].
$$

Let

$$
\Psi=b[a,c]+c[b,a]+a[c,b].
$$

Applying the transposed identity three times gives directly

$$
\begin{aligned}
2b[a,c]&=[ba,c]+[a,bc]=[ab,c]+[a,bc],\\
2c[b,a]&=[cb,a]+[b,ca]=[bc,a]+[b,ca],\\
2a[c,b]&=[ac,b]+[c,ab].
\end{aligned}
$$

Adding these equalities,

$$
2\Psi=
[ab,c]+[a,bc]+[bc,a]+[b,ca]+[ac,b]+[c,ab].
$$

Now cancel by skew-symmetry and commutativity:

$$
[bc,a]=-[a,bc],\qquad [c,ab]=-[ab,c],\qquad [b,ca]=-[ac,b].
$$

Hence $2\Psi=0$.  Since $\operatorname{char}\Bbbk=0$, $\Psi=0$, and therefore $\Phi=0$.  Thus $A$ is a GD-algebra with commutative Novikov product $x\circ y=x\cdot y$.

### 3. Speciality is invariant under field extension

Let $K\subseteq L$ be a field extension, and let $B$ be a GD-algebra over $K$.

First suppose $B$ is $K$-special, so there is an injective GD-map

$$
\iota:B\longrightarrow P(D)
$$

for some $K$-Poisson algebra $P$ with a $K$-linear derivation $D$ of both products.  Then

$$
P_L=P\otimes_K L
$$

is an $L$-Poisson algebra with

$$
(u\otimes\alpha)(v\otimes\beta)=uv\otimes\alpha\beta,\qquad
\{u\otimes\alpha,v\otimes\beta\}=\{u,v\}\otimes\alpha\beta,\qquad
D_L(u\otimes\alpha)=D(u)\otimes\alpha.
$$

The $L$-linear map $\iota_L=\iota\otimes 1:B_L\to P_L$ is injective because field extension is flat, and it plainly respects $x\circ y\mapsto xD(y)$ and the bracket.  Thus $B_L$ is $L$-special.

Conversely, suppose $B_L$ is $L$-special, with embedding

$$
j:B_L\longrightarrow Q(D)
$$

into an $L$-Poisson algebra with an $L$-linear derivation $D$.  Regard $Q$ as a $K$-vector space by restriction of scalars, and define

$$
\iota:B\to Q,\qquad \iota(b)=j(b\otimes1).
$$

Then $\iota$ is $K$-linear and injective, since $b\mapsto b\otimes1$ is injective and $j$ is injective.  Moreover, for $x,y\in B$,

$$
\iota(x\circ y)
=j((x\circ y)\otimes1)
=j\bigl((x\otimes1)\circ(y\otimes1)\bigr)
=j(x\otimes1)D\,j(y\otimes1)
=\iota(x)D\iota(y),
$$

and similarly

$$
\iota([x,y])=\{\iota(x),\iota(y)\}.
$$

So $B$ is $K$-special.  Therefore, for a fixed $K$-algebra $B$ and a field extension $L/K$,

$$
B\text{ is }K\text{-special}\quad\Longleftrightarrow\quad B_L\text{ is }L\text{-special}.
\tag{1}
$$

### 4. Free transposed Poisson algebras over $\Bbbk$ are special

Let $T_K(X)$ denote the free transposed Poisson $K$-algebra on a set $X$ (in the nonunital variety).  For any field extension $K\subseteq L$,

$$
T_K(X)\otimes_K L\cong T_L(X).
\tag{2}
$$

Indeed, $T_K(X)\otimes_K L$ is an $L$-transposed Poisson algebra generated by $X$, and any map from $X$ to an $L$-transposed Poisson algebra $C$ gives first a unique $K$-algebra map $T_K(X)\to C$, then a unique $L$-linear map $T_K(X)\otimes_K L\to C$.

Now fix an arbitrary characteristic-zero field $\Bbbk$ and a set $X$.  By Theorem 2, $T_{\mathbb C}(X)$ is special over $\mathbb C$.  By (2),

$$
T_{\mathbb C}(X)\cong T_{\mathbb Q}(X)\otimes_{\mathbb Q}\mathbb C.
$$

Using (1) with $K=\mathbb Q$ and $L=\mathbb C$, $T_{\mathbb Q}(X)$ is special over $\mathbb Q$.  Using (1) again with $K=\mathbb Q$ and $L=\Bbbk$, and using

$$
T_{\Bbbk}(X)\cong T_{\mathbb Q}(X)\otimes_{\mathbb Q}\Bbbk,
$$

we conclude:

$$
\boxed{\text{Every free transposed Poisson algebra }T_{\Bbbk}(X)\text{ is special over }\Bbbk.}
\tag{3}
$$

No cardinality assumption on $X$ is used, so this includes arbitrarily many generators and hence arbitrarily large underlying dimensions.

### 5. Passage from free algebras to an arbitrary $A$

Let $A$ be the given transposed Poisson $\Bbbk$-algebra.  Take $X$ to be the underlying set of $A$, and let

$$
F=T_{\Bbbk}(X)
$$

be the free transposed Poisson algebra on $X$.  The map sending the generator $x_a$ to $a\in A$ extends to a surjective homomorphism of transposed Poisson algebras

$$
\pi:F\twoheadrightarrow A.
$$

By Section 2, both $F$ and $A$ are commutative GD-algebras with $x\circ y=x\cdot y$, and $\pi$ is a homomorphism of GD-algebras.  By (3), $F$ is special.  By Theorem 1 (Kolesnikov--Sartayev closure under homomorphic images), every homomorphic image of a special GD-algebra is special.  Hence $A$ is special.

Therefore there exists a Poisson $\Bbbk$-algebra $P$, a derivation $D:P\to P$ of both the commutative associative product and the Poisson bracket, and an injective linear map $\iota:A\to P$ such that

$$
\iota(x\cdot y)=\iota(x)D(\iota(y)),\qquad
\iota([x,y])=\{\iota(x),\iota(y)\}.
$$

This is exactly the required embedding.  Thus the answer to the question is **yes**.

### 6. Hypothesis check on the external results

- The Kolesnikov--Sartayev theorem uses precisely the same notion of speciality: $P(D)$ has $x\circ y=xD(y)$ and bracket $\{x,y\}$.  It has no unitality or finite-dimensional hypothesis.  We apply it over a characteristic-zero field.
- The Zhang--Hao--Sun--Chen theorem is stated over $\mathbb C$, with no dimension restriction and no unital assumption, and applies to every transposed Poisson algebra over $\mathbb C$; hence it applies to $T_{\mathbb C}(X)$ for every set $X$.  Section 3 then descends this to $T_{\mathbb Q}(X)$ and ascends to $T_{\Bbbk}(X)$ for every characteristic-zero $\Bbbk$.
- The identification of transposed Poisson algebras with commutative GD-algebras is verified directly in Section 2; the only place characteristic zero is used there is division by $2$.

Hence all cited hypotheses are satisfied.

## Source

Bauyrzhan Sartayev, *Some generalizations of the variety of transposed Poisson algebras*, **arXiv:2305.12869v6**, **Conjecture 4.3**; published in **Communications in Mathematics (2024)**. The Introduction defines speciality by embedding into a differential Poisson algebra with the operations $x\circ y\mapsto xD(y)$ and $[x,y]\mapsto\{x,y\}$. It is this **Gelfand–Dorfman notion of speciality** that is used here.

[Conjecture 4.3](https://arxiv.org/html/2305.12869v6#S4.Thmtheorem3) · [arXiv:2305.12869v6](https://arxiv.org/abs/2305.12869v6)
