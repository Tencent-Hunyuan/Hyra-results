# HYM013 · A G2-dagger flop autoequivalence and spherical twists

*HY4*

## Problem

Consider the complex local model of the simple flop of type $G_2^\dagger$ in the source. Its two sides are

$$
X_\pm=\operatorname{Tot}_{H_\pm}(\mathcal G_\pm^\vee(-1)),
\qquad H_\pm\cong Q^5,
$$

where $Q^5$ is a smooth five-dimensional quadric and $\mathcal G_\pm$ are the corresponding rank-three Ottaviani bundles. An Ottaviani bundle is the locally free quotient of the dual rank-four spinor bundle by a nowhere-vanishing section. The two sides have a common flopping contraction to $\operatorname{Spec}R$.

Let $\mathcal S_{X_\pm}$ denote the pullback of the spinor bundle, and let $\mathcal P_\pm$ be the unique nontrivial extension

$$
0\longrightarrow\mathcal O_{X_\pm}(-2)
\longrightarrow\mathcal P_\pm
\longrightarrow\mathcal S_{X_\pm}^\vee
\longrightarrow0.
$$

Set

$$
\mathcal T_\pm=\left(\bigoplus_{i=-2}^{2}\mathcal O_{X_\pm}(i)\right)\oplus\mathcal P_\pm.
$$

Let $\Phi:D^b(\operatorname{coh}X_+)\to D^b(\operatorname{coh}X_-)$ be the equivalence obtained from $\mathcal T_\pm$, and let $\Psi$ be the equivalence obtained from $\mathcal T_\pm^\vee$, using the endomorphism-algebra identifications through the common contraction specified in §3.3 of the source.

Describe the relationship between the autoequivalence

$$
\Psi^{-1}\circ\Phi\in\operatorname{Aut}(D^b(\operatorname{coh}X_+))
$$

and spherical twists. The autoequivalence under consideration is the one in Remark 3.8; it fixes the five line bundles $\mathcal O_{X_+}(i)$, $-2\le i\le2$.

The source is Wahei Hara, *Derived equivalence for the simple flop of type $G_2^\dagger$ via tilting bundles*, arXiv:2412.14314v3: https://arxiv.org/html/2412.14314v3. Use its local model in §1.2, the extension and tilting bundles in §3.2 and Theorem 3.5, and the equivalences and identifications in §3.3 and Remark 3.8.

## Solution

### 0. Terminology and statement of the answer

There are two notions in common use:

* a **Seidel–Thomas spherical twist** is the twist around a spherical object, equivalently around a spherical functor whose source is $D^b(\mathrm{pt})$;
* a **spherical-functor twist** in the sense of Segal allows an arbitrary triangulated source category.

This distinction is essential here. We prove:

1. Hara’s autoequivalence

   $$
   \Theta=\Psi^{-1}\circ\Phi\in\operatorname{Aut}D^b(\operatorname{coh}X_+)
   $$

   fixes not only the five line bundles $\mathcal O_{X_+}(i)$, $-2\le i\le2$, but also $\mathcal P_+$.
2. Consequently it acts trivially on $K_0(X_+)$.
3. It is **not** a single Seidel–Thomas spherical-object twist, nor the inverse of one.
4. It **is** a spherical twist in the broader, now standard, sense of Segal. Explicitly,

   $$
   \boxed{\ \Theta\simeq T_J\ }
   $$

   for the spherical functor $J:\mathcal C_\Theta\to D^b(\operatorname{coh}X_+)$ constructed below.

The positive assertion in (4) is exact. Its source category is generally large and not algebraic in a geometrically simple way. Thus item (4) must not be conflated with an expression of $\Theta$ as a product of Seidel–Thomas twists around sheaves on $X_+$. No such object-level expression is asserted here; item (3) is the complementary obstruction to the simplest such expression.

Throughout, all isomorphisms are in the derived category unless explicitly called sheaf or module isomorphisms.

---

### 1. Hara’s results that will be used

Work over $\mathbb C$. On either side write

$$
X:=\operatorname{Tot}_{Q^5}(\mathcal G^\vee(-1)),\qquad
q:X\to Q^5.
$$

Here $Q^5$ is the smooth five-dimensional quadric and $\mathcal G$ is the rank-three Ottaviani bundle:

$$
0\to\mathcal O_{Q^5}\to\mathcal S^\vee\to\mathcal G\to0.
$$

We use the standard spinor identity

$$
\mathcal S^\vee\simeq\mathcal S(1)
\tag{1.1}
$$

on the odd-dimensional quadric $Q^5$. This identity is implicitly used in Hara’s proof of Lemma 3.3 when

$$
R\Gamma(Q^5,\mathcal S^\vee\otimes\mathcal S^\vee(-2))
$$

is rewritten as

$$
R\operatorname{Hom}_{Q^5}(\mathcal S^\vee,\mathcal S)\simeq\mathbb C[-1].
$$

Since $\operatorname{Tot}(\mathcal G^\vee(-1))=\operatorname{Spec}_{Q^5}\operatorname{Sym}(\mathcal G(1))$,

$$
q_*\mathcal O_X=
\bigoplus_{k\ge0}\operatorname{Sym}^k(\mathcal G(1)).
\tag{1.2}
$$

Hara proves, by symmetric-power sequences and Borel–Bott–Weil:

* [Hara, Lemma 3.3(1),(2)]:

  $$
  H^{>0}\!\left(Q^5,\operatorname{Sym}^k(\mathcal G(1))(j)\right)=0
  \quad(j\ge-4),
  $$

  $$
  H^{>0}\!\left(Q^5,\operatorname{Sym}^k(\mathcal G(1))\otimes
  \mathcal S^\vee(j)\right)=0
  \quad(j\ge-3),
  \tag{1.3}
  $$

  apart from

  $$
  H^1(Q^5,\mathcal G(1)\otimes\mathcal S^\vee(-3))\simeq\mathbb C
  $$

  at $k=1,j=-3$.
* [Hara, Lemma 3.4(1),(2)] gives on $X$:

  $$
  H^{>0}(X,\mathcal O_X(j))=0\quad(j\ge-4),
  \qquad
  H^{>0}(X,\mathcal S_X^\vee(j))=0\quad(j\ge-3),
  \tag{1.4}
  $$

  except

  $$
  H^1(X,\mathcal S_X^\vee(-3))\simeq\mathbb C.
  \tag{1.5}
  $$

Because

$$
\operatorname{Ext}^1_X(\mathcal S_X^\vee,\mathcal O_X(-2))
 \simeq H^1(X,\mathcal S_X^\vee(-3))\simeq\mathbb C,
$$

there is a unique nontrivial extension

$$
0\to\mathcal O_X(-2)\to\mathcal P\to\mathcal S_X^\vee\to0.
\tag{1.6}
$$

Hara’s Theorem 3.5 says that

$$
\mathcal T=\bigoplus_{i=-2}^{2}\mathcal O_X(i)\oplus\mathcal P,
\qquad
\mathcal T^\vee=\bigoplus_{i=-2}^{2}\mathcal O_X(-i)\oplus\mathcal P^\vee
$$

are tilting bundles.

In §3.3 Hara constructs the contractions

$$
f_\pm:X_\pm\to Y:=\operatorname{Spec}R
$$

from the common roof. The flop is an isomorphism in codimension one. Hence $X_\pm$ and $Y$ are normal and ordinary pushforward gives equivalences

$$
\operatorname{ref}(X_+)\ \simeq\ \operatorname{ref}(Y)\ \simeq\ \operatorname{ref}(X_-)
\tag{1.7}
$$

between their categories of coherent reflexive sheaves. This is explicitly used in Hara’s proof of Theorem 3.6. Under these equivalences

$$
f_{+*}\mathcal O_{X_+}(a)\simeq f_{-*}\mathcal O_{X_-}(-a),
\qquad
f_{+*}\mathcal P_+\simeq f_{-*}\mathcal P_-.
\tag{1.8}
$$

The dual statement follows by applying $(-)^\vee=\operatorname{Hom}_R(-,R)$. Hara obtains

$$
f_{+*}\mathcal T_+\simeq f_{-*}\mathcal T_-,
\qquad
f_{+*}\mathcal T_+^\vee\simeq f_{-*}\mathcal T_-^\vee
\tag{1.9}
$$

as $R$-modules, and hence identifications

$$
\operatorname{End}_{X_+}(\mathcal T_+)
 \simeq\operatorname{End}_{X_-}(\mathcal T_-),
\qquad
\operatorname{End}_{X_+}(\mathcal T_+^\vee)
 \simeq\operatorname{End}_{X_-}(\mathcal T_-^\vee).
\tag{1.10}
$$

The sign in (1.8) is crucial: unlike $\mathcal P$, a line bundle changes sign across the flop.

Define

$$
\tau_\pm=R\operatorname{Hom}_{X_\pm}(\mathcal T_\pm,-),
\qquad
\sigma_\pm=R\operatorname{Hom}_{X_\pm}(\mathcal T_\pm^\vee,-).
$$

With the algebra identifications (1.10), Hara puts

$$
\Phi=\tau_-^{-1}\tau_+,
\qquad
\Psi=\sigma_-^{-1}\sigma_+.
$$

Therefore

$$
\Phi\bigl(\mathcal O_{X_+}(a)\bigr)\simeq\mathcal O_{X_-}(-a),
\qquad
\Phi(\mathcal P_+)\simeq\mathcal P_-,
\tag{1.11}
$$

while

$$
\Psi\bigl(\mathcal O_{X_+}(a)\bigr)\simeq\mathcal O_{X_-}(-a),
\qquad
\Psi(\mathcal P_+^\vee)\simeq\mathcal P_-^\vee.
\tag{1.12}
$$

The line-bundle formula for $\Psi$ uses that the direct sum
$\bigoplus_{i=-2}^{2}\mathcal O_{X_\pm}(i)$ is unchanged as an unordered set, while the common $R$-module attached to the summand indexed by $a$ on $+$ is indexed by $-a$ on $-$.

Thus

$$
\Theta\bigl(\mathcal O_{X_+}(a)\bigr)
=\Psi^{-1}\Phi\bigl(\mathcal O_{X_+}(a)\bigr)
\simeq\mathcal O_{X_+}(a)
\quad(-2\le a\le2),
\tag{1.13}
$$

which is the fact recorded in Hara’s Remark 3.8.

For later use, Hara proves

$$
Rf_{-*}\circ\Phi\simeq Rf_{+*}.
$$

The same proof applies to $\Psi$, so

$$
Rf_{+*}\circ\Theta\simeq Rf_{+*}.
\tag{1.14}
$$

In other words $\Theta$ is $Y$-linear. We will not use (1.14) to replace
$R\operatorname{Hom}_{X}$ by $R\operatorname{Hom}_{R}$; that replacement would be false.

---

### 2. The extra summand $\mathcal P$ is also fixed

We first record an extension of Hara’s cohomology calculations.

#### Lemma 2.1

One has

$$
H^{>0}(X,\mathcal P(k))=0\quad(-2\le k\le2),
\tag{2.1}
$$

and

$$
H^{>0}(X,\mathcal P\otimes\mathcal P)=0.
\tag{2.2}
$$

##### Proof

Twisting (1.6) by $\mathcal O_X(k)$ gives

$$
0\to\mathcal O_X(k-2)\to\mathcal P(k)\to
\mathcal S_X^\vee(k)\to0.
$$

For $-2\le k\le2$, the twists on the left and right are at least $-4$ and $-3$, respectively. Hence (2.1) follows from (1.4).

For (2.2) we first prove

$$
H^{>0}(X,\mathcal S_X^\vee\otimes\mathcal S_X^\vee)=0.
\tag{2.3}
$$

Hara’s proof of Lemma 3.3(4) gives slightly more than is stated there: for every $j\ge0$,

$$
H^{>0}\!\left(
Q^5,\operatorname{Sym}^k(\mathcal G(1))
 \otimes\mathcal S^\vee\otimes\mathcal S(j)
\right)=0.
\tag{2.4}
$$

Indeed, tensor the symmetric-power exact sequence in that proof,

$$
0\to
\operatorname{Sym}^{k-1}\mathcal S^\vee(k)
\to
\operatorname{Sym}^{k}\mathcal S^\vee(k)
\to
\operatorname{Sym}^{k}(\mathcal G(1))
\to0,
$$

by $\mathcal S^\vee\otimes\mathcal S(j)$. The two terms on the left become the bundles in Hara’s Lemma 3.1(4) with parameters $j$ and $j+1$, both of which are $\ge0$.

Using (1.1),

$$
\mathcal S_X^\vee\otimes\mathcal S_X^\vee
\simeq
\mathcal S_X^\vee\otimes\mathcal S_X(1).
$$

Together with (1.2) and (2.4) at $j=1$, this proves (2.3).

Now tensor (1.6) first by $\mathcal S_X^\vee$:

$$
0\to\mathcal S_X^\vee(-2)\to
\mathcal S_X^\vee\otimes\mathcal P\to
\mathcal S_X^\vee\otimes\mathcal S_X^\vee\to0.
$$

The outside terms have no higher cohomology by (1.4) and (2.3). Therefore

$$
H^{>0}(X,\mathcal S_X^\vee\otimes\mathcal P)=0.
\tag{2.5}
$$

Next tensor (1.6) by $\mathcal P$:

$$
0\to\mathcal P(-2)\to
\mathcal P\otimes\mathcal P\to
\mathcal S_X^\vee\otimes\mathcal P\to0.
$$

The first term has no higher cohomology by (2.1), and the third by (2.5). This gives (2.2). $\square$

#### Proposition 2.2

With Hara’s identifications (1.10),

$$
\Psi(\mathcal P_+)\simeq\mathcal P_-,
\qquad\text{and hence}\qquad
\Theta(\mathcal P_+)\simeq\mathcal P_+.
\tag{2.6}
$$

##### Proof

We show that the right modules

$$
\sigma_+(\mathcal P_+)
 =
R\operatorname{Hom}_{X_+}(\mathcal T_+^\vee,\mathcal P_+),
\qquad
\sigma_-(\mathcal P_-)
 =
R\operatorname{Hom}_{X_-}(\mathcal T_-^\vee,\mathcal P_-)
$$

are identified under (1.10).

The summands indexed by line bundles are

$$
R\operatorname{Hom}_{X_+}(\mathcal O_{X_+}(i),\mathcal P_+)
 =R\Gamma(X_+,\mathcal P_+(-i)).
$$

Here $-i\in[-2,2]$, so this complex is concentrated in degree zero by Lemma 2.1. Under the common $R$-module identification, the plus summand indexed by $i$ corresponds to the minus summand indexed by $-i$; thus we must compare

$$
\Gamma(X_+,\mathcal P_+(-i))
\quad\text{with}\quad
\Gamma(X_-,\mathcal P_-(i)).
$$

Ordinary pushforward to the affine $Y=\operatorname{Spec}R$ preserves global sections. Moreover, Hara’s reflexive-sheaf equivalences and (1.8) give

$$
\begin{aligned}
f_{+*}\mathcal P_+(-i)
 &\simeq
 \bigl(f_{+*}\mathcal P_+\otimes_R
       f_{+*}\mathcal O_{X_+}(-i)\bigr)^{\vee\vee}\\
 &\simeq
 \bigl(f_{-*}\mathcal P_-\otimes_R
       f_{-*}\mathcal O_{X_-}(i)\bigr)^{\vee\vee}\\
 &\simeq f_{-*}\mathcal P_-(i).
\end{aligned}
\tag{2.7}
$$

Here and below $M^{\vee\vee}=\operatorname{Hom}_R(\operatorname{Hom}_R(M,R),R)$. The equality of these pushforwards follows because the flop is an isomorphism in codimension one and all the sheaves in question are locally free.

The remaining summand is

$$
R\operatorname{Hom}_{X_\pm}(\mathcal P_\pm^\vee,\mathcal P_\pm)
 =
R\Gamma(X_\pm,\mathcal P_\pm\otimes\mathcal P_\pm),
$$

again concentrated in degree zero by Lemma 2.1. Since $\mathcal P_\pm\otimes\mathcal P_\pm$ is locally free, the same reflexive-pushforward argument gives

$$
\begin{aligned}
f_{+*}(\mathcal P_+\otimes\mathcal P_+)
 &\simeq
 \bigl(f_{+*}\mathcal P_+\otimes_Rf_{+*}\mathcal P_+\bigr)^{\vee\vee}\\
 &\simeq
 \bigl(f_{-*}\mathcal P_-\otimes_Rf_{-*}\mathcal P_-\bigr)^{\vee\vee}\\
 &\simeq f_{-*}(\mathcal P_-\otimes\mathcal P_-).
\end{aligned}
\tag{2.8}
$$

Because all four types of Hom complexes are concentrated in degree zero, these objectwise $R$-module identifications determine isomorphisms of right modules over
$\operatorname{End}(\mathcal T_\pm^\vee)$. Compatibility with the right action follows directly from (1.7): on the open set where the flop is an isomorphism the maps are simply the usual composition maps of locally free sheaves, and both sides are recovered from that open set by reflexive pushforward. Algebraically, Hara’s identifications of the endomorphism algebras are also made by ordinary pushforward, so no derived
$R\operatorname{Hom}_R$ is involved.

Thus

$$
\sigma_+(\mathcal P_+)\simeq\sigma_-(\mathcal P_-).
$$

Since $\Psi=\sigma_-^{-1}\sigma_+$, it follows that $\Psi(\mathcal P_+)\simeq\mathcal P_-$. Combined with $\Phi(\mathcal P_+)\simeq\mathcal P_-$ from (1.11), this proves (2.6). $\square$

Hara’s Remark 3.8 only records (1.13). Proposition 2.2 strengthens this to
fixity of every direct summand of $\mathcal T_+$:

$$
\Theta(\mathcal O_{X_+}(i))\simeq\mathcal O_{X_+}(i),
\quad
\Theta(\mathcal P_+)\simeq\mathcal P_+.
\tag{2.9}
$$

This does **not** say that $\Theta\simeq\mathrm{id}$. An equivalence can fix every object in a classical generator without being isomorphic as a functor to the identity: it may act nontrivially on morphisms, and hence nontrivially on convolution triangles. Hara explicitly states that $\Theta$ is nontrivial.

---

### 3. The induced action on $K_0$

Let $K_0(X)$ denote the Grothendieck group of $D^b(\operatorname{coh}X)$. The two sides will be identified with the same homotopy-invariant $K$-group.

The vector-bundle projection $q:X\to Q^5$ induces an isomorphism

$$
q^*:K_0(Q^5)\xrightarrow{\sim}K_0(X).
\tag{3.1}
$$

This is homotopy invariance of algebraic $K$-theory for vector bundles over regular noetherian schemes (Quillen; more generally Thomason–Trobaugh). Both $Q^5$ and the total space of a vector bundle over it are smooth and regular, so the hypothesis holds.

Kapranov’s full exceptional collection on $Q^5$ is

$$
\mathcal O(-2),\mathcal O(-1),\mathcal S,\mathcal O,
\mathcal O(1),\mathcal O(2).
\tag{3.2}
$$

A full exceptional collection gives a $\mathbb Z$-basis of $K_0$: its Euler matrix is upper triangular with diagonal entries $1$, and its objects generate the triangulated category. Pulling (3.2) back via (3.1), the classes of

$$
\mathcal U_X:=\bigoplus_{i=-2}^{2}\mathcal O_X(i)\oplus\mathcal S_X
\tag{3.3}
$$

form a basis of $K_0(X)$.

Dualizing (1.6) gives

$$
0\to\mathcal S_X\to\mathcal P^\vee\to\mathcal O_X(2)\to0,
$$

so

$$
[\mathcal P^\vee]=[\mathcal S_X]+[\mathcal O_X(2)].
\tag{3.4}
$$

Therefore the matrix from the basis (3.3) to the classes of the six summands of $\mathcal T^\vee$ has determinant $1$. Explicitly, the basis vector $[\mathcal S_X]$ is replaced by
$[\mathcal S_X]+[\mathcal O_X(2)]$, so the classes of the summands of $\mathcal T^\vee$ are again a $\mathbb Z$-basis.

Taking vector-bundle duals is an exact involution of $K_0(X)$. It sends the summand classes of $\mathcal T^\vee$ bijectively to the summand classes of $\mathcal T$, permuting the line-bundle classes and sending $[\mathcal P^\vee]$ to $[\mathcal P]$. Hence the classes of the summands of $\mathcal T$ also form a $\mathbb Z$-basis of $K_0(X)$.

By (2.9), $\Theta$ fixes every member of this basis. Consequently

$$
\boxed{\ K_0(\Theta)=\operatorname{id}_{K_0(X_+)}.\ }
\tag{3.5}
$$

---

### 4. $\Theta$ is not one spherical-object twist

We now use the term “spherical object” in the original Seidel–Thomas sense, including homological finiteness: all
$\operatorname{Hom}^{\bullet}(E,A)$ and $\operatorname{Hom}^{\bullet}(A,E)$ are finite-dimensional and vanish for $|i|\gg0$. This is the convention under which the spherical twist is automatically an autoequivalence of $D^b(\operatorname{coh}X)$. Hara’s compressed convention in his Abuaf paper asks directly for

$$
E\otimes\omega_X\simeq E,\qquad
R\operatorname{Hom}_X(E,E)\simeq
\mathbb C\oplus\mathbb C[-\dim X].
$$

If the twist around such an object is required to be an autoequivalence of
$D^b(\operatorname{coh}X)$, its defining triangle for every $A$ forces the same homological finiteness, so the following argument applies to both conventions.

The local model $X_+$ is Calabi–Yau of dimension $8$:

$$
\omega_{X_+}\simeq\mathcal O_{X_+}.
\tag{4.1}
$$

Homological finiteness on this smooth quasi-projective variety implies that $E$ has proper support. Hence Grothendieck–Serre duality for one properly supported argument applies:

$$
\operatorname{Ext}^i_X(E,A)^{\vee}
 \simeq
\operatorname{Ext}^{8-i}_X(A,E\otimes\omega_X)
 \simeq
\operatorname{Ext}^{8-i}_X(A,E).
\tag{4.2}
$$

Taking $A=E$, the condition
$R\operatorname{Hom}(E,E)\simeq\mathbb C\oplus\mathbb C[-8]$ follows; in the Seidel–Thomas convention it says $E$ is $8$-spherical, and in Hara’s convention it is already built in. In particular

$$
\chi(E,E)
=\sum_i(-1)^i\dim\operatorname{Ext}^i(E,E)
=1+(-1)^8=2.
\tag{4.3}
$$

The defining triangle of the Seidel–Thomas twist is

$$
R\operatorname{Hom}(E,A)\otimes E\longrightarrow A
\longrightarrow T_E(A).
$$

On $K_0$ this yields

$$
[T_E(A)]=[A]-\chi(E,A)[E].
\tag{4.4}
$$

Write $e=[E]$. Because $E$ is properly supported, the Euler pairing with $E$ is defined on all of $K_0(X)$, as $X$ is smooth and every coherent sheaf has a finite locally free resolution. By (3.5), if $T_E\simeq\Theta$, the left side of (4.4) would be the identity. Taking $A=E$ and using (4.3),

$$
e=[T_E(E)]=e-\chi(E,E)e=e-2e=-e.
$$

Thus $2e=0$ in $K_0(X)$. Pairing again with $E$ gives

$$
0=\chi(2e,e)=2\chi(e,e)=4,
$$

a contradiction. The same contradiction applies if $T_E^{-1}\simeq\Theta$, because then $T_E\simeq\Theta^{-1}$ also acts trivially on $K_0$. Therefore

$$
\boxed{\
\Theta\not\simeq T_E\quad\text{and}\quad
\Theta\not\simeq T_E^{-1}
\quad\text{for every Seidel–Thomas spherical object }E.
\ }
\tag{4.5}
$$

The same calculation also shows that none of the visible bundles
$\mathcal O_X(i),\mathcal S_X,\mathcal P_X$ can be spherical: their
$\mathbb C$-vector spaces of endomorphisms contain

$$
H^0(X,\mathcal O_X)=R,
$$

which is infinite-dimensional. That failure is special to the noncompact local model and is another reason one must not casually guess a twist around a pullback bundle.

Equation (4.5) does not exclude a product of two or more object twists: for even spherical dimension the $K_0$-reflection has order at most $2$, so $T_E^2$ already acts trivially on $K_0$. Thus $K_0$ alone cannot decide whether $\Theta$ lies in the subgroup generated by object twists. What is proved rigorously is:
* $\Theta$ is **not** one object twist or inverse;
* $\Theta$ **is** one spherical-functor twist, as shown next.

---

### 5. Segal’s theorem and the explicit positive answer

We use:

> **Theorem (Segal, *All autoequivalences are spherical twists*, Thm. 2.10; IMRN 2018, 3137–3154; arXiv:1603.06717v3).**  
> Let $\mathcal D$ be a triangulated category with a dg enhancement and let $F\in\operatorname{Aut}(\mathcal D)$. After replacing the enhancement by a cofibrant dg model, $F$ and $F^{-1}$ can be lifted to strict dg functors. Then there are a dg category $\mathcal C_F$, its pretriangulated closure $\overline{\mathcal C_F}$, and a spherical functor
>
> $$
> J:\overline{\mathcal C_F}\to\mathcal D
> $$
>
> such that
>
> $$
> T_J\simeq F.
> $$

Segal’s Definition 2.1 recalls Anno–Logvinenko’s implication theorem: a functor with adjoints $L\dashv J\dashv R$ is spherical if **any two** of the following hold:

1. $T_J=[JR\to1_{\mathcal D}]$ is an autoequivalence;
2. $C_J=[1_{\mathcal C}\to RJ][-1]$ is an autoequivalence;
3. $R\simeq LT_J[-1]$;
4. $R\simeq C_JL[1]$.

Any two imply all four. Segal’s construction verifies (i) and (iii) directly.

We spell out the construction for $F=\Theta$, both to remove ambiguity from the PDF’s $j_*/j^*$ notation and to check all hypotheses.

Let

$$
\mathcal D=D^b(\operatorname{coh}X_+).
\tag{5.1}
$$

Since $X_+$ is smooth and quasi-projective over $\mathbb C$, $\mathcal D$ has a standard dg enhancement by bounded-below complexes of injectives or Čech dg models. The equivalences $\tau_\pm,\sigma_\pm$ are given by derived Hom functors against tilting bundles and their quasi-inverses; each is represented by a dg bimodule. Thus $\Theta$ and $\Theta^{-1}$ are quasi-functors between dg enhancements. Replacing the dg enhancement by a cofibrant model and using Tabuada’s strictification result cited in Segal’s Remark 2.7, we may assume $\Theta,\Theta^{-1}$ are strict dg endofunctors. Nothing in Segal’s theorem requires compact generation, properness, finite-dimensional Hom spaces, or existence of arbitrary direct sums; only dg enhanceability is needed, and that holds here.

Define a nontriangulated dg category $\mathcal C_\Theta^0$. Its objects are formal symbols

$$
\jmath A
\quad(A\in\mathcal D),
$$

and

$$
\operatorname{Hom}_{\mathcal C_\Theta^0}(\jmath A,\jmath B)
=
\operatorname{Hom}_{\mathcal D}(A,B)
\oplus
\operatorname{Hom}_{\mathcal D}(A,\Theta^{-1}B[1]).
\tag{5.2}
$$

For

$$
A\xrightarrow{(g,g')}B\xrightarrow{(f,f')}C
$$

set

$$
(f,f')\circ(g,g')
=
\bigl(fg,\, f'g+\Theta^{-1}(f)g'\bigr).
\tag{5.3}
$$

Strict functoriality of $\Theta^{-1}$ makes this associative; this is exactly why the cofibrant replacement is made. Let

$$
\mathcal C_\Theta
$$

be the pretriangulated closure of $\mathcal C_\Theta^0$, equivalently its category of perfect dg modules. Then $\mathcal C_\Theta$ is dg enhanced and triangulated.

Define

$$
L:\mathcal D\to\mathcal C_\Theta,\qquad L(A)=\jmath A,
\quad L(h)=(h,0),
$$

and the dg functor determined on generators by

$$
J:\mathcal C_\Theta\to\mathcal D,\qquad
J(\jmath A)=A\oplus\Theta^{-1}A[1],
$$

$$
J(f,f')=
\begin{pmatrix}
f & 0\\
f' & \Theta^{-1}f
\end{pmatrix}.
\tag{5.4}
$$

Then $L\dashv J$, because

$$
\begin{aligned}
\operatorname{Hom}_{\mathcal C_\Theta}(LA,\jmath B)
&=
\operatorname{Hom}_{\mathcal D}(A,B)
\oplus
\operatorname{Hom}_{\mathcal D}(A,\Theta^{-1}B[1])\\
&\simeq
\operatorname{Hom}_{\mathcal D}\bigl(A,B\oplus\Theta^{-1}B[1]\bigr)\\
&=
\operatorname{Hom}_{\mathcal D}(A,J\jmath B).
\end{aligned}
\tag{5.5}
$$

These adjunction isomorphisms for generators and dg morphisms extend to the pretriangulated closure.

Define

$$
R:\mathcal D\to\mathcal C_\Theta,\qquad
R(B)=\jmath(\Theta B[-1]).
\tag{5.6}
$$

Then $J\dashv R$, since

$$
\begin{aligned}
\operatorname{Hom}_{\mathcal D}(J\jmath A,B)
&=
\operatorname{Hom}_{\mathcal D}(A\oplus\Theta^{-1}A[1],B)\\
&=
\operatorname{Hom}_{\mathcal D}(A,B)
\oplus
\operatorname{Hom}_{\mathcal D}(A,\Theta B[-1]),
\end{aligned}
$$

whereas

$$
\begin{aligned}
\operatorname{Hom}_{\mathcal C_\Theta}(\jmath A,RB)
&=
\operatorname{Hom}_{\mathcal D}(A,\Theta B[-1])\\
&\quad\oplus
\operatorname{Hom}_{\mathcal D}\bigl(A,\Theta^{-1}\Theta B[-1][1]\bigr)\\
&=
\operatorname{Hom}_{\mathcal D}(A,\Theta B[-1])
\oplus
\operatorname{Hom}_{\mathcal D}(A,B).
\end{aligned}
\tag{5.7}
$$

Thus $L\dashv J\dashv R$.

For $B\in\mathcal D$,

$$
JR(B)=J\bigl(\jmath(\Theta B[-1])\bigr)
      =\Theta B[-1]\oplus B.
\tag{5.8}
$$

The counit $JR(B)\to B$ restricts to the identity on the second summand. Even if its component $\Theta B[-1]\to B$ is nonzero, the cone is unchanged up to isomorphism: contracting the identity summand removes that component. Hence

$$
\operatorname{Cone}\bigl(JR(B)\to B\bigr)\simeq\Theta B.
\tag{5.9}
$$

Therefore

$$
T_J\simeq\Theta.
\tag{5.10}
$$

In particular condition (i) holds. Also, by (5.6),

$$
R=L\circ\Theta[-1]=L\circ T_J[-1],
\tag{5.11}
$$

so condition (iii) holds. The Anno–Logvinenko implication used in Segal’s Definition 2.1 now gives that $J$ is spherical. Equation (5.10) is precisely Segal’s Theorem 2.10 in this case:

$$
\boxed{\
\Theta\simeq T_J,\qquad
J:\mathcal C_\Theta\to D^b(\operatorname{coh}X_+).
\ }
\tag{5.12}
$$

The source in (5.12) is generally much larger than $D^b(\mathrm{pt})$. Segal himself explicitly warns, in Remark 2.11, that when an autoequivalence is already a twist around a spherical object his construction does not recover the smaller source: it does not produce $D^b(\mathrm{pt})$, but a category with essentially the same objects as the target. Thus (5.12) is a genuine but broad theorem, not an expression in Seidel–Thomas object twists.

---

### 6. Summary of the relationship

The answer can now be stated without ambiguity.

First, Hara’s sign convention and tilting identifications give

$$
\Phi(\mathcal O_+(i))=\mathcal O_-(-i)=\Psi(\mathcal O_+(i)),
$$

so

$$
\Theta(\mathcal O_+(i))=\mathcal O_+(i)\qquad(-2\le i\le2).
$$

A cohomology calculation beyond Hara’s stated remark shows that
$\sigma_\pm(\mathcal P_\pm)$ are concentrated in degree zero, and the reflexive-module identifications over the common contraction give

$$
\sigma_+(\mathcal P_+)\simeq\sigma_-(\mathcal P_-).
$$

Hence

$$
\Psi(\mathcal P_+)=\mathcal P_-=\Phi(\mathcal P_+),
\qquad
\Theta(\mathcal P_+)=\mathcal P_+.
$$

Thus $\Theta$ fixes every summand of $\mathcal T_+$ as an object, and $K_0(\Theta)=\mathrm{id}$. Hara nevertheless proves that $\Theta$ is nontrivial: fixing the objects in a tilting bundle does not determine a functor.

On $K_0$, the Seidel–Thomas twist around an $8$-spherical object $E$ is the reflection

$$
[A]\longmapsto[A]-\chi(E,A)[E],
\qquad \chi(E,E)=2.
$$

This cannot be the identity: it sends $[E]$ to $-[E]$. Therefore

$$
\Theta\ne T_E^{\pm1}
$$

for a spherical object $E$.

Finally, Segal’s theorem gives the positive spherical-twist description in the broad sense:

$$
\boxed{\ \Theta\simeq T_J\ }
$$

for the spherical functor

$$
J:\mathcal C_\Theta\to D^b(\operatorname{coh}X_+)
$$

defined by

$$
J(\jmath A)=A\oplus\Theta^{-1}A[1],\qquad
L(A)=\jmath A,\qquad
R(A)=\jmath(\Theta A[-1]).
$$

Its adjoints satisfy $R=LT_J[-1]$, and the counit cone is $\Theta$; all hypotheses of Segal’s theorem hold because $D^b(\operatorname{coh}X_+)$ has a dg enhancement and $\Theta$ is represented by dg bimodules.

Therefore the precise conclusion is:

$$
\boxed{
\begin{array}{l}
\text{Hara’s }\Theta\text{ is a spherical twist in Segal’s sense,}\\
\text{but it is not a single Seidel–Thomas object twist or its inverse.}
\end{array}}
$$

No identification of $\Theta$ with a prescribed product of geometric Seidel–Thomas twists is claimed. The $K_0$-calculation and Segal’s warning that his source is tautological show why such an object-level refinement would require genuinely more information than the tilting identifications supply.

---

### References

1. W. Hara, *Derived equivalence for the simple flop of type $G_2^\dagger$ via tilting bundles*, arXiv:2412.14314v3. We use §1.2, Lemmas 3.3 and 3.4, Theorem 3.5, Theorem 3.6, Proposition 3.7 and Remark 3.8.
2. E. Segal, *All autoequivalences are spherical twists*, arXiv:1603.06717v3; *Int. Math. Res. Not.* 2018, no. 10, 3137–3154. We use Definition 2.1, Remark 2.7 and Theorem 2.10.
3. P. Seidel and R. Thomas, *Braid group actions on derived categories of coherent sheaves*, Duke Math. J. 108 (2001), 37–108. We use the original spherical-object definition and twist formula.
4. R. Anno and T. Logvinenko, *Spherical DG functors*, J. Eur. Math. Soc. 19 (2017), 2577–2636. This is the implication “any two conditions imply all” quoted in Segal’s Definition 2.1.
5. M. M. Kapranov, *On the derived categories of coherent sheaves on some homogeneous spaces*, Invent. Math. 92 (1988), 479–508. We use the full exceptional collection on $Q^5$.
6. G. Ottaviani, *Spinor bundles on quadrics*, Trans. Amer. Math. Soc. 307 (1988), 301–316. We use $\mathcal S^\vee\simeq\mathcal S(1)$ on the odd quadric $Q^5$.
7. D. Quillen, *Higher algebraic $K$-theory. I*, in Algebraic $K$-theory I, Lecture Notes in Math. 341, Springer, 1973. We use homotopy invariance of $K$-theory under a vector-bundle projection.

## Source

Wahei Hara, *Derived equivalence for the simple flop of type $G_2^\dagger$ via tilting bundles*, **arXiv:2412.14314v3**, Remark 3.8: “It would be interesting to study the relation between this autoequivalence and spherical twists.” The local model is defined in §1.2, the tilting bundles in Theorem 3.5, and the equivalences in §3.3.

[Remark 3.8](https://arxiv.org/html/2412.14314v3#S3.Thmthm8) · [arXiv:2412.14314v3](https://arxiv.org/abs/2412.14314v3)
