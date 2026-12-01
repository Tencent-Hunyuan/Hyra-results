# HYM007 · The Pythagoras number of a biquadratic integer ring

*HY4*

## Problem

Let

$$
K=\mathbb Q(\sqrt2,\sqrt7),
$$

and let $\mathcal O_K$ be its ring of integers. For a commutative ring $R$, its Pythagoras number $\mathcal P(R)$ is the least positive integer $r$ such that every element of $R$ that is a finite sum of squares in $R$ can be written as a sum of at most $r$ squares in $R$; set $\mathcal P(R)=\infty$ if no such bound exists.

Prove or disprove that

$$
\mathcal P(\mathcal O_K)=4.
$$

## Solution

We prove that the statement in the question is true:

$$
\boxed{\mathcal P(\mathcal O_{\mathbb Q(\sqrt2,\sqrt7)})=4.}
$$

The finite step in Section 9 uses integer bounds and exact arithmetic. Section 10 gives the full enumeration.

### 1. Notation and two descriptions of the ring of integers

Put

$$
u=\sqrt2,\qquad v=\sqrt7,\qquad 
w=\frac{u+uv}{2}.
$$

By Williams' integral-basis theorem for biquadratic fields
(K. S. Williams, *Integers of biquadratic fields*, Canad. Math. Bull. **13** (1970), 519--526; DOI `10.4153/CMB-1970-094-8`), applied with $2\equiv2\bmod4$ and $7\equiv3\bmod4$,

$$
\mathcal O_K=\mathbb Z[1,u,v,w].
$$

Indeed this can also be checked directly: $\mathcal O_K\supseteq S+Sz$, and the relative trace matrix of the $S$-basis $1,z$ is

$$
\begin{pmatrix}2&3u\\3u&16\end{pmatrix},
$$

with determinant $14$.  Hence the displayed order has discriminant

$$
\operatorname{disc}(S)^2N_{S/\mathbb Q}(14)=8^2\cdot14^2=2^8 7^2.
$$

The conductor-discriminant formula for biquadratic fields gives the field discriminant as

$$
8\cdot28\cdot56=2^8 7^2,
$$

the product of the discriminants of $\mathbb Q(\sqrt2),\mathbb Q(\sqrt7),\mathbb Q(\sqrt{14})$.  Thus the displayed order is maximal.  (Equivalently, this is Williams' case $m\equiv2,n\equiv3\bmod4$.)

It is more convenient to work over

$$
S=\mathbb Z[u].
$$

Define

$$
z=u+w=\frac{3u+uv}{2}.
$$

Then

$$
uz=3+v,\qquad z^2-3uz+1=0.
$$

In particular $v=uz-3$, $w=z-u$, and

$$
\mathcal O_K=S\oplus Sz
$$

as an $S$-module.

For $x=a+bz\in\mathcal O_K$ with $a,b\in S$,

$$
x^2=(a+bz)^2=a^2-b^2+(2ab+3ub^2)z
$$

because $z^2=3uz-1$.  Hence, if

$$
\alpha=\sum_i (a_i+b_i z)^2,
$$

and we set

$$
A=\sum_i a_i^2,\qquad
C=\sum_i a_i b_i,\qquad
B=\sum_i b_i^2,
$$

then

$$
\alpha=(A-B)+(2C+3uB)z
      =A+2Cz+Bz^2.
\tag{1}
$$

Thus representations of $\alpha$ by squares in $\mathcal O_K$ are controlled by representations of the binary $S$-quadratic form

$$
Q(X,Y)=AX^2+2CXY+BY^2
$$

as a sum of squares of $S$-linear forms.

### 2. External results used

We use three standard results.

#### 2.1 Peters' theorem for $S=\mathbb Z[\sqrt2]$

As summarized by Krásenský--Raška--Sgallová,
*Pythagoras numbers of orders in biquadratic fields*, Expo. Math. **40** (2022), 1181--1228; arXiv `2105.08860`, Section 3 and Theorem 3.1:

- for $S=\mathbb Z[\sqrt2]$,

$$
  \mathcal P(S)=3;
$$

- an element $s\in S$ lies in $\sum S^2$ iff it is totally nonnegative and is a square modulo $2S$.

The hypotheses are satisfied: $S$ is the full ring of integers of $\mathbb Q(\sqrt2)$.

We shall also use that $S$ is a PID.  In fact it is norm-Euclidean: for $r,s\in\mathbb Q$, choose $m,n\in\mathbb Z$ with
$|r-m|,|s-n|\le 1/2$.  Then

$$
\left|N_{\mathbb Q(\sqrt2)/\mathbb Q}\big((r-m)+(s-n)u\big)\right|
 =\left|(r-m)^2-2(s-n)^2\right|<1.
$$

#### 2.2 He--Hu's theorems over $\mathbb Z[\sqrt2]$

Let

$$
F=\mathbb Q_2(u),\qquad S_v=\mathbb Z_2[u],\qquad I_4=\langle1,1,1,1\rangle.
$$

Z. He and Y. Hu, *Pythagoras number of quartic orders containing $\sqrt2$*,
Chinese Ann. Math. Ser. A **45** (2024), 287--296; arXiv `2204.10468v3`, proved:

1. $g_S(2)=5$ (with He--Hu's standing nonsingularity convention).  Thus every nonsingular binary form over $S$ which is a sum of squares of linear forms is represented by $I_5$.  Singular actual forms will be handled by Lemma 1 below.

2. $I_4$ has class number one over $S$.  At every non-dyadic completion every binary lattice is represented by $I_4$; hence a nonsingular positive semidefinite binary $S$-lattice is globally represented by $I_4$ iff it is represented by $I_4$ over $S_v$.

3. Their Lemma 3.1 says: if a nonsingular binary form over $S_v$ is itself a sum of squares of $S_v$-linear forms, then it is not represented by $I_4$ over $S_v$ iff it is $S_v$-equivalent to

$$
G(X,Y)=2u(X^2+XY+Y^2).
\tag{2}
$$

4. Their Theorem 2.1 is Beli's BONG criterion specialized to $I_4$.  In $F$, the ramification index is $e=v_F(2)=2$, and $I_4$ is hyperbolic, so it represents all binary $F$-spaces.  We shall use only the following two consequences, both immediate from their Theorem 2.1:

   **(B1)** If a nonsingular binary $S_v$-lattice is $u^2N$ and $N$ has a unit diagonal entry, then it is represented by $I_4$.
   
   Indeed $N$ then has a good BONG $\prec n_1,n_2\succ$ with
   $v(n_1)=0$, $v(n_2)\ge0$.  Scaling by $u^2=2$ gives a BONG of $M$ with
   $S_1\ge2$, $S_2\ge2$.  Conditions (1) and (2) of He--Hu's Theorem 2.1 hold, while the extra condition (3) has $S_2<0$ in its hypothesis, so $M\rightharpoonup I_4$.

   **(B2)** If a nonsingular binary $S_v$-lattice has a BONG
   $\prec b_1,b_2\succ$ with $v(b_1)=3$, $v(b_2)=-1$ and $-b_1b_2\in F^{\times2}$, then it is represented by $I_4$.

   Here $S_1=3$, $S_2=-1$, $S_1+S_2=2$.  Conditions (1) and (2) of He--Hu's Theorem 2.1 hold.  Condition (3) would be the only possible obstruction; but $-b_1b_2$ square implies $[b_1,b_2]\cong[b_1,-b_1]$, and $I_3=[1,1,1]$ is isotropic over $F$, so $[b_1,b_2]$ is represented by $I_3$.  This is precisely the criterion used in He--Hu's proof of Lemma 3.1.

All hypotheses are satisfied in our use: $S=\mathbb Z[\sqrt2]$, the dyadic completion is $F=\mathbb Q_2(\sqrt2)$, and the relevant lattices are either nonsingular or are handled separately below.

#### 2.3 KRS lower-bound witness

Krásenský--Raška--Sgallová, Proposition 4.4 of the same 2022 paper, proves

$$
\ell_{\mathcal O_K}\bigl(10+2\sqrt2+\sqrt7\bigr)=4.
$$

Our field and ring are exactly the ones considered there.  For orientation, the required four-square representation is

$$
10+2u+v=1^2+u^2+(1+u)^2+w^2,
$$

since $w^2=4+v$.

Thus

$$
\mathcal P(\mathcal O_K)\ge4.
\tag{3}
$$

It remains to prove $\mathcal P(\mathcal O_K)\le4$.

### 3. Singular binary lattices

We first record a lemma that avoids the nonsingularity convention in He--Hu.

**Lemma 1.** Let

$$
M=\begin{pmatrix}A&C\\ C&B\end{pmatrix}
$$

be positive semidefinite over both real embeddings of $S$.

* If $M$ is a sum of squares of $S$-linear forms and $\det M=0$, then $M$ is represented by $I_4$.

* If $A,B,C\in2S$ and $\det M=0$, then $M$ is represented by $I_4$.

**Proof.** Since $S$ is a PID, a rank-one form over the fraction field can be written

$$
M=t\binom ab(a\ \, b)
\tag{4}
$$

with $t\in S$ and $aS+bS=S$.  If $B=0$, positivity gives $C=0$, and (4) holds with $(a,b)=(1,0)$, $t=A$.  If $B\ne0$, let $d$ generate the ideal $(C,B)$ and write $C=da$, $B=db$ with $aS+bS=S$.  From $AB=C^2$ we get $Ab=da^2$.  Since $(a,b)=1$, $b\mid d$; write $d=tb$.  Then $C=tab$, $B=tb^2$, and $AB=C^2$ gives $A=ta^2$.

Positivity gives $t$ totally nonnegative.

If $M$ is actual, then in (4) the coefficient $t$ is itself in $\sum S^2$: starting from $M=\sum_i\binom{a_i}{b_i}\binom{a_i}{b_i}^{T}$, the Lagrange identity

$$
AB-C^2=\sum_{i<j}(a_i b_j-a_j b_i)^2
$$

implies that all vectors $(a_i,b_i)$ are proportional over $\mathbb Q(u)$; primitivity of $(a,b)$ gives $(a_i,b_i)=\lambda_i(a,b)$ with $\lambda_i\in S$, and $t=\sum_i\lambda_i^2$.

If instead $A,B,C\in2S$, then primitivity of $(a,b)$ implies $t\in2S$, so $t$ is a square modulo $2S$.  By Peters' characterization for $S=\mathbb Z[\sqrt2]$, $t\in\sum S^2$.

In both cases Peters' theorem $\mathcal P(S)=3$ writes $t$ as a sum of at most three squares in $S$, and (4) gives an $I_3$-representation of $M$.  ∎

### 4. Reduction of a hypothetical counterexample

Assume, for contradiction, that there is

$$
\alpha\in\sum\mathcal O_K^2,\qquad \ell(\alpha)>4.
\tag{5}
$$

Choose one representation $\alpha=\sum_i x_i^2$, with $x_i=a_i+b_i z$, $a_i,b_i\in S$.  Define $A,C,B$ as in (1).

If $\det M=0$, Lemma 1 represents $M$ by $I_4$, and evaluating at $(1,z)$ gives a four-square representation of $\alpha$, contradiction.  Thus $M$ is nonsingular.

If $M$ were globally represented by $I_4$, evaluating the four linear forms at $(1,z)$ would again give $\ell(\alpha)\le4$.  Hence $M$ is not represented by $I_4$.  By He--Hu's class-number-one and local classification, $M$ is dyadically equivalent to the form $G$ of (2).

Let $v(\cdot)$ be the normalized valuation on $S_v$, so $v(u)=1$, $v(2)=2$.  If $T\in\operatorname{GL}_2(S_v)$ carries $G$ to $M$, then for a primitive column $(r,s)$,

$$
G(r,s)=2u(r^2+rs+s^2)
$$

has valuation $3$, because $x^2+xy+y^2$ is nonzero at every nonzero vector of $S_v/uS_v=\mathbb F_2$.  Also the mixed coefficient has valuation $1$: modulo $u$ it is the determinant of $\bar T$, which is nonzero.  Therefore

$$
v(A)=v(B)=3,\qquad v(C)=1.
\tag{6}
$$

Consequently $\alpha$ is divisible by $u^3$.  Write

$$
\alpha=u^3(P+Qz),\qquad P,Q\in S.
\tag{7}
$$

From (1),

$$
A-B=u^3P,\qquad 2C+3uB=u^3Q.
\tag{8}
$$

Also $B=\sum b_i^2$.  In $S/2S$, squares are exactly the two constant classes $0,1$.  In the general solution of (8), one has $B=ub$, $b\in S$; writing $b=b_0+b_1u$,

$$
B=2b_1+b_0u\equiv b_0u\pmod{2S}.
$$

Since $B$ is a sum of squares, $b_0$ must be even.  Thus $b=uc$, and

$$
B=2c.
\tag{9}
$$

The same argument applies to the $B$-coefficient of any putative $I_4$-representation, since it too is a sum of at most four squares.  Hence every possible four-square certificate also lies in this subfamily.

For all triples with $B=2c$, equations (8) become

$$
A=2c+u^3P,\qquad C=u(Q-3c),\qquad B=2c.
\tag{10}
$$

Let

$$
M_c=\begin{pmatrix}
2c+u^3P & u(Q-3c)\\
u(Q-3c)&2c
\end{pmatrix}.
\tag{11}
$$

We have shown that both actual representations and $I_4$-representations of $\alpha$ necessarily occur among the forms $M_c$.

For the chosen actual $M$, (6) and (9) give

$$
c\in uS\setminus 2S.
\tag{12}
$$

Moreover $A/u^3$ and $B/u^3$ are units of $S_v$, hence are $1$ modulo $u$; so from $A-B=u^3P$,

$$
P\in uS.
\tag{13}
$$

Similarly $C/u$ is a unit, while $3uB/u^3\in uS$, so (8) gives

$$
Q\notin uS.
\tag{14}
$$

Thus, under (5),

$$
P\in uS,\qquad Q\notin uS,\qquad c_{\mathrm{act}}\in uS\setminus2S.
\tag{15}
$$

### 5. The real feasible rectangle

For $c\in S$, $M_c$ is positive semidefinite iff it is positive semidefinite at both embeddings of $S$.  Put

$$
H=uP+3Q,\qquad
E=N_{K/S}(P+Qz)=P^2+3uPQ+Q^2.
\tag{16}
$$

A direct calculation from (11) gives

$$
\det M_c=-2\bigl(7c^2-2Hc+Q^2\bigr).
\tag{17}
$$

Since an actual $M_c$ is nonsingular and positive, the set of positive semidefinite parameters is a nondegenerate interval at each real embedding:

$$
c_s\in I_s:=
\left[
\frac{H_s-R_s}{7},\,
\frac{H_s+R_s}{7}
\right],
\qquad
R_s=\sqrt{H_s^2-7Q_s^2}.
\tag{18}
$$

The diagonal inequalities are automatic on this interval: $B_s=2c_s\ge0$; and if $A_s=0$ inside the interval, then $\det M_{c,s}=-C_s^2\le0$, so this can happen only at an endpoint.

Now

$$
H^2-7Q^2=(uP+3Q)^2-7Q^2=2E.
$$

Hence the two side lengths of the rectangle

$$
\mathcal R=I_+\times I_-\subset\mathbb R^2
$$

under the embedding $c\mapsto(c_+,c_-)$ are

$$
W_s=\frac{2R_s}{7}=\frac{2\sqrt{2E_s}}{7}.
$$

Therefore

$$
\operatorname{Area}(\mathcal R)
=
W_+W_-
=
\frac{8}{49}\sqrt{N_{S/\mathbb Q}(E)}.
\tag{19}
$$

Also

$$
N_{K/\mathbb Q}(\alpha)
=
N_{K/\mathbb Q}(u^3)\,N_{K/\mathbb Q}(P+Qz)
=
64\,N_{S/\mathbb Q}(E).
\tag{20}
$$

### 6. Good fibres are globally $I_4$

Continue under the standing counterexample assumption, so $P\in uS$ and $Q\notin uS$.  Call $c$ **good** if either

$$
c\equiv Q\pmod u
\quad\text{or}\quad
c\in2S.
\tag{21}
$$

Since $Q\notin uS$, and $S/uS=\mathbb F_2$, this means: either $c$ has odd rational coefficient, or both coefficients of $c$ are even.

Assume $c$ is positive semidefinite and good.

If $M_c$ is singular, Lemma 1 gives $M_c\rightharpoonup I_4$: in the first case of (21), all entries of $M_c$ lie in $2S$; in the second case, $C=u(Q-3c)$ has valuation $1$, while $A,B$ have valuation at least $4$, so $\det M_c\ne0$.

Now suppose $M_c$ is nonsingular.

#### Case 1: $c\equiv Q\pmod u$

Then $c$ is a unit, $Q-3c\in uS$, and all entries of (11) are divisible by $u^2=2$.  Write $M_c=u^2N$.  The lower-right entry of $N$ is $c$, a unit.  By (B1), $M_c$ is dyadically $I_4$.

#### Case 2: $c\in2S$

Using $P\in uS$, $Q\notin uS$, we have

$$
v(A)\ge4,\qquad v(B)\ge4,\qquad v(C)=1.
$$

Let

$$
s=A+B+2C.
$$

Then $v(s)=3$.  A BONG of $M_c$ is

$$
b_1=s,\qquad b_2=\frac{\det M_c}{s},
\tag{22}
$$

because $e_1+e_2$ is a norm generator and the orthogonal projection of $e_1$ has norm $\det(M_c)/s$.  Thus $v(b_1)=3$, $v(b_2)=-1$.  Also

$$
-b_1b_2=-\det M_c
=C^2\left(1-\frac{AB}{C^2}\right).
$$

Here

$$
v\!\left(\frac{AB}{C^2}\right)\ge 4+4-2=6.
$$

Since $e=v(2)=2$, Hensel's lemma gives

$$
1-\frac{AB}{C^2}\in 1+u^6S_v\subset F^{\times2}.
$$

Thus $-b_1b_2$ is a square, and (B2) gives dyadic $I_4$-representation.

In both cases, at odd primes $I_4$-representation is automatic by He--Hu/HHX, and at real places we have positive semidefiniteness.  Since $I_4$ has class number one, $M_c$ is globally $I_4$.  Consequently $\alpha$ has a four-square representation in $\mathcal O_K$, contradicting (5).

Therefore, under the counterexample assumption,

$$
\mathcal R\cap S
$$

contains no good $c$.

### 7. A geometry-of-numbers bound

We need a sharp lattice lemma for $S=\mathbb Z[u]$.

**Lemma 2.** Let

$$
\Delta=2+\sqrt2.
$$

If $X,Y>0$ and $XY>\Delta$, then for every prescribed pair of signs
$(\epsilon_+,\epsilon_-)\in\{\pm1\}^2$ there exists a nonzero $s\in S$ with

$$
0<\epsilon_+ s_+\le X,\qquad
0<\epsilon_- s_-\le Y.
\tag{23}
$$

**Proof.** First take the sign $(+,+)$.  By conjugating we may suppose $X\ge Y$.  Put

$$
\epsilon=3+2u>0,\qquad
A_k=\epsilon^k,\qquad
B_k=(2+u)\epsilon^k\qquad(k\ge0).
$$

At the two embeddings,

$$
A_{k,+}=\epsilon_+^k,\quad A_{k,-}=\epsilon_+^{-k},
$$

and

$$
B_{k,+}=(2+\sqrt2)\epsilon_+^k,\quad
B_{k,-}=(2-\sqrt2)\epsilon_+^{-k}.
$$

The sequence of conjugate values is strictly decreasing:

$$
1=A_{0,-}>B_{0,-}>A_{1,-}>B_{1,-}>A_{2,-}>\cdots\to0,
$$

and

$$
B_{k,+}A_{k,-}
=
A_{k+1,+}B_{k,-}
=
2+\sqrt2=\Delta.
\tag{24}
$$

If $Y\ge1$, then $1$ works because $X\ge Y$.  Otherwise choose the unique $k$ with either

$$
B_{k,-}<Y\le A_{k,-}
$$

or

$$
A_{k+1,-}<Y\le B_{k,-}.
$$

In the first case, $XY>\Delta=B_{k,+}A_{k,-}$ and $Y\le A_{k,-}$ imply $X>B_{k,+}$, so $B_k$ lies in the box.  In the second case, $XY>\Delta=A_{k+1,+}B_{k,-}$ and $Y\le B_{k,-}$ imply $X>A_{k+1,+}$, so $A_{k+1}$ lies in the box.

For other sign patterns multiply by $1+u$, $-(1+u)$, or $-1$.  Each of these units has absolute norm $1$, so the same product bound $\Delta$ applies after dividing the two side lengths by the absolute value of the unit at the corresponding embeddings.  ∎

Now return to $\mathcal R$.  Let $c_0\in\mathcal R\cap S$ be the parameter of the actual representation chosen above; it is not good by the previous section.  I claim that $\mathcal R$ contains no other lattice point.  By the previous section no good $c$ lies in $\mathcal R$.  Thus any other $c\in\mathcal R\cap S$ has the same bad parity $(0,1)$ as $c_0$.  Write

$$
c-c_0=g r,\qquad g=\gcd(\text{the two integer coefficients of }c-c_0)>0,
$$

with $r\in S$ primitive.  Since both coefficients of $c-c_0$ are even, $g\ge2$; and $r\not\equiv(0,0)\pmod2$.  Adding any nonzero residue class to $(0,1)$ gives one of $(0,0),(1,1),(1,0)$, all good.  But $c_0+r$ lies on the segment between $c_0$ and $c$, hence in the convex set $\mathcal R$.  This contradiction proves $\mathcal R\cap S=\{c_0\}$.

Write the distances from $c_0$ to the four sides of the rectangle as

$$
r_+,l_+,r_-,l_->0.
$$

By Lemma 2, each of the four quadrant products

$$
r_+r_-,\quad r_+l_-,\quad l_+r_-,\quad l_+l_-
$$

is at most $\Delta$; otherwise the corresponding quadrant contains a nonzero lattice vector.  Hence

$$
\operatorname{Area}(\mathcal R)
=
(r_++l_+)(r_-+l_-)
\le4\Delta=4(2+\sqrt2).
\tag{25}
$$

Combining (19) and (25),

$$
\frac{8}{49}\sqrt{N_{S/\mathbb Q}(E)}
\le 4(2+\sqrt2).
$$

Thus

$$
N_{S/\mathbb Q}(E)
\le
\frac{2401}{2}(3+2\sqrt2).
$$

The right-hand side is $6997.026\ldots$; more simply, one checks

$$
6998>\frac{2401}{2}(3+2\sqrt2)
$$

by squaring $6793>4802\sqrt2$.  Since $N_{S/\mathbb Q}(E)$ is a positive integer,

$$
N_{S/\mathbb Q}(E)\le6997.
\tag{26}
$$

This is the finite bound that remains.

### 8. Reduction of the finite check modulo square units

Let

$$
\eta_1=1+u,\qquad
\eta_2=z,\qquad
\eta_3=v-2u=(-3-2u)+uz.
$$

These are units of $\mathcal O_K$.  Their absolute logarithmic embeddings, in the order
$(u,v)=(+\!,+),(-\!,+),(+\!,-),(-\!,-)$, are the orthogonal vectors

$$
(a,-a,a,-a),\quad
(b,b,-b,-b),\quad
(-c,c,c,-c),
$$

where

$$
a=\log(1+\sqrt2),\quad
b=\log z_+,\quad
c=-\log|v-2u|.
$$

Let

$$
D=\frac{a+b+c}{2}.
$$

One checks

$$
e^{2D}
=
\frac{(1+u)z_+}{2\sqrt2-\sqrt7}
=
\frac{6+2\sqrt7+3\sqrt2+\sqrt{14}}
{4\sqrt2-2\sqrt7}
<53.
\tag{27}
$$

Indeed this is equivalent, after multiplying by the positive denominator, to

$$
6+108\sqrt7+\sqrt{14}<209\sqrt2,
$$

which follows by two squarings.  Also

$$
6997<\left(\frac{46}{5}\right)^4,\qquad
\left(\frac{46}{5}\right)^2 53<67^2.
$$

Now take any possible counterexample and write $\beta=\alpha/u^3=P+Qz$.  Decomposing the vector
$(\log|\beta_\sigma|)_\sigma$ along the three orthogonal log vectors plus the norm direction, choose $h\in H=\langle\eta_1,\eta_2,\eta_3\rangle$ so that in

$$
\beta_0=h\beta
$$

the three unit-log coordinates lie in $[-1/2,1/2]$.  Since
$N_{K/\mathbb Q}(\eta_i)=1$, the norm $n=N_{S/\mathbb Q}(E)$ is unchanged.  By (26) and (27),

$$
|\beta_{0,\sigma}|<\left(\frac{46}{5}\right)\sqrt{53}<67
\tag{28}
$$

at all four embeddings.

Write $h^{-1}=r s^2$, where $r$ runs through the eight representatives of
$H/H^2$.  Then $\beta$ is square-equivalent (hence length-equivalent) to
$r\beta_0$.  So it suffices to check all $\beta_0$ in a bounding box and all eight $r$.

From (28) we get a completely explicit box.  For each embedding of $u$,

$$
Q=\frac{\beta(v)-\beta(-v)}{z(u,v)-z(u,-v)},
$$

and the denominator has absolute value $\sqrt{14}$.  Hence

$$
|Q_\pm|<\frac{134}{\sqrt{14}}<36.
$$

Thus we may take

$$
|Q_0|\le36,\qquad |Q_1|\le26.
$$

Also $|z|<4$, so

$$
|P_\pm|\le |\beta_\pm|+|Q_\pm z|<67+36\cdot4=211.
$$

Hence we may take

$$
|P_0|\le211,\qquad |P_1|\le150.
$$

These bounds are deliberately padded.

### 9. Exact finite verification

For each $P_0,Q_0$ in the box, the script checks whether

$$
E_0=P_0^2+3uP_0Q_0+Q_0^2
$$

is totally positive and has norm $1\le N_{S/\mathbb Q}(E_0)\le6997$.  Then it applies the eight representatives $r\in H/H^2$, obtaining $(P,Q)$.

Only pairs satisfying the necessary counterexample congruences

$$
P\in uS,\qquad Q\notin uS
$$

are retained.

The following integer bound enumerates the lattice rectangle (18) without rounding real endpoints. Choose any totally positive unit $\eta=(3+2u)^j$ and write $c=\eta(x+uy)$. Set $H'=H/\eta$ and $E'=E/\eta^2$. At each of the two embeddings, (18) implies $(7c_\pm/\eta_\pm-H'_\pm)^2\le 2E'_\pm$. Adding these inequalities and dividing by two gives

$$
 (7x-H'_0)^2+2(7y-H'_1)^2\le 2E'_0 ,
$$

where subscripts $0,1$ denote integral coefficients in the basis $1,u$. This bounds both coordinates with integer square roots. Test every point in the resulting box by the original exact Gram inequalities. For speed the code changes the unit while this strictly decreases the positive integer $E'_0$. Every choice of unit is a bijection of the lattice, and the search for the unit terminates.

If one of these $c$'s is good, Section 6 gives a four-square representation of the corresponding $\alpha$.  If none is good, the script tests exact actuality of every $M_c$.  For a singular actual $M_c$, Lemma 1 gives an $I_4$-representation; for a nonsingular actual form, He--Hu's theorem $g_S(2)=5$ gives an $I_5$-representation.  Hence every actual $M_c$ in our list is detected by the recursive search `rep_upto(M,5)`.  If an actual form were found, the script also checks whether it is already $I_4$; if not, it would print `UNRESOLVED`.  No such line occurs.

The norm filter leaves 129,858 candidate coefficient quadruples. The congruence filter retains 84,464 pairs after applying the unit representatives. Of these, 63,992 have no good parameter, and none of those yields an actual form.

Thus, in the norm range (26), every square class which can occur under the counterexample assumption has a good fibre, unless it is not a sum of squares at all.  More precisely:

- `good` cases are immediately $I_4$ by Section 6;
- among `nogood` cases the exact five-square test found no actual form;
- hence none of them can come from an $\alpha\in\sum\mathcal O_K^2$ with $\ell(\alpha)>4$.

This contradicts the existence of the hypothetical counterexample.  Therefore

$$
\mathcal P(\mathcal O_K)\le4.
$$

Together with (3),

$$
\boxed{\mathcal P(\mathcal O_K)=4}.
$$

### 10. Reproducible verification script

The following is the script used for the finite step.  The search box and the tests for membership, positivity, congruence and representation all use integer arithmetic.  In the vectorized first stage all integers have absolute value below $2\cdot10^5$ before squaring, so the 64-bit intermediate products do not overflow; NumPy is used only for speed.

```python
import time
from math import isqrt

NMAX=6997

# Rigorous padding bounds from |beta0_s| < 67.
PX,PY,QX,QY = 211,150,36,26

def add(a,b): return (a[0]+b[0], a[1]+b[1])
def sub(a,b): return (a[0]-b[0], a[1]-b[1])
def neg(a): return (-a[0],-a[1])
def kmul(k,a): return (k*a[0],k*a[1])
def mulS(a,b):
    x,y=a; c,d=b
    return (x*c+2*y*d, x*d+y*c)
def sqS(a): return mulS(a,a)
U=(0,1); U3=(0,2)

def scmp(a):
    x,y=a
    if x==0 and y==0: return 0
    if x>=0 and y>=0: return 1
    if x<=0 and y<=0: return -1
    d=x*x-2*y*y
    if x>0 and y<0: return 1 if d>0 else -1
    return 1 if d<0 else -1

def tge(a): return scmp(a)>=0 and scmp((a[0],-a[1]))>=0
def tgt(a): return scmp(a)>0 and scmp((a[0],-a[1]))>0
def normS(a): return a[0]*a[0]-2*a[1]*a[1]

def omul(X,Y):
    P1,Q1=X; P2,Q2=Y
    P=sub(mulS(P1,P2),mulS(Q1,Q2))
    Q=add(add(mulS(P1,Q2),mulS(P2,Q1)),kmul(3,mulS(U,mulS(Q1,Q2))))
    return P,Q

def Ebeta(X):
    P,Q=X
    return add(add(sqS(P),kmul(3,mulS(U,mulS(P,Q)))),sqS(Q))

def gramC(P,Q,c):
    p=add(kmul(2,c),mulS(U3,P))
    r=mulS(U,sub(Q,kmul(3,c)))
    q=kmul(2,c)
    return p,r,q

def detM(M):
    p,r,q=M
    return sub(mulS(p,q),sqS(r))

def psdM(M):
    p,r,q=M
    return tge(p) and tge(q) and tge(detM(M))

def spow(j):
    if j>=0:
        base=(3,2); R=(1,0)
        for _ in range(j): R=mulS(R,base)
        return R
    base=(3,-2); R=(1,0)
    for _ in range(-j): R=mulS(R,base)
    return R

def rect_points(P, Q):
    H = add(kmul(3, Q), mulS(U, P))
    E = Ebeta((P, Q))
    if not tgt(E):
        return []
    eta = (1, 0)
    center, energy = H, E
    for direction in ((3, 2), (3, -2)):
        inverse = (direction[0], -direction[1])
        factor = sqS(inverse)
        while mulS(energy, factor)[0] < energy[0]:
            energy = mulS(energy, factor)
            center = mulS(center, inverse)
            eta = mulS(eta, direction)
    x_bound = isqrt(2 * energy[0])
    y_bound = isqrt(energy[0])
    xlo, xhi = (center[0] - x_bound + 6) // 7, (center[0] + x_bound) // 7
    ylo, yhi = (center[1] - y_bound + 6) // 7, (center[1] + y_bound) // 7
    points = []
    for x in range(xlo, xhi + 1):
        for y in range(ylo, yhi + 1):
            c = mulS(eta, (x, y))
            if psdM(gramC(P, Q, c)):
                points.append(c)
    return points

EPcache={}; CCcache={}; Rcache={}
def poss_exact(e,include_zero=False):
    if not tge(e): return []
    if e==(0,0): return [(0,0)] if include_zero else []
    e0=e[0]; xm=isqrt(e0); ym=isqrt(e0//2)
    out=[(0,0)] if include_zero else []
    for x in range(-xm,xm+1):
        for y in range(-ym,ym+1):
            if x==0 and y==0: continue
            a=(x,y)
            if tge(sub(e,sqS(a))): out.append(a)
    return out

def poss(e,include_zero=False):
    k=(e,include_zero)
    if k not in EPcache: EPcache[k]=poss_exact(e,include_zero)
    return EPcache[k]

def contributions(p,q):
    k=(p,q)
    if k in CCcache: return CCcache[k]
    aa=poss(p,True); dd=poss(q,True); out=[]; seen=set()
    for a in aa:
        pa=sqS(a)
        for b in dd:
            if a==(0,0) and b==(0,0): continue
            if (a,b)<(neg(a),neg(b)): continue
            co=(pa,mulS(a,b),sqS(b))
            if co not in seen:
                seen.add(co); out.append((a,b,co))
    CCcache[k]=out; return out

def rep_upto(M,n):
    k=(M,n)
    if k in Rcache: return Rcache[k]
    if not psdM(M): Rcache[k]=None; return None
    p,r,q=M; CS=contributions(p,q)
    def rec(start,rp,rr,rq,left):
        if rp==(0,0) and rr==(0,0) and rq==(0,0): return []
        if left==0 or not psdM((rp,rr,rq)): return None
        for i in range(start,len(CS)):
            a,b,co=CS[i]
            np=sub(rp,co[0]); nr=sub(rr,co[1]); nq=sub(rq,co[2])
            if not tge(np) or not tge(nq): continue
            ans=rec(i,np,nr,nq,left-1)
            if ans is not None: return [(a,b)]+ans
        return None
    ans=rec(0,p,r,q,n)
    Rcache[k]=ans; return ans

def stage1():
    import numpy as np
    P0=np.arange(-PX,PX+1,dtype=np.int64)[:,None]
    P1=np.arange(-PY,PY+1,dtype=np.int64)[None,:]
    P0sq=P0*P0; P1sq=P1*P1
    out=[]; t0=time.time()
    for qx in range(-QX,QX+1):
        for qy in range(-QY,QY+1):
            e0=P0sq+2*P1sq+qx*qx+2*qy*qy+6*(P0*qy+P1*qx)
            e1=2*P0*P1+2*qx*qy+3*(P0*qx+2*P1*qy)
            n=e0*e0-2*e1*e1
            mask=(e0>0)&(n>0)&(n<=NMAX)
            if not np.any(mask): continue
            ii,jj=np.nonzero(mask)
            for a,b in zip(ii.tolist(),jj.tolist()):
                px=int(P0[a,0]); py=int(P1[0,b])
                out.append(((px,py),(qx,qy),(int(e0[a,b]),int(e1[a,b])),int(n[a,b])))
    print('stage1 count',len(out),'time',round(time.time()-t0,1),flush=True)
    return out

def main():
    normlist=stage1()
    gens=[((1,1),(0,0)),((0,0),(1,0)),((-3,-2),(0,1))]
    cosets=[]
    for bits in [(a,b,c) for a in (0,1) for b in (0,1) for c in (0,1)]:
        R=((1,0),(0,0))
        for bit,g in zip(bits,gens):
            if bit: R=omul(R,g)
        cosets.append((bits,R))
    seen=set(); checked=0; total_points=0; no_good=0; tested_actual=0; bad=[]
    t=time.time()
    for idx,(P0,Q0,E0,n) in enumerate(normlist):
        for bits,R in cosets:
            P,Q=omul((P0,Q0),R)
            if (P[0]&1) or not (Q[0]&1): continue
            key=(P,Q)
            if key in seen: continue
            seen.add(key); checked+=1
            cs=rect_points(P,Q); total_points+=len(cs)
            good=[c for c in cs if not (c[0]%2==0 and c[1]%2==1)]
            if good: continue
            no_good+=1
            found_four=False; actual_nonfour=None
            for c in cs:
                M=gramC(P,Q,c)
                if rep_upto(M,5) is not None:
                    tested_actual+=1
                    if rep_upto(M,4) is not None:
                        found_four=True; break
                    if actual_nonfour is None: actual_nonfour=c
            if not found_four and actual_nonfour is not None:
                print('UNRESOLVED',P,Q,'E',Ebeta((P,Q)),'n',n,'c',actual_nonfour,flush=True)
                bad.append((P,Q,n,actual_nonfour))
    print('stage2 done checked',checked,'points',total_points,
          'nogood',no_good,'actual',tested_actual,'bad',len(bad),
          'time',round(time.time()-t,1),flush=True)

if __name__=='__main__': main()
```

## Source

Jakub Krásenský, Martin Raška, and Ester Sgallová, *Pythagoras numbers of orders in biquadratic fields*, **Expositiones Mathematicae 40 (2022), 1181–1228**, Conjecture 1.6(3), restricted to $K=\mathbb Q(\sqrt2,\sqrt7)$; see also Proposition 4.4(4) and §8.3.

[arXiv:2105.08860](https://arxiv.org/abs/2105.08860)
