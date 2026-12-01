# HYM095 · Automorphisms of integral dihedral quandle algebras

*HY4*

## Problem

For an integer $k\ge1$, let $R_{4k}=\mathbb Z/(4k)\mathbb Z$ with the dihedral quandle operation

$$
i*j=2j-i\pmod{4k}.
$$

Let $\mathbb Z[R_{4k}]$ be the free abelian group on basis elements $u_i$, indexed by $i\in R_{4k}$, equipped with the bilinear multiplication determined by

$$
u_i u_j=u_{2j-i},
$$

where indices are taken modulo $4k$. This multiplication is not assumed associative.

Determine the group

$$
\operatorname{Aut}_{\mathbb Z\text{-alg}}\bigl(\mathbb Z[R_{4k}]\bigr)
$$

for arbitrary $k$: describe all invertible $\mathbb Z$-linear maps preserving this multiplication and their group structure under composition. Such maps need not permute the displayed basis. The question asks for a general description, not just the case $k=1$.

## Solution

We give a recursive description which, for each fixed $k$, has finitely many stages and is completely explicit in terms of integer matrices and linear congruences.  The main new point is that although automorphisms are not assumed to permute the basis, every automorphism in the multiples-of-$4$ case preserves the symmetric/antisymmetric splitting at the first doubling; this forces the possible “shear” term to disappear.

### 1. Notation and the answer

For $n\ge 1$, write

$$
A_n=\mathbb Z[R_n]=\bigoplus_{i\in\mathbb Z/n}\mathbb Z u_i,\qquad
u_i u_j=u_{2j-i}.
$$

We use the same non-unital, non-associative notion of $\mathbb Z$-algebra automorphism as in the quandle-ring literature: a $\mathbb Z$-linear bijection $T$ with $T(xy)=T(x)T(y)$.

When $n=2M$, put

$$
H_i=u_i+u_{i+M},\qquad Z_i=u_i-u_{i+M}\qquad(i\in\mathbb Z/2M),
$$

so that

$$
H_{i+M}=H_i,\qquad Z_{i+M}=-Z_i.
$$

Let $\mathcal H_{2M}=\bigoplus_{i=0}^{M-1}\mathbb ZH_i$ and $\mathcal Z_{2M}=\bigoplus_{i=0}^{M-1}\mathbb ZZ_i$.  We shall identify the basis $Z_i$ of $\mathcal Z_{2M}$ with a free abelian group $I_M$ on symbols $z_i$, $i\in\mathbb Z/M$, extended by the rule $z_{i+M}=-z_i$.  For $x=\sum_jx_jv_j\in A_M$, define a $\mathbb Z$-linear operator $\rho_M(x)$ on $I_M$ by

$$
\rho_M(x)(z_i)=\sum_jx_jz_{2j-i}.
$$

Equivalently, $\rho_M(v_j)(z_i)=z_{2j-i}$.  This is well defined because replacing $i$ by $i+M$ changes both sides by a sign, and replacing $j$ by $j+M$ leaves $z_{2j-i}$ unchanged.

For an automorphism $\psi\in\operatorname{Aut}(A_M)$, denote by $P_\psi$ its matrix in the usual basis $v_0,\dots,v_{M-1}$.

We use one external input.

> **Odd-order theorem** (Sangaré–Ta, *Idempotents, automorphism groups, and commutator widths of quandle algebras*, arXiv:2608.01550v2, Prop. 4.6). If $m$ is odd, then
>
> $$
> \operatorname{Aut}(A_m)\cong \operatorname{Aut}(R_m).
> $$
>
> Moreover, Elhamdadi–MacQuarrie–Restrepo, *Automorphism Groups of Quandles*, J. Algebra Appl. **11** (2012), 1250008, Thm. 2.1, gives
>
> $$
> \operatorname{Aut}(R_m)=\{i\mapsto ai+b:\ a\in(\mathbb Z/m)^\times,\ b\in\mathbb Z/m\}.
> $$
>
> Thus, for odd $m$,
>
> $$
> \operatorname{Aut}(A_m)=\operatorname{Aff}_1(\mathbb Z/m).
> $$
>
> The hypotheses match: $m$ is odd, the coefficient ring is $\mathbb Z$, and the paper uses exactly the same non-associative $\mathbb Z$-algebra automorphisms.

Now define groups $B_{2M}\subseteq\operatorname{Aut}(A_{2M})$ recursively as follows.

* If $M$ is odd, $B_{2M}$ consists of all pairs $(\psi,C)$ with

  $$
  \psi\in\operatorname{Aut}(A_M)=\operatorname{Aff}_1(\mathbb Z/M),\qquad
  C\in\operatorname{GL}_{\mathbb Z}(I_M),
  $$

  satisfying

  $$
  C\rho_M(y)=\rho_M(\psi(y))C\quad\text{for all }y\in A_M,
  \qquad
  P_\psi\equiv C\pmod 2.
  $$

* If $M$ is even, $B_{2M}$ consists of all pairs $(\psi,C)$ with

  $$
  \psi\in B_M,\qquad C\in\operatorname{GL}_{\mathbb Z}(I_M),
  $$

  satisfying the same two conditions

  $$
  C\rho_M(y)=\rho_M(\psi(y))C,\qquad P_\psi\equiv C\pmod 2.
  $$

The automorphism corresponding to $(\psi,C)$ is defined by

$$
T_{\psi,C}(H_i)=\sum_{j=0}^{M-1}(P_\psi)_{ji}H_j,\qquad
T_{\psi,C}(Z_i)=\sum_{j=0}^{M-1}C_{ji}Z_j.
$$

In the original basis this is

$$
\boxed{
\begin{aligned}
T_{\psi,C}(u_i)
&=\sum_{j=0}^{M-1}
\left(\frac{(P_\psi)_{ji}+C_{ji}}2\,u_j+
      \frac{(P_\psi)_{ji}-C_{ji}}2\,u_{j+M}\right),\\[2mm]
T_{\psi,C}(u_{i+M})
&=\sum_{j=0}^{M-1}
\left(\frac{(P_\psi)_{ji}-C_{ji}}2\,u_j+
      \frac{(P_\psi)_{ji}+C_{ji}}2\,u_{j+M}\right),
\end{aligned}}
\tag{1}
$$

for $0\le i<M$.  The congruence $P_\psi\equiv C\pmod2$ says exactly that these coefficients are integers.

The group law is componentwise at the current level:

$$
T_{\psi,C}\circ T_{\psi',C'}=
T_{\psi\circ\psi',\,CC'} .
\tag{2}
$$

The identity is $T_{\mathrm{id},\mathrm{id}}$, and

$$
T_{\psi,C}^{-1}=T_{\psi^{-1},\,C^{-1}}.
$$

Our main result is:

> **Theorem.** If $n$ is divisible by $4$, then
>
> $$
> \operatorname{Aut}(A_n)=B_n.
> $$
>
> Hence for $n=4k$, the displayed formula (1), applied recursively down to the odd part of $n$, gives all automorphisms, and (2) gives the group structure.

Equivalently, if $4k=2^s m$ with $s\ge2$ and $m$ odd, put $N_r=2^rm$.  Define $\Gamma_0=\operatorname{Aff}_1(\mathbb Z/m)$.  For $r\ge1$, define $\Gamma_r$ from $\Gamma_{r-1}$ by the pair construction above with $M=N_{r-1}$.  Then

$$
\operatorname{Aut}(A_{4k})=\Gamma_s.
$$

For $r=1$, $\Gamma_1$ is only the balanced subgroup of $\operatorname{Aut}(A_{2m})$; this is intentional.  From $r=2$ onward, the theorem says that the balanced subgroup is already the whole automorphism group.

If a concrete standard matrix is desired at the next step, use (1) to compute it.  In particular, if $\psi=T_{\eta,D}\in B_M$ and $M=2L$, then the usual matrix of $\psi$ is

$$
P_\psi=\frac12
\begin{pmatrix}
P_\eta+D & P_\eta-D\\
P_\eta-D & P_\eta+D
\end{pmatrix},
\tag{3}
$$

where rows and columns are split into the first $L$ indices and the last $L$ indices.  This is integral by the preceding congruence.

### 2. The one-step decomposition

We prove a statement valid for every even modulus; the theorem will follow by specializing.

Let $n=2M$, and use $v_i$ for the basis of $A_M$.  In $A_{2M}$ we have

$$
H_x=\sum_i x_iH_i,\qquad Z_a=\sum_i a_iZ_i.
$$

A direct calculation gives

$$
H_xH_y=2H_{xy},\qquad
Z_aH_y=2Z_{\rho_M(y)a},\qquad
H_xZ_b=0,\qquad
Z_aZ_b=0.
\tag{4}
$$

Also

$$
\mathcal Z_{2M}=\{z\in A_{2M}: A_{2M}z=0\}.
\tag{5}
$$

Indeed, $A_{2M}Z_i=0$; conversely, if $a=\sum_{r=0}^{2M-1}a_ru_r$ and $u_s a=0$ for every $s$, comparing the coefficient of $u_{2j-s}$ gives $a_j+a_{j+M}=0$ for every $j$, so $a\in\mathcal Z_{2M}$.  Thus $\mathcal Z_{2M}$ is characteristic, and every automorphism induces one on

$$
A_{2M}/\mathcal Z_{2M}\cong A_M.
$$

#### Proposition

Let $T\in\operatorname{Aut}(A_{2M})$.  There are unique maps

$$
P\in\operatorname{Aut}(A_M),\quad
C\in\operatorname{GL}_{\mathbb Z}(I_M),\quad
W\in\operatorname{Hom}_{\mathbb Z}(A_M,I_M)
$$

such that

$$
T(H_x)=H_{Px}+Z_{Wx},\qquad T(Z_a)=Z_{Ca},
\tag{6}
$$

and

$$
C\rho_M(y)=\rho_M(Py)C,
\tag{7}
$$

$$
W(xy)=W(x)\diamond Py:=\rho_M(Py)W(x),
\tag{8}
$$

$$
P_{\text{mat}}\equiv C_{\text{mat}}+W_{\text{mat}}\pmod2.
\tag{9}
$$

Conversely, any such data define an automorphism of $A_{2M}$.

Here $P_{\text{mat}}$, $C_{\text{mat}}$, $W_{\text{mat}}$ are matrices in the bases $v_i$, $z_i$.

#### Proof

By (5), $T(\mathcal Z_{2M})=\mathcal Z_{2M}$; write $T(Z_i)=Z_{Cz_i}$.  The induced automorphism on the quotient is $P$.  For $H_i=2u_i-Z_i$, write $T(u_i)=s(Pv_i)+h_i$, where $s$ is the section $s(v_i)=u_i$ for $0\le i<M$.  Then

$$
T(u_{i+M})=s(Pv_i)+h_i-Cz_i,
$$

and hence

$$
T(H_i)=T(u_i)+T(u_{i+M})
      =2s(Pv_i)+2h_i-Cz_i
      =H_{Pv_i}+Z_{Pv_i+2h_i-Cz_i}.
$$

So $W$ is integral and is uniquely determined.  Since $T(u_i)$ and $T(u_{i+M})$ are integral, the matrix congruence (9) follows from

$$
T(u_i)=\frac12T(H_i+Z_i),\qquad
T(u_{i+M})=\frac12T(H_i-Z_i).
$$

Now apply $T$ to the four types of products in (4).  From $H_xH_y=2H_{xy}$:

$$
T(H_xH_y)=2H_{P(xy)}+2Z_{W(xy)},
$$

whereas

$$
T(H_x)T(H_y)
=(H_{Px}+Z_{Wx})(H_{Py}+Z_{Wy})
=2H_{Px\,Py}+2Z_{\rho_M(Py)Wx}.
$$

Thus $P$ is multiplicative and $W$ satisfies (8).  From $Z_aH_y=2Z_{\rho_M(y)a}$:

$$
T(Z_aH_y)=2Z_{C\rho_M(y)a},
$$

whereas

$$
T(Z_a)T(H_y)=Z_{Ca}\,(H_{Py}+Z_{Wy})
=2Z_{\rho_M(Py)Ca}.
$$

This gives (7).  The products $H_xZ_b$ and $Z_aZ_b$ give no further conditions.  Since $T$ is invertible, $P$ and $C$ are invertible over $\mathbb Z$.

Conversely, (6) defines a $\mathbb Q$-linear map.  Conditions (7) and (8), together with $P\in\operatorname{Aut}(A_M)$, say exactly that it preserves the products in (4).  The congruence (9) says that the images of $u_i$ and $u_{i+M}$ are integral.  The determinant of the map in the $\mathbb Q$-basis $\{H_i,Z_i\}$ is $\det(P)\det(C)=\pm1$; determinant is unchanged by this change of $\mathbb Q$-basis, so the integral endomorphism has determinant $\pm1$ and is therefore an automorphism of the lattice.  This proves the proposition.  $\square$

### 3. Balanced automorphisms

Call an automorphism of $A_{2M}$ **balanced** if it preserves $\mathcal H_{2M}$.  In the proposition this is exactly $W=0$.

First note the kernel of $\rho_M$.  If $M$ is odd, $\rho_M$ is faithful.  If $M=2L$ is even, then

$$
\rho_M(v_{j+L})=-\rho_M(v_j),
$$

and these are the only relations; hence

$$
\ker\rho_M=\mathcal H_M=\langle v_j+v_{j+L}:0\le j<L\rangle.
\tag{10}
$$

Let $B_{2M}$ denote the balanced subgroup.  From the proposition and (10):

* if $M$ is odd, $P$ is any automorphism of $A_M$;
* if $M$ is even, $C$ invertible and $C\rho_M(y)=\rho_M(Py)C$ imply that $P$ preserves $\ker\rho_M=\mathcal H_M$, so $P\in B_M$.

Thus $B_{2M}$ has exactly the recursive description stated in Section 1.  The congruence in the proposition becomes $P\equiv C\pmod2$.  The displayed original-basis formula is the special case $W=0$ of (6).

The group law follows immediately from (6) with $W=0$:

$$
T_{\psi,C}\circ T_{\psi',C'}(H_x)
=T_{\psi,C}(H_{\psi'x})=H_{\psi\psi'x},
$$

and

$$
T_{\psi,C}\circ T_{\psi',C'}(Z_a)
=T_{\psi,C}(Z_{C'a})=Z_{CC'a}.
$$

The inverse statement is checked either from this or directly:
$C\rho_M(y)=\rho_M(\psi y)C$ implies
$C^{-1}\rho_M(y)=\rho_M(\psi^{-1}y)C^{-1}$, and $P\equiv C\pmod2$ implies $P^{-1}\equiv C^{-1}\pmod2$.

### 4. Why every automorphism is balanced when $4\mid n$

Assume now that $n=2M$ with $M$ even; this is the case $n\equiv0\pmod4$.  Let $T\in\operatorname{Aut}(A_{2M})$, and write it as in the proposition:

$$
T(H_x)=H_{Px}+Z_{Wx},\qquad T(Z_a)=Z_{Ca}.
$$

By (10), $C$ invertible and (7) force $P(\mathcal H_M)=\mathcal H_M$, so $P\in B_M$.

It remains to prove $W=0$.  Set $F=C^{-1}W:A_M\to I_M$.  From (7) and (8),

$$
F(xy)=F(x)\diamond y=\rho_M(y)F(x).
\tag{11}
$$

Write $M=2L$.  For each basis element $v_i$,

$$
v_iv_i=v_i,
$$

so (11) with $y=v_i$ gives

$$
F(v_i)=\rho_M(v_i)F(v_i).
\tag{12}
$$

Also

$$
v_i v_{i+L}=v_{2(i+L)-i}=v_i,
$$

while

$$
\rho_M(v_{i+L})(z_a)=z_{2(i+L)-a}=z_{2i-a+M}=-z_{2i-a}
=-\rho_M(v_i)(z_a).
$$

Thus $\rho_M(v_{i+L})=-\rho_M(v_i)$.  Using (11) with $y=v_{i+L}$ gives

$$
F(v_i)=\rho_M(v_{i+L})F(v_i)
      =-\rho_M(v_i)F(v_i)
      =-F(v_i)
$$

by (12).  Since $I_M$ is torsion-free over $\mathbb Z$, $F(v_i)=0$.  Hence $F=0$, and therefore $W=CF=0$.

So every automorphism of $A_{2M}$ is balanced when $M$ is even, and its quotient lies in $B_M$:

$$
\operatorname{Aut}(A_{2M})=B_{2M}\qquad(M\text{ even}).
\tag{13}
$$

This proves the theorem for every $n$ divisible by $4$.  Repeatedly applying (13), and using the odd-order theorem when the recursion reaches an odd modulus, gives the announced description of $\operatorname{Aut}(A_{4k})$.  $\square$

### 5. Checks and non-basis-permuting examples

For $k=1$, $n=4$.  The recursion starts with $A_1$, whose automorphism group is trivial.  For $A_2$, the balanced subgroup has $C=\pm1$.  For $A_4$, the semilinear and parity conditions give $8$ maps, precisely the affine maps

$$
u_i\longmapsto u_{ai+b},\qquad a\in\{1,3\},\ b\in\mathbb Z/4.
$$

This agrees with Bardakov–Passi–Singh, *Zero-divisors and idempotents in quandle rings*, Osaka J. Math. **59** (2022), Thm. 6.4.

For $k\ge2$, the group is strictly larger than the affine group.  Let $n=4k$, $M=2k$, and write

$$
w_i=u_i-u_{i+M}\quad(i\in\mathbb Z/n),\qquad w_{i+M}=-w_i.
$$

Define

$$
D(u_i)=
\begin{cases}
w_{i+1}+w_{i-1},& i\text{ even},\\
0,& i\text{ odd}.
\end{cases}
$$

Then $u_iw_j=0$ and $w_pu_j=w_{2j-p}$.  If $t=2j-i$, then $t\equiv i\pmod2$, and

$$
D(u_iu_j)=D(u_t)
=\begin{cases}
w_{t-1}+w_{t+1},& i\text{ even},\\
0,& i\text{ odd},
\end{cases}
=D(u_i)u_j+u_iD(u_j).
$$

Also $D^2=0$, because $D$ of every odd $w_p$ is $0$.  Hence for every $c\in\mathbb Z$,

$$
\Phi_c=\exp(cD)=I+cD
$$

is an integral algebra automorphism with inverse $\Phi_{-c}$.  For $k\ge2$,

$$
\Phi_c(u_0)=u_0+c(w_1+w_{-1})
=u_0+c(w_1-w_{2k-1})
$$

is not a basis element when $c\ne0$.  These automorphisms are included in the theorem: they have quotient identity and $W=0$, with $C=I+2cF$ for the corresponding centralizer endomorphism $F$.  Thus the recursive answer genuinely accounts for non-monomial automorphisms while excluding exactly those shears that cannot appear in the multiples-of-$4$ case.

### 6. Relation with earlier literature

Bardakov–Passi–Singh computed $A_4$ and posed the general dihedral integral case as Problem 6.5.  Sangaré–Ta computed $A_n$ for odd $n$ and $A_{2m}$ with $m$ odd; for $A_{2m}$ with $m$ even they proved only injectivity into

$$
\operatorname{GL}_m(\mathbb Z)\times\operatorname{Aut}(A_m)
$$

and posed the even-$m$ case as Problem 4.14.  The theorem above identifies the image in the subcase $4\mid n$, explains the absence of the shear term there, and gives the group law by a finite recursion to the odd case.

## Source

Birama Sangare and Lực Ta, *Idempotents, automorphism groups, and commutator widths of quandle algebras*, **arXiv:2608.01550v2**, **Problem 4.14**. The source writes the quandle order as $2n$ with $n$ even, equivalently $4k$.

[Problem 4.14](https://arxiv.org/html/2608.01550v2#S4.Thmtheorem14) · [arXiv:2608.01550v2](https://arxiv.org/abs/2608.01550v2)
