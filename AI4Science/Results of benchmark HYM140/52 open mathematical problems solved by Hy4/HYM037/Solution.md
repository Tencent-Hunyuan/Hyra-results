# HYM037 · Abelian Obata holonomy for nilpotent hypercomplex Lie groups

*HY4*

## Problem

Let $G$ be a nilpotent Lie group equipped with a left-invariant hypercomplex structure $(I,J,K)$. Thus $I,J,K$ are integrable complex structures on $G$, invariant under left translations, satisfying

$$
I^2=J^2=K^2=-\mathrm{Id},\qquad IJ=K=-JI.
$$

The **Obata connection** is the unique torsion-free connection $\nabla$ preserving all three structures:

$$
\nabla I=\nabla J=\nabla K=0.
$$

Is the holonomy Lie algebra of $\nabla$ always abelian? Equivalently, if $\mathfrak{hol}_e(\nabla)\subseteq\operatorname{End}(T_eG)$ denotes the holonomy algebra at the identity, must

$$
[A,B]=0\qquad\text{for all }A,B\in\mathfrak{hol}_e(\nabla)?
$$

There is no restriction on the nilpotency class of $G$. The question concerns the holonomy algebra, not necessarily the full holonomy group.

## Solution

We give an explicit counterexample. Let $G$ be the connected simply connected Lie group whose Lie algebra $\mathfrak g$ is constructed below.

### 1. Standard facts used

We use two classical results.

1. **Obata's uniqueness theorem.** For an integrable hypercomplex structure $(I,J,K)$ there is a unique torsion-free connection $\nabla$ with $\nabla I=\nabla J=\nabla K=0$. See M. Obata, *Affine connections on manifolds with almost complex, quaternion or Hermitian structure*, Japan. J. Math. **26** (1956), 43–79.

2. **Ambrose–Singer.** For any smooth connection on a connected manifold, the holonomy Lie algebra at $p$ contains the curvature endomorphisms $R_p(X,Y)$. This is the constant-path case of W. Ambrose and I. M. Singer, *A theorem on holonomy*, Trans. Amer. Math. Soc. **75** (1953), 428–443. (Their theorem describes the restricted holonomy algebra; the full holonomy group has the same Lie algebra.)

We shall also use the following elementary lemma. With the convention

$$
N_A(x,y)=[x,y]+A[Ax,y]+A[x,Ay]-[Ax,Ay],
$$

if $A^2=-\mathrm{Id}$, $\nabla$ is torsion-free, and $\nabla_x(Ay)=A\nabla_xy$ for all $x,y$, then $N_A=0$. Indeed,

$$
\begin{aligned}
N_A(x,y)
&=(\nabla_xy-\nabla_yx)
 +A(\nabla_{Ax}y-\nabla_yAx)
 +A(\nabla_xAy-\nabla_{Ay}x) \\
&\quad -(\nabla_{Ax}Ay-\nabla_{Ay}Ax)\\
&=(\nabla_xy-\nabla_yx)
 +(A\nabla_{Ax}y+\nabla_yx)
 +(-\nabla_xy-A\nabla_{Ay}x)\\
&\quad -(A\nabla_{Ax}y-A\nabla_{Ay}x)=0.
\end{aligned}
$$

### 2. The Lie algebra

Let $\mathbb H$ have basis $(\mathbf 1,\mathbf i,\mathbf j,\mathbf k)$. Decompose

$$
\mathfrak g=Q_0\oplus Q_1\oplus Q_2\oplus Q_3,\qquad Q_r\cong\mathbb H,
$$

with bases

$$
\begin{aligned}
Q_0&=\operatorname{span}\{e_1,e_2,e_3,e_4\},&
Q_1&=\operatorname{span}\{e_5,e_6,e_7,e_8\},\\
Q_2&=\operatorname{span}\{e_9,e_{10},e_{11},e_{12}\},&
Q_3&=\operatorname{span}\{f_1,f_2,f_3,f_4\},
\end{aligned}
$$

always identified with $(\mathbf 1,\mathbf i,\mathbf j,\mathbf k)$. Let $I,J,K$ act on each $Q_r$ as left multiplication by $\mathbf i,\mathbf j,\mathbf k$, respectively.

Define a skew bracket by the following non-zero brackets; all brackets omitted below are zero, except for skew-symmetry:

$$
[e_1,e_2]=-e_8,\qquad [e_3,e_4]=e_8,
$$

$$
[e_5,e_6]=e_9,\qquad [e_6,e_7]=-e_{11},\qquad [e_5,e_7]=e_{12},
$$

$$
[e_5,e_9]=4f_4,\quad [e_5,e_{10}]=-2f_3,\quad
[e_5,e_{11}]=2f_2,\quad [e_5,e_{12}]=-4f_1,
$$

$$
[e_6,e_9]=-f_3,\quad [e_6,e_{10}]=f_4,\quad
[e_6,e_{11}]=f_1,\quad [e_6,e_{12}]=-f_2,
$$

$$
[e_7,e_9]=f_2,\quad [e_7,e_{10}]=-f_1,\quad
[e_7,e_{11}]=f_4,\quad [e_7,e_{12}]=-f_3.
$$

#### Lie identity

Let $F=Q_3$. Modulo $F$, the quotient $\mathfrak q=\mathfrak g/F$ has only the brackets

$$
[e_1,e_2]=-e_8,\quad [e_3,e_4]=e_8,\quad
[e_5,e_6]=e_9,\quad [e_6,e_7]=-e_{11},\quad [e_5,e_7]=e_{12}.
$$

Thus $\mathfrak q$ is visibly 2-step nilpotent. The bracket on $\mathfrak g$ is a central extension of $\mathfrak q$ by $F$; write its central part as $\omega\in\Lambda^2\mathfrak q^*\otimes F$. Jacobi is equivalent to $d\omega=0$.

The central part is non-zero only on $Q_1\times Q_2$, and $\omega(e_8,Q_2)=0$. Hence $d\omega$ can be non-zero only on the triple $(e_5,e_6,e_7)$. For that triple,

$$
\begin{aligned}
d\omega(e_5,e_6,e_7)
&=\omega([e_5,e_6],e_7)+\omega([e_6,e_7],e_5)+\omega([e_7,e_5],e_6)\\
&=\omega(e_9,e_7)+\omega(-e_{11},e_5)+\omega(-e_{12},e_6)\\
&=-f_2+2f_2-f_2=0.
\end{aligned}
$$

Therefore the bracket is Lie.

#### Nilpotency

The first derived algebra is

$$
\mathfrak g^2=[\mathfrak g,\mathfrak g]
 =\operatorname{span}\{e_8,e_9,e_{11},e_{12},f_1,f_2,f_3,f_4\}.
$$

Bracketing this space once more gives only $F$, and

$$
-\tfrac14[e_5,e_{12}]=f_1,\quad
\tfrac12[e_5,e_{11}]=f_2,\quad
-[e_6,e_9]=f_3,\quad
\tfrac14[e_5,e_9]=f_4.
$$

Thus $\mathfrak g^3=F$, while $\mathfrak g^4=[F,\mathfrak g]=0$. Hence $\mathfrak g$ is 3-step nilpotent.

### 3. The Obata connection of this hypercomplex structure

For $q\in\mathbb H$, let $\rho_q^{rs}\colon Q_s\to Q_r$ denote right multiplication by $q$, extended by zero on the other blocks:

$$
\rho_q^{rs}(x)=xq\in Q_r\quad (x\in Q_s).
$$

Since $I,J,K$ act by left multiplication, every $\rho_q^{rs}$ commutes with $I,J,K$.

Define a left-invariant bilinear connection by prescribing the following operators and extending linearly in the first variable:

$$
\begin{array}{c|l}
x & \nabla_x\\ \hline
e_1 & -\frac12\rho_{\mathbf j}^{10}\\
e_2 & \frac12\rho_{\mathbf k}^{10}\\
e_3 & \frac12\rho_{\mathbf 1}^{10}\\
e_4 & \frac12\rho_{\mathbf i}^{10}\\
e_5 & -\frac12\rho_{\mathbf i}^{21}+3\rho_{\mathbf k}^{32}\\
e_6 & -\frac12\rho_{\mathbf 1}^{21}\\
e_7 & -\frac12\rho_{\mathbf k}^{21}\\
e_8 & -\frac12\rho_{\mathbf j}^{21}+\rho_{\mathbf 1}^{32}\\
e_9 & -\rho_{\mathbf k}^{31}\\
e_{10} & -\rho_{\mathbf j}^{31}\\
e_{11} & \rho_{\mathbf i}^{31}\\
e_{12} & \rho_{\mathbf 1}^{31}\\
f_s & 0\quad(s=1,2,3,4).
\end{array}
$$

A direct check from the table gives

$$
\nabla_xy-\nabla_yx=[x,y]
$$

for all basis vectors $x,y$; for example,

$$
[e_5,e_9]=3f_4-(-f_4)=4f_4,\qquad [e_8,e_9]=f_1-f_1=0,
$$

and the other listed brackets are obtained similarly, while all omitted ones are zero. Thus $\nabla$ is torsion-free. Also $\nabla I=\nabla J=\nabla K=0$, because each operator in the table is a linear combination of right multiplications.

By the lemma above, $I,J,K$ are integrable. Hence, by Obata's uniqueness theorem, this $\nabla$ is the Obata connection of the left-invariant hypercomplex structure.

### 4. Two curvature endomorphisms that do not commute

Let $L_x:=\nabla_x$. We use the curvature convention

$$
R(x,y)=[L_x,L_y]-L_{[x,y]}.
$$

Write $L_i=L_{e_i}$.

From the table, $L_1,L_2$ map $Q_0$ into $Q_1$ and vanish on $Q_1\oplus Q_2\oplus Q_3$. Hence $L_1L_2=L_2L_1=0$. Since $[e_1,e_2]=-e_8$,

$$
R(e_1,e_2)=L_8.
$$

In particular,

$$
R(e_1,e_2)(e_{12})=f_4.
$$

Next, $[e_1,e_5]=0$, and $L_1L_5=0$ because $L_5$ maps $Q_1$ and $Q_2$, while $L_1$ only has source $Q_0$. Thus

$$
R(e_1,e_5)=-L_5L_1.
$$

Using

$$
L_1=-\frac12\rho_{\mathbf j}^{10},\qquad
L_5=-\frac12\rho_{\mathbf i}^{21}+3\rho_{\mathbf k}^{32},
$$

only the first summand of $L_5$ contributes to $L_5L_1$. Since
$\rho_b^{tr}\rho_a^{rs}=\rho_{ab}^{ts}$, we get

$$
L_5L_1=
\frac14\rho_{\mathbf j\mathbf i}^{20}
=-\frac14\rho_{\mathbf k}^{20}.
$$

Therefore

$$
R(e_1,e_5)=\frac14\rho_{\mathbf k}^{20},
$$

so

$$
R(e_1,e_5)(e_1)=\frac14 e_{12}.
$$

Now $R(e_1,e_2)=L_8=-\frac12\rho_{\mathbf j}^{21}+\rho_{\mathbf 1}^{32}$. Hence

$$
\begin{aligned}
[R(e_1,e_2),R(e_1,e_5)](e_1)
&=R(e_1,e_2)\!\left(\frac14 e_{12}\right)
  -R(e_1,e_5)\!\left(R(e_1,e_2)e_1\right)\\
&=\frac14 f_4-0\\
&\neq0.
\end{aligned}
$$

By Ambrose–Singer, both $R(e_1,e_2)$ and $R(e_1,e_5)$ lie in $\mathfrak{hol}_e(\nabla)$. Their commutator is non-zero, so $\mathfrak{hol}_e(\nabla)$ is not abelian.

Therefore the answer to the question is **no**: the holonomy Lie algebra of the Obata connection of a nilpotent Lie group with left-invariant hypercomplex structure need not be abelian.

#### Literature context

Andrada–Barberis–Brienza, *Holonomy of the Obata connection on 2-step hypercomplex nilmanifolds*, arXiv:2508.07889, prove that the holonomy algebra is abelian in the 2-step case and ask at the end of their paper whether this holds for all nilpotent hypercomplex Lie groups. The construction above answers that question negatively, already in nilpotency class $3$.

## Source

Adrián Andrada, María Laura Barberis, and Beatrice Brienza, *Holonomy of the Obata connection on 2-step hypercomplex nilmanifolds*, **arXiv:2508.07889v2**, **Question 7.4, p. 17**. The preceding discussion specifies a nilpotent Lie group with a left-invariant hypercomplex structure; the question is not limited to the two-step case appearing in the title.

[Question 7.4 (PDF, p. 17)](https://arxiv.org/pdf/2508.07889v2#page=17) · [arXiv:2508.07889v2](https://arxiv.org/abs/2508.07889v2)
