# HYM006 · Equivalence of binary quadratic forms over real quadratic fields

*HY4*

## Problem

Let $K=\mathbb Q(\sqrt D)$, where $D>1$ is a squarefree integer, and let $\mathcal O_K$ be its ring of integers. Write $\gamma'$ for the conjugate of $\gamma\in K$.

An element of $\mathcal O_K$ is totally positive if it is positive under both real embeddings of $K$. A totally positive element is additively indecomposable if it cannot be written as a sum of two totally positive elements of $\mathcal O_K$. Two elements are associated if they differ by multiplication by a unit of $\mathcal O_K$.

Choose totally positive, additively indecomposable elements $\alpha,\beta\in\mathcal O_K$. Assume that $\beta$ is associated with neither $\alpha$ nor $\alpha'$, and that, for every $\eta\in\mathcal O_K$,

$$
\beta\notin\{\alpha\eta^2,\alpha'\eta^2\},\qquad
\alpha\notin\{\beta\eta^2,\beta'\eta^2\}.
$$

For rational integers $m,n$, define

$$
Q_1(x,y)=\alpha x^2+2mxy+\alpha'y^2,\qquad
Q_2(x,y)=\beta x^2+2nxy+\beta'y^2,
$$

and assume that both forms are positive definite under each real embedding of $K$.

Can such forms ever be equivalent over $\mathcal O_K$? Equivalently, can there exist a matrix

$$
U=\begin{pmatrix}u&v\\w&z\end{pmatrix}\in\mathrm{GL}_2(\mathcal O_K)
$$

such that $Q_1(x,y)=Q_2(ux+vy,wx+zy)$ identically?

## Solution

The answer is **yes**. In fact, the question asked by Tinková–Yatsyna (arXiv:2502.05991, §5.2) has a quite small affirmative instance.

We use one standard external result: the continued-fraction characterization of additively indecomposable integers in real quadratic fields. I state it in the indexing convention of Hejda–Kala.

**Theorem (Dress–Scharlau; Hejda–Kala formulation).** Let $K=\mathbb Q(\sqrt D)$ with $D>1$ squarefree and

$$
\omega_D=\begin{cases}
\sqrt D,&D\equiv2,3\pmod4,\\[1mm]
(1+\sqrt D)/2,&D\equiv1\pmod4.
\end{cases}
$$

Put

$$
\sigma_D=\omega_D+\lfloor-\omega_D'\rfloor=[\overline{u_0,\dots,u_{s-1}}],
$$

extend $u_{j+s}=u_j$, and define convergents

$$
\frac{p_i}{q_i}=[\lceil u_0/2\rceil,u_1,\dots,u_i],\qquad p_{-1}=1,\ q_{-1}=0.
$$

Let

$$
\alpha_i=p_i-q_i\omega_D',\qquad \alpha_{i,r}=\alpha_i+r\alpha_{i+1}.
$$

Then the totally positive additively indecomposable elements of $\mathcal O_K$ are exactly

$$
\alpha_{i,r},\ \alpha_{i,r}'\qquad(i\ge -1\text{ odd},\ 0\le r<u_{i+2}).
$$

This is the classical Dress–Scharlau theorem; see A. Dress and R. Scharlau, *Indecomposable totally positive numbers in real quadratic orders*, J. Number Theory **14** (1982), 292–306, and T. Hejda and V. Kala, *Additive structure of totally positive quadratic integers*, arXiv:1706.09178, the bullet list after equation (1). Its hypotheses are satisfied in the example below since $41$ is squarefree and $K$ is real quadratic.

---

Take $D=41$, $K=\mathbb Q(\sqrt{41})$, and write $s=\sqrt{41}$. Then

$$
\mathcal O_K=\mathbb Z\!\left[\frac{1+s}{2}\right].
$$

Set

$$
\alpha=13-2s,\qquad
\beta=\frac{173-27s}{2},\qquad
m=2,\qquad n=3.
$$

### 1. The elements $\alpha,\beta$ are indecomposable

Here $\omega=(1+s)/2$, $\omega'=(1-s)/2$, and

$$
\sigma=\omega+\lfloor-\omega'\rfloor=\omega+2=\frac{5+s}{2}
=[\overline{5,1,2,2,1}].
$$

Thus $u_0=5,u_1=1,u_2=2,u_3=2,u_4=1$, and $u_5=u_0=5$. The relevant convergents are

$$
\begin{array}{c|rrrrrr}
i&-1&0&1&2&3&4\\ \hline
p_i&1&3&4&11&26&37\\
q_i&0&1&1&3&7&10
\end{array}
$$

and so

$$
\alpha_1=\frac{7+s}{2},\quad
\alpha_2=\frac{19+3s}{2},\quad
\alpha_3=\frac{45+7s}{2},\quad
\alpha_4=32+5s.
$$

Since $1$ and $3$ are odd and $u_3=2,\ u_5=5$, the theorem gives:

$$
\alpha_{1,1}=\alpha_1+\alpha_2=\frac{26+4s}{2}=13+2s=\alpha',
$$

and

$$
\alpha_{3,2}=\alpha_3+2\alpha_4
=\frac{45+7s}{2}+2(32+5s)
=\frac{173+27s}{2}=\beta'.
$$

Both $r$-values are allowed: $0\le1<u_3=2$ and $0\le2<u_5=5$. Hence $\alpha'$ and $\beta'$ are indecomposable, and therefore so are their conjugates $\alpha$ and $\beta$.

### 2. The hypotheses excluding association and square multiples hold

First,

$$
N(\alpha)=(13)^2-41(2)^2=169-164=5,
$$

and

$$
N(\beta)=\frac{173^2-41\cdot27^2}{4}
=\frac{29929-29889}{4}=10.
$$

Also

$$
13^2>41\cdot2^2,\qquad 173^2>41\cdot27^2,
$$

so $\alpha,\beta\succ0$.

If $\beta$ were associated with $\alpha$ or $\alpha'$, then $N(\beta)/N(\alpha)=10/5=2$ would be the norm of a unit, impossible. More explicitly, as both elements are totally positive, such a unit would have positive norm, hence norm $1$.

For the square conditions, if $\beta=\alpha\eta^2$ or $\beta=\alpha'\eta^2$, then

$$
2=\frac{N(\beta)}{N(\alpha)}=N(\eta)^2,
$$

impossible because $N(\eta)\in\mathbb Z$. Similarly, if $\alpha=\beta\eta^2$ or $\alpha=\beta'\eta^2$, then

$$
\frac12=\frac{N(\alpha)}{N(\beta)}=N(\eta)^2,
$$

also impossible. Thus all the required non-association and non-square hypotheses are satisfied.

### 3. Both forms are positive definite

We have

$$
N(\alpha)-m^2=5-4=1>0,\qquad
N(\beta)-n^2=10-9=1>0.
$$

Together with $\alpha,\beta\succ0$, this says exactly that each Gram matrix

$$
\begin{pmatrix}\alpha&2\\2&\alpha'\end{pmatrix},
\qquad
\begin{pmatrix}\beta&3\\3&\beta'\end{pmatrix}
$$

is positive definite under the identity embedding. After conjugation the same determinant condition holds, so both forms are positive definite under both real embeddings.

### 4. An explicit isometry

Define

$$
U=\begin{pmatrix}
u&v\\ w&z
\end{pmatrix}
=
\begin{pmatrix}
\dfrac{-5-s}{2} & -32-5s\\[2mm]
\dfrac{-19+3s}{2} & 1
\end{pmatrix}.
$$

All entries lie in $\mathcal O_K$. Also

$$
vw=(-32-5s)\frac{-19+3s}{2}=\frac{-7-s}{2},
$$

so

$$
\det U=uz-vw=\frac{-5-s}{2}-\frac{-7-s}{2}=1.
$$

Thus $U\in\mathrm{GL}_2(\mathcal O_K)$.

Let

$$
Q_1(x,y)=\alpha x^2+4xy+\alpha'y^2,\qquad
Q_2(x,y)=\beta x^2+6xy+\beta'y^2.
$$

We verify $Q_1(x,y)=Q_2(ux+vy,wx+zy)$. The coefficient of $x^2$ is $Q_2(u,w)$. Here

$$
u^2=\frac{33+5s}{2},\qquad
w^2=\frac{365-57s}{2},\qquad
uw=s-7,
$$

whence

$$
\begin{aligned}
Q_2(u,w)
&=\beta u^2+6uw+\beta'w^2\\
&=\frac{87-13s}{2}+(6s-42)+\frac{23-3s}{2}\\
&=13-2s=\alpha.
\end{aligned}
$$

The coefficient of $y^2$ is $Q_2(v,z)$. Since $z=1$,

$$
v^2=2049+320s,
$$

and

$$
\begin{aligned}
Q_2(v,z)
&=\beta v^2+6vz+\beta'z^2\\
&=\frac{237+37s}{2}+(-192-30s)+\frac{173+27s}{2}\\
&=13+2s=\alpha'.
\end{aligned}
$$

Finally, the off-diagonal Gram entry is

$$
B=\beta uv+3(uz+vw)+\beta'wz.
$$

We have

$$
uv=\frac{365+57s}{2},\qquad
uz=\frac{-5-s}{2},\qquad
vw=\frac{-7-s}{2},\qquad
wz=\frac{-19+3s}{2},
$$

so

$$
uz+vw=-6-s,
$$

and

$$
\beta uv=\frac{23+3s}{2},\qquad
\beta'wz=\frac{17+3s}{2}.
$$

Therefore

$$
B=\frac{23+3s}{2}+3(-6-s)+\frac{17+3s}{2}=2=m.
$$

Thus

$$
Q_2(ux+vy,wx+zy)
=\alpha x^2+2mxy+\alpha'y^2
=Q_1(x,y),
$$

as claimed.

Hence the two forms are equivalent over $\mathcal O_K$, while all hypotheses of the problem are satisfied. Therefore such forms **can** be equivalent.

## Source

Magdaléna Tinková and Pavlo Yatsyna, *Additively indecomposable quadratic forms over totally real number fields*, **arXiv:2502.05991v2**, §5.2, the unnumbered Question after Lemma 5.12 and before Proposition 5.13.

[arXiv:2502.05991v2](https://arxiv.org/abs/2502.05991v2)
