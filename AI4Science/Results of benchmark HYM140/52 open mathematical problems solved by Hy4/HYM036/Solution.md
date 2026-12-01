# HYM036 · A noncompact pluricanonical LCK metric that is not Vaisman

*HY4*

## Problem

A locally conformally Kähler (LCK) metric on a complex manifold $(M,J)$ is a Hermitian metric $g$ whose fundamental two-form $\omega(X,Y)=g(JX,Y)$ satisfies

$$
d\omega=\theta\wedge\omega,\qquad d\theta=0,
$$

for a real one-form $\theta$, called the Lee form. Let $\nabla$ be the Levi-Civita connection of $g$.

The metric is **pluricanonical** if $(\nabla\theta)^{1,1}=0$. Explicitly, since $d\theta=0$, the tensor $\nabla\theta$ is symmetric, and this condition means

$$
(\nabla_X\theta)(Y)+(\nabla_{JX}\theta)(JY)=0
\qquad\text{for all tangent vectors }X,Y.
$$

The metric is **Vaisman** if $\nabla\theta=0$.

Does there exist a pluricanonical, non-Vaisman LCK metric on a noncompact complex manifold? Thus the required example must satisfy $(\nabla\theta)^{1,1}=0$ but $\nabla\theta\not\equiv0$. The complex structure must be integrable; completeness of the metric is not required.

## Solution

**Answer: yes.** We give an explicit example in every complex dimension $n\ge 2$ (in particular in complex dimension $2$). The example is globally conformally Kähler, incomplete, and has integrable complex structure because it is an open subset of $\mathbb C^n$.

For context, the compact case is impossible: A. and S. Moroianu prove that every compact pluricanonical LCK manifold is Vaisman (Theorem 1 in *On pluricanonical locally conformally Kähler manifolds*, IMRN 2017, arXiv:1512.04318). That theorem is not used below; its compactness hypothesis fails for our $M$. Their complete noncompact theorem also does not apply: the metric below is incomplete.

### 1. A conformal-potential lemma

We use the convention in the question:

$$
\omega_h(X,Y)=h(JX,Y),\qquad \omega_h=i\,\partial\bar\partial F
$$

when $h$ is the Kähler metric with potential $F$.

Let $U\subset \mathbb R^n_x$ be open and let $F=F(x_1,\dots,x_n)>0$ be smooth with positive Euclidean Hessian

$$
H_{ij}:=\frac{\partial^2F}{\partial x_i\partial x_j}.
$$

Put $p_i:=\partial_iF$, $q:=H^{-1}p$, and assume

$$
p^T H^{-1}p=F. \tag{1}
$$

On $M:=U\times \mathbb R^n_y\subset\mathbb C^n$, $z_j=x_j+iy_j$, define $h$ by $\omega_h=i\partial\bar\partial F$. Since $F$ depends only on $x$,

$$
h=\frac12 H_{ij}(dx_i\,dx_j+dy_i\,dy_j),
$$

and $h$ is Kähler. Define

$$
g:=F^{-1}h,\qquad \omega_g:=F^{-1}\omega_h.
$$

Then

$$
d\omega_g=d(F^{-1})\wedge\omega_h=(-d\log F)\wedge\omega_g,
$$

so $g$ is LCK with Lee form

$$
\theta=-d\log F,\qquad d\theta=0.
$$

The conformal change formula for $g=e^u h$, here $u=-\log F$, gives

$$
\nabla^g\theta
=
-\frac1F\operatorname{Hess}_hF
+\frac{1}{2F^2}|dF|_h^2\,h. \tag{2}
$$

Indeed this follows from

$$
\nabla^g_XY=\nabla^h_XY+\frac12du(X)Y+\frac12du(Y)X-\frac12h(X,Y)\operatorname{grad}_hu.
$$

Assumption (1) says exactly

$$
|dF|_h^2=2p^TH^{-1}p=2F, \tag{3}
$$

because the inverse of the $x$- and $y$-blocks $\frac12H$ is $2H^{-1}$. Write

$$
E_i:=\partial_{x_i},\qquad Y_i:=\partial_{y_i}=JE_i.
$$

A direct Christoffel-symbol computation gives

$$
(\operatorname{Hess}_hF)(E_i,E_j)
=
H_{ij}-\frac12 H_{ij,k}q_k,\qquad
(\operatorname{Hess}_hF)(Y_i,Y_j)
=
\frac12 H_{ij,k}q_k,
$$

and the mixed components vanish. Here $H_{ij,k}:=\partial_kH_{ij}$. Substituting this and (3) into (2), we obtain

$$
B:=\nabla^g\theta,
$$

$$
B(E_i,E_j)=\frac{1}{2F}\bigl(H_{ij,k}q_k-H_{ij}\bigr),\qquad
B(Y_i,Y_j)=-\frac{1}{2F}\bigl(H_{ij,k}q_k-H_{ij}\bigr),\qquad
B(E_i,Y_j)=0. \tag{4}
$$

Thus

$$
B(E_i,E_j)+B(JE_i,JE_j)=0,\qquad
B(E_i,Y_j)+B(JE_i,JY_j)=0,
$$

and similarly on the remaining basis pairs. Hence $g$ is pluricanonical. Moreover $g$ is Vaisman iff the tensors in (4) vanish, i.e. iff

$$
H_{ij,k}q_k=H_{ij}\quad\text{for all }i,j. \tag{5}
$$

### 2. The explicit choice

Fix $n\ge2$ and take

$$
U:=\mathbb R^n_x\setminus\{0\},\qquad
M:=U\times\mathbb R^n_y
=\{z\in\mathbb C^n:\operatorname{Re}z\neq0\},
$$

with its standard integrable complex structure. This $M$ is open and noncompact. Let

$$
r:=|x|=\sqrt{x_1^2+\cdots+x_n^2},\qquad
u:=\frac{x}{r},\qquad
P:=I-u\otimes u,
$$

and choose

$$
F:=e^r.
$$

Then

$$
p=\nabla_{\mathbb R^n}F=e^r u,
$$

and

$$
H=\operatorname{Hess}_{\mathbb R^n}(e^r)
=
e^r\left(u\otimes u+\frac1rP\right). \tag{6}
$$

The eigenvalues are $e^r$ in the radial direction and $e^r/r$ on $u^\perp$, so $H$ is positive definite on $U$. The inverse is

$$
H^{-1}=e^{-r}\left(u\otimes u+rP\right),
$$

hence

$$
q=H^{-1}p=u,
\qquad
p^TH^{-1}p=e^r=F.
$$

So assumption (1) is satisfied.

Now compute the obstruction (5). The vector $q=u$ is the radial unit vector, so

$$
q\cdot\nabla r=1,\qquad q\cdot\nabla u=0.
$$

Differentiating (6) in the $q$-direction gives

$$
H_{ij,k}q_k
=
e^r\left(u\otimes u+\frac1rP\right)
-\frac{e^r}{r^2}P
=
H-\frac{e^r}{r^2}P.
$$

Therefore (4) becomes

$$
\boxed{
B(E_i,E_j)=-\frac{1}{2r^2}P_{ij},\qquad
B(Y_i,Y_j)=+\frac{1}{2r^2}P_{ij},\qquad
B(E_i,Y_j)=0,
} \tag{7}
$$

where $B=\nabla^g\theta=-\nabla^g dr$.

Since $P_{ij}=\delta_{ij}-u_i u_j$ and $n\ge2$, the projector $P$ is nonzero at every point. Equation (7) immediately gives pluricanonicity:

$$
B(E_i,E_j)+B(JE_i,JE_j)
=
B(E_i,E_j)+B(Y_i,Y_j)=0,
$$

$$
B(E_i,Y_j)+B(JE_i,JY_j)
=
0-B(Y_i,E_j)=0,
$$

and likewise for $Y_i,Y_j$. By bilinearity,

$$
(\nabla_X\theta)(Y)+(\nabla_{JX}\theta)(JY)=0
$$

for all $X,Y$.

It is not Vaisman: choose a Euclidean unit vector $v\perp u$ (possible because $n\ge2$) and set $X=v^iE_i$. Then $P_{ij}v^iv^j=1$, and by (7)

$$
(\nabla_X\theta)(X)=B(X,X)=-\frac{1}{2r^2}\neq0.
$$

Thus $\nabla\theta\not\equiv0$.

The Lee form is

$$
\theta=-d\log F=-dr\neq0.
$$

Since $n\ge2$, wedging with the nondegenerate $2$-form $\omega_g$ is injective on $1$-forms, so this is the uniquely determined Lee form of $g$.

### 3. Summary

For every complex dimension $n\ge2$, on the noncompact complex manifold

$$
M=\{z\in\mathbb C^n:\operatorname{Re}z\neq0\}
$$

the metric

$$
g=e^{-r}\,h,\qquad r=|\operatorname{Re}z|,\qquad
\omega_h=i\partial\bar\partial(e^r),
$$

is LCK, pluricanonical, and not Vaisman. In real coordinates it is simply

$$
g=\frac12\left(u\otimes u+\frac1r(I-u\otimes u)\right)_{ij}
(dx_i\,dx_j+dy_i\,dy_j),
\qquad u=x/r.
$$

Explicitly,

$$
\nabla^g\theta
=
-\frac1{2r^2}P_{ij}\,dx_i\,dx_j
+\frac1{2r^2}P_{ij}\,dy_i\,dy_j,
\qquad P=I-u\otimes u,
$$

which has zero $(1,1)$-part but is nonzero. This proves the existence requested in the problem.

Finally, the metric is incomplete: along a radial path $x=tu_0$, $0<t\le1$, one has $g(\dot\gamma,\dot\gamma)=1/2$, so the path has finite length to the deleted set $x=0$. Therefore the complete-noncompact results of Moroianu–Moroianu do not apply, and the compact theorem cited above does not apply either.

## Source

Liviu Ornea and Misha Verbitsky, *Principles of Locally Conformally Kähler Geometry*, Progress in Mathematics **354**, Birkhäuser, **2024**, **Question 47.96**, as stated in **arXiv:2208.07188v6, p. 697**. This page defines the pluricanonical condition and asks for a noncompact, non-Vaisman example without imposing completeness.

[Question 47.96 (PDF, p. 697)](https://arxiv.org/pdf/2208.07188v6#page=697) · [arXiv:2208.07188v6](https://arxiv.org/abs/2208.07188v6)
