# HYM035 · A positive potential for a prescribed LCK form

*HY4*

## Problem

Let $(M,I,\omega,\theta)$ be a compact locally conformally Kähler manifold: $I$ is an integrable complex structure, $\omega$ is a positive real $(1,1)$-form, and its real Lee form $\theta$ satisfies

$$
d\theta=0,\qquad d\omega=\theta\wedge\omega.
$$

Define the twisted differential and its complex conjugate by

$$
d_\theta=d-\theta\wedge,\qquad d_\theta^c=I\,d_\theta\,I^{-1},
$$

with the complex-structure action on differential forms and the $d^c$ convention of the source.

Suppose that there exists a smooth real-valued function $\varphi$ on $M$ with

$$
\omega=d_\theta d_\theta^c\varphi.
$$

Must there exist a smooth function $\psi:M\to\mathbb R_{>0}$ such that

$$
\omega=d_\theta d_\theta^c\psi?
$$

Both $\omega$ and $\theta$ must remain fixed; replacing $\omega$ by a different LCK form does not answer the question.

For the action of $I$ on differential forms and the $d^c$ convention, use Liviu Ornea and Misha Verbitsky, *Principles of Locally Conformally Kähler Geometry*, arXiv:2208.07188v6, §12.3.4, pp. 171–172. The question is Question 47.10, p. 673, in the same version: https://arxiv.org/pdf/2208.07188v6.

## Solution

**Answer: No.** The following construction fixes both the LCK form and its Lee form and gives a negative answer to Ornea–Verbitsky, Question 47.10.

### 1. Conventions and two standard facts

Write $P_\theta=d_\theta d_\theta^c$. I use the convention of Ornea–Verbitsky, *Principles of Locally Conformally Kähler Geometry*, arXiv:2208.07188v6: $d_\theta=d-\theta\wedge$, $d_\theta^c=I d_\theta I^{-1}$. In particular, by their Proposition 12.25 and Remark 12.26 in §12.3.4, if $\pi:\widetilde M\to M$ and $d\nu=\pi^*\theta$, then, with $\Psi(\eta)=e^{-\nu}\pi^*\eta$,

$$
\Psi\bigl(P_\theta f\bigr)=dd^c\bigl(\Psi f\bigr).
\tag{1}
$$

Indeed $\Psi d_\theta=d\Psi$, and since $\Psi$ commutes with the $I$-action, also $\Psi d_\theta^c=d^c\Psi$.

Also, whenever $\theta$ is closed, $d_\theta^2=0$. Hence any form of the shape $\omega=P_\theta f$ satisfies

$$
d_\theta\omega=d_\theta^2(d_\theta^c f)=0,
$$

equivalently $d\omega=\theta\wedge\omega$. Thus, once we prove positivity, the LCK equation is automatic.

We shall use the following form of Hartogs’s extension theorem: if $\Omega\subset\mathbb C^n$ is open, $n>2$, $K\Subset\Omega$ is compact, and $\Omega\setminus K$ is connected, then every holomorphic function on $\Omega\setminus K$ extends holomorphically to $\Omega$. See J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter I, Theorem 3.28. We will apply it with $n=3$, $\Omega=\mathbb C^3$, $K=\{0\}$; the hypotheses are then immediate.

Finally, with the book’s $d^c$-convention, $dd^c$ is a non-zero constant multiple of $\partial\bar\partial$; consequently $dd^c u=0$ exactly says that $u$ is pluriharmonic. We will use this only through the elementary consequence that, on the simply connected domain $\mathbb C^3\setminus\{0\}$, a real pluriharmonic $u$ is $\operatorname{Re}F$ for a holomorphic $F$. For completeness: if $\partial\bar\partial u=0$, then $2\partial u$ is a closed holomorphic $1$-form; $\mathbb C^3\setminus\{0\}$ deformation retracts to $S^5$, hence has vanishing $H^1$, so $2\partial u=dF$ for a holomorphic $F$; then $u-\operatorname{Re}F$ is constant.

### 2. The example

Let

$$
X=\mathbb C^3\setminus\{0\},\qquad \gamma(z)=2z,\qquad M=X/\langle\gamma\rangle .
$$

Then $M\cong S^5\times S^1$ is compact, with the standard quotient complex structure. Put

$$
s=|z|^2,\qquad q=\operatorname{Re}(z_1^2),\qquad u=\frac q s,\qquad
\varphi([z])=1+2u(z).
$$

The function $u$ is smooth and $\gamma$-invariant, since $q(\gamma z)=4q(z)$ and $s(\gamma z)=4s(z)$; hence $\varphi$ is a smooth real function on $M$. It changes sign: at $p=[i,0,0]$,

$$
\varphi(p)=1+2\frac{\operatorname{Re}(i^2)}{1}=-1.
\tag{2}
$$

For a positive real number $a$, set on $M$

$$
\theta_a=-a\,d\log s .
$$

This is well defined because $d\log s$ is $\gamma$-invariant, and it is closed. Define

$$
\omega_a:=P_{\theta_a}\varphi=d_{\theta_a}d_{\theta_a}^c\varphi .
$$

For later use, note that $d\nu=\pi^*\theta_a$ for $\nu=-a\log s$, so $e^{-\nu}=s^a$. By (1),

$$
\pi^*\omega_a=s^{-a}dd^cF_a,\qquad
F_a:=s^a\varphi=s^a+2q\,s^{a-1}.
\tag{3}
$$

The right-hand side is $\gamma$-invariant, as it must be: $F_a(\gamma z)=2^{2a}F_a(z)$ and $s(\gamma z)^{-a}=2^{-2a}s(z)^{-a}$.

At $a=1$,

$$
F_1=s+2q.
$$

Since $q=\operatorname{Re}(z_1^2)$ is pluriharmonic, $dd^c q=0$, and therefore

$$
\pi^*\omega_1=s^{-1}dd^c s .
$$

This is the standard positive Hopf LCK form; equivalently, it is $P_{\theta_1}(1)$, which Ornea–Verbitsky identify in Example 12.29 with the positive Hopf metric having $\theta_1=-d\log s$. Hence $\omega_1$ is strictly positive.

Let $\mathcal A=\{z\in X:1\le |z|\le2\}$, a compact fundamental domain for the $\langle\gamma\rangle$-action. On $\mathcal A$, the family $a\mapsto F_a$ is continuous in the $C^2$-topology, and hence $a\mapsto \pi^*\omega_a$ is continuous in the $C^0$-topology of $(1,1)$-forms. Strict positivity is open in that topology. Since $\pi^*\omega_1$ is strictly positive on the compact set $\mathcal A$, there is $\rho>0$ such that $\pi^*\omega_a$ is strictly positive on $\mathcal A$, hence on all of $X$ by $\gamma$-invariance and hence $\omega_a$ is strictly positive on $M$, for every $|a-1|<\rho$.

Choose $0<\eta<\min(\rho,\tfrac12)$ and set

$$
a:=1+\frac{\eta}{2}.
$$

Then $a>0$, $\omega:=\omega_a$ is strictly positive, and

$$
2a=2+\eta\notin\mathbb Z.
\tag{4}
$$

Fix this $a$ and write $\theta=\theta_a$. Since $\omega=P_\theta\varphi$, the observation above gives $d\omega=\theta\wedge\omega$; thus $(M,I,\omega,\theta)$ is a compact LCK manifold, $\theta$ is closed, and $\omega=P_\theta\varphi$ with $\varphi$ real smooth.

It remains to show that no positive potential exists for this fixed pair $(\omega,\theta)$.

### 3. The kernel of $P_\theta$ is zero for this $a$

Let $h\in C^\infty(M,\mathbb R)$ satisfy $P_\theta h=0$. Put $H=\pi^*h$ and

$$
W=s^aH.
$$

By (1),

$$
dd^cW=0.
\tag{5}
$$

As explained above, $X=\mathbb C^3\setminus\{0\}$ is simply connected, so there is a holomorphic function $F\in\mathcal O(X)$ with $W=\operatorname{Re}F$.

Since $h$ is bounded on compact $M$, $H$ is bounded on $X$. Because $a>0$,

$$
W(z)=s(z)^aH(z)\longrightarrow 0\qquad(z\to0).
$$

By Hartogs’s extension theorem, $F$ extends holomorphically to $\mathbb C^3$; we keep the notation $F$. The limit of $W$ at $0$ gives $\operatorname{Re}F(0)=0$. Replacing $F$ by $F-i\operatorname{Im}F(0)$, we may assume $F(0)=0$ and still $W=\operatorname{Re}F$.

Now $H(\gamma z)=H(z)$, so

$$
W(\gamma z)=(4s(z))^aH(z)=2^{2a}W(z).
$$

Therefore the entire function

$$
G(z):=F(2z)-2^{2a}F(z)
$$

has real part zero. By the Cauchy–Riemann equations, $G$ is a purely imaginary constant; evaluating at $z=0$ gives $G(0)=0$, hence $G\equiv0$. Thus

$$
F(2z)=2^{2a}F(z)\qquad(z\in\mathbb C^3).
\tag{6}
$$

Expand $F$ in its Taylor series at $0$,

$$
F(z)=\sum_{\alpha\in\mathbb N^3}c_\alpha z^\alpha .
$$

Equation (6) gives, for every multi-index $\alpha$,

$$
\bigl(2^{|\alpha|}-2^{2a}\bigr)c_\alpha=0.
$$

Because $2a\notin\mathbb Z$ by (4), and $|\alpha|\in\mathbb Z_{\ge0}$, the factor $2^{|\alpha|}-2^{2a}$ never vanishes. Hence all $c_\alpha=0$, so $F\equiv0$. Therefore $W\equiv0$. Since $s^a>0$ on $X$, $H\equiv0$, and thus $h\equiv0$ on $M$.

Consequently $\ker P_\theta=\{0\}$.

### 4. No positive representative exists

Suppose there were $\psi\in C^\infty(M,\mathbb R_{>0})$ with

$$
\omega=P_\theta\psi.
$$

Then $h=\psi-\varphi$ satisfies $P_\theta h=0$. By the kernel computation, $h=0$, so $\psi=\varphi$. But $\varphi(p)=-1$ by (2), contradicting $\psi>0$.

Hence the implication in the problem is false.

### 5. Relation to the literature

The positivity theorem of Ornea–Verbitsky (Theorem 19.17 in the cited book; also Ornea–Verbitsky, *Positivity of LCK potential*, arXiv:1705.08477) produces a positive automorphic potential for a new LCK metric, in general by changing $\omega$. It therefore does not answer the fixed-$(\omega,\theta)$ question. The example above fixes both $\theta$ and $\omega$ and shows that existence of a real $d_\theta d_\theta^c$-potential does not force the affine fibre of potentials to meet the positive cone.

## Source

Liviu Ornea and Misha Verbitsky, *Principles of Locally Conformally Kähler Geometry*, Progress in Mathematics **354**, Birkhäuser, **2024**, **Question 47.10**, as stated in **arXiv:2208.07188v6, p. 673**. The twisted operators are defined in §12.3.4, pp. 171–172. Page numbers refer to this arXiv version.

[Question 47.10 (PDF, p. 673)](https://arxiv.org/pdf/2208.07188v6#page=673) · [arXiv:2208.07188v6](https://arxiv.org/abs/2208.07188v6)
