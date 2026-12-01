# HYM087 · Uniqueness of a positive bounded solution outside two balls

*HY4*

## Problem

Let $d\ge2$, $r_1,r_2>0$, and $a_1,a_2\in\mathbb R^d$ satisfy $|a_1-a_2|>r_1+r_2$. Define the exterior domain

$$
\Omega=\mathbb R^d\setminus
\left(\overline{B_{r_1}(a_1)}\cup\overline{B_{r_2}(a_2)}\right).
$$

Let $f:[0,\infty)\to\mathbb R$ be of class $C^{1,\gamma}$ for some $\gamma\in(0,1]$, and assume

$$
f(0)=f(1)=0,\qquad f>0\text{ on }(0,1),\qquad
f'(0)>0,\qquad f'(1)<0,\qquad f<0\text{ on }(1,\infty).
$$

Does the problem

$$
\begin{cases}
-\Delta u=f(u)&\text{in }\Omega,\\
u=0&\text{on }\partial\Omega
\end{cases}
$$

admit a unique positive bounded solution, meaning $u>0$ in $\Omega$ and $\sup_\Omega u<\infty$? Does the answer depend on the radii of the balls or their separation?

No additional boundary condition at infinity is imposed. The question concerns all strictly disjoint pairs of balls, not only sufficiently separated ones.

## Solution

### Answer

Under the stated hypotheses alone the answer is **no**: uniqueness is false in general. More precisely, for every $d\ge2$ there are an admissible $C^{1,\gamma}$ reaction $f$ and two strictly disjoint balls for which the exterior Dirichlet problem has at least two distinct positive bounded classical solutions. No condition at infinity is imposed; indeed, for these data every positive bounded solution automatically satisfies $0<u<1$ and $u(x)\to1$ as $|x|\to\infty$.

The answer also depends on the geometry. Berestycki and Graham prove that, for a fixed positive reaction and a fixed smooth exterior domain $\Omega$, sufficiently large dilations $\kappa\Omega$ have a unique positive bounded solution. Applying this to the nonunique two-ball domain constructed below shows that the same reaction has a unique positive bounded solution after the two balls are enlarged and moved apart homothetically. Thus uniqueness is not determined only by the sign/profile assumptions on $f$; it depends on the radii and positions of the balls.

I first record the relevant published result and then give a self-contained counterexample.

---

### 1. Published facts used

Let

$$
\text{(P)}\qquad f\in C^{1,\gamma},\quad f(0)=f(1)=0,\quad
f>0\ \text{on }(0,1),\quad f<0\ \text{on }(1,\infty),\quad
f'(0)>0,\quad f'(1)<0 .
$$

Berestycki and Graham, *A Stable-Compact Method for Qualitative Properties of Semilinear Elliptic Equations*, Arch. Ration. Mech. Anal. **250** (2026), art. 21, DOI [10.1007/s00205-026-02168-6](https://doi.org/10.1007/s00205-026-02168-6), use exactly these assumptions and call such $f$ a positive reaction.

Two of their results will be used.

1. **Automatic range and behavior at infinity.** If $\Omega$ is a uniformly smooth exterior domain (in particular the complement of finitely many disjoint balls) and $u$ is a positive bounded solution, then $0<u\le1$. Moreover, their Lemma 2.7 states that for every $s\in(0,1)$ there is $R(f,s)$ such that

   $$
   u(x)\ge s\qquad\text{whenever }\operatorname{dist}(x,\Omega^c)\ge R(f,s).
   $$

   Since $\Omega^c$ is compact, $\operatorname{dist}(x,\Omega^c)\to\infty$ as $|x|\to\infty$, so

   $$
   u(x)\to1\quad\text{as }|x|\to\infty .
   $$

   Thus the absence of a boundary condition at infinity is not a loophole: it is automatic in this class.

2. **Uniqueness after dilation.** Their Theorem 1.2 says: for fixed $f$ satisfying (P) and fixed uniformly smooth domain $\Omega$, there exists $\underline\kappa(f,\Omega)>0$ such that $\kappa\Omega$ admits exactly one positive bounded solution for every $\kappa\ge\underline\kappa$.

The hypotheses of both results are satisfied by every domain appearing below: complements of finitely many spheres in $\mathbb R^d$ are connected, uniformly $C^\infty$, and have compact complement.

We also use only standard elliptic theory: the weak and strong maximum principles, interior $W^{2,p}$ estimates, Sobolev embedding, and interior Schauder estimates, as in D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, 2nd ed., Springer, 1983, Chapters 3, 6, and 9. These apply whenever invoked because the coefficients are those of the Laplacian, the boundary portions and exhausted domains are Lipschitz/smooth, and all functions involved are uniformly bounded in $L^\infty$.

---

### 2. The nonlinearity

Fix

$$
\theta:=\frac14,\qquad h:=\frac{13}{50},\qquad \varepsilon:=\frac1{100},
$$

and let $H(t)=3t^2-2t^3$ for $0\le t\le1$. Define $g:[0,1]\to[0,1]$ by

$$
g(s)=
\begin{cases}
0,&0\le s\le\theta,\\[2mm]
H(100s-25),&\theta<s<h,\\[2mm]
1,&h\le s\le \frac34,\\[2mm]
H(4(1-s)),&\frac34<s\le1.
\end{cases}
$$

Now set

$$
f(s)=
\begin{cases}
g(s)+\varepsilon s(1-s),&0\le s\le1,\\[2mm]
-\varepsilon\bigl(1-e^{-(s-1)}\bigr),&s>1.
\end{cases}
$$

Because $H(0)=H'(0)=H'(1)=0$, $H(1)=1$, this $f$ is $C^{1,\gamma}$ on $[0,\infty)$ for every $\gamma\in(0,1]$. Moreover

$$
f(0)=f(1)=0,\qquad f>0\text{ on }(0,1),\qquad f<0\text{ on }(1,\infty),
$$

$$
f'(0)=\varepsilon>0,\qquad f'(1)=-\varepsilon<0.
$$

We shall also use the odd extension $\tilde f(s):=-f(-s)$ for $s<0$. Then $\tilde f\in C^{1,\gamma}(\mathbb R)$, $|\tilde f|\le2$, and its primitive

$$
F(s):=\int_0^s \tilde f(t)\,dt
$$

is even and globally Lipschitz. On $[0,1]$ we keep writing $F(s)=\int_0^s f(t)\,dt$, and we have

$$
0\le F(s)\le (s-\theta)_+ + \frac{\varepsilon}{2}s^2,\qquad 0\le s\le1.
\tag{2.1}
$$

Indeed, for $s\le\theta$, $F(s)=\varepsilon(s^2/2-s^3/3)\le\varepsilon s^2/2$; for $s>\theta$, $g\le1$ and the same estimate follows.

---

### 3. A one-dimensional coercivity estimate

We need the following elementary inequality.

#### Lemma 3.1

Let $\theta,\mu,\ell>0$ satisfy

$$
\mu \ell^2\le \frac{16\theta}{3}.
\tag{3.1}
$$

Then for every nonnegative $v\in H_0^1(-\ell,\ell)$,

$$
\int_{-\ell}^{\ell}\left(\frac12 |v'|^2-\mu (v-\theta)_+\right)dx\ge0.
\tag{3.2}
$$

**Proof.** Let $E=\{v>\theta\}$. If $E=\varnothing$, (3.2) is trivial. Otherwise write $E$ as a countable union of disjoint open intervals $I_i=(a_i,b_i)$, and set $m:=|E|$. On one such interval let $z=v-\theta$. Then $z\in H_0^1(I_i)$, $z\ge0$. Put $p(x)=\frac{\mu}{2}(x-a_i)(b_i-x)$, so $-p''=\mu$ and $p=0$ on $\partial I_i$. Since $\int z'p'=\mu\int z$,

$$
\int_{I_i}\left(\frac12|z'|^2-\mu z\right)
=
\frac12\int_{I_i}|z'-p'|^2-\frac12\int_{I_i}|p'|^2
\ge -\frac{\mu^2|I_i|^3}{24}.
$$

Summing over $I_i$ gives at least $-\mu^2m^3/24$.

Let $\alpha=\inf E$, $\beta=\sup E$. On the two outer intervals $(-\ell,\alpha)$ and $(\beta,\ell)$, $v$ goes from $0$ to $\theta$ and from $\theta$ to $0$. If their lengths are $L_-$ and $L_+$, Cauchy--Schwarz gives

$$
\frac12\int_{(-\ell,\alpha)\cup(\beta,\ell)} |v'|^2
\ge
\frac{\theta^2}{2}\left(\frac1{L_-}+\frac1{L_+}\right)
\ge
\frac{2\theta^2}{L_-+L_+}
\ge
\frac{2\theta^2}{2\ell-m}.
$$

The remaining parts of the complement of $E$ contribute nonnegative gradient energy and zero $(v-\theta)_+$. Hence the left side of (3.2) is at least

$$
\frac{2\theta^2}{2\ell-m}-\frac{\mu^2m^3}{24}.
$$

The maximum of $m^3(2\ell-m)$ on $0\le m\le2\ell$ is $27\ell^4/16$. Thus the last expression is nonnegative whenever

$$
2\theta^2\ge \frac{\mu^2}{24}\cdot \frac{27\ell^4}{16},
$$

which is exactly (3.1). $\square$

#### Corollary 3.2

Let

$$
\ell_1:=\frac98.
$$

For the above $f$, if $0<\ell\le\ell_1$ and $v\in H_0^1(-\ell,\ell)$ satisfies $0\le v\le1$, then

$$
\int_{-\ell}^{\ell}\left(\frac12|v'|^2-F(v)\right)dx
\ge
\frac1{40}\int_{-\ell}^{\ell}v^2dx.
\tag{3.3}
$$

**Proof.** Apply Lemma 3.1 with $\theta=1/4$ and $\mu=26/25$. Hypothesis (3.1) holds because

$$
\mu\ell_1^2=\frac{26}{25}\cdot\frac{81}{64}=\frac{1053}{800}<\frac43=\frac{16\theta}{3}.
$$

Let $A=\frac12\int |v'|^2$ and $B=\int(v-\theta)_+$. Lemma 3.1 gives $A-\mu B\ge0$, hence $A-B\ge(1-1/\mu)A=A/26$. Using (2.1) and $\varepsilon=1/100$,

$$
\int\left(\frac12|v'|^2-F(v)\right)
\ge
\frac1{26}A-\frac{\varepsilon}{2}\int v^2
=
\frac1{52}\int |v'|^2-\frac1{200}\int v^2.
$$

Since $v\in H_0^1(-\ell,\ell)$,

$$
\int |v'|^2\ge \left(\frac{\pi}{2\ell}\right)^2\int v^2
\ge \frac{16}{9}\int v^2
$$

because $\ell\le9/8$ and $\pi^2>9$. Therefore

$$
\int\left(\frac12|v'|^2-F(v)\right)
\ge
\left(\frac1{52}\cdot\frac{16}{9}-\frac1{200}\right)\int v^2
=
\left(\frac4{117}-\frac1{200}\right)\int v^2
\ge
\frac1{40}\int v^2 .
$$

$\square$

---

### 4. Geometry and a strip subsolution

Write points of $\mathbb R^d$ as $(x,y)$, with $x\in\mathbb R$ and $y\in\mathbb R^{m}$, $m=d-1$. Let $\omega_m=|B_1(0)\subset\mathbb R^m|$.

Set

$$
\ell_0:=\frac{11}{10},\qquad
q:=\frac{11+\sqrt{17}}{20},\qquad
A:=\frac{13}{50}+\frac{q^2}{2}.
$$

Then $q(\ell_0-q)=13/50=h$, $q>3/4$, and $A<3/4$. Define an even function $w:\mathbb R\to[0,\infty)$ by

$$
w(x)=
\begin{cases}
A-\frac{x^2}{2},& |x|\le q,\\[2mm]
q(\ell_0-|x|),& q<|x|<\ell_0,\\[2mm]
0,& |x|\ge\ell_0.
\end{cases}
\tag{4.1}
$$

This function is continuous and piecewise $C^1$, with one-sided derivative jumps at $\pm\ell_0$. On $|x|<q$, $h\le w\le A<3/4$, so $-w''=1\le f(w)$. On $q<|x|<\ell_0$, $-w''=0\le f(w)$. At $x=\pm\ell_0$, $w'$ jumps upward by $q$, so $-w''$ contains a negative Dirac mass there. Hence

$$
-\Delta_{(x,y)}w(x)\le f(w(x))
\quad\text{in }\mathcal D'(\mathbb R^d).
\tag{4.2}
$$

Also

$$
I_w:=\int_{-\ell_0}^{\ell_0} w(x)^2dx>\frac18,
\tag{4.3}
$$

because for $|x|\le1/4$, $w(x)\ge A-1/32>1/2$.

Choose an integer $T\ge3$ so large that

$$
I_w\,\omega_m T^m
>
40\Bigl(8V_E^*(T)+V_C^*(T)\Bigr),
\tag{4.4}
$$

where

$$
V_E^*(T):=2\ell_1\omega_m\bigl((T+1)^m-(T-2)^m\bigr),
\quad
V_C^*(T):=2\ell_1\omega_m\bigl(T^m-(T-1)^m\bigr).
$$

This is possible because the right side is $O(T^{m-1})$ while the left side is $O(T^m)$.

Now set

$$
R:=40(T+2)^2,\qquad
a_\pm:=(\pm(R+\ell_0),0,\dots,0),
$$

and

$$
\Omega:=\mathbb R^d\setminus
\left(\overline{B_R(a_+)}\cup\overline{B_R(a_-)}\right).
$$

The balls are strictly disjoint, with gap $2\ell_0=11/5$. For $|y|<R$, the gap between them is

$$
\{(x,y): |x|<k(y)\},\qquad
k(y):=\ell_0+R-\sqrt{R^2-|y|^2}.
$$

Since

$$
k(y)=\ell_0+\frac{|y|^2}{R+\sqrt{R^2-|y|^2}},
$$

we have, for $|y|\le T+2$,

$$
\ell_0\le k(y)\le \ell_0+\frac{(T+2)^2}{R}
=\ell_0+\frac1{40}
=\ell_1.
\tag{4.5}
$$

Define the long gap region

$$
D:=\{(x,y): |y|<T,\ |x|<k(y)\}.
$$

For $|y|<T$, the interval $(-\ell_0,\ell_0)\subset(-k(y),k(y))$; hence the function $W(x,y):=w(x)$ is a subsolution for the problem on $\Omega$, and on physical boundary points $|x|\ge\ell_0$, so $W=0$ on $\partial\Omega$. Specifically, $W\in H^1_{\mathrm{loc}}(\mathbb R^d)\cap L^\infty$, $0\le W\le1$, and by (4.2),

$$
-\Delta W\le \tilde f(W)\quad\text{in }\mathcal D'(\Omega).
\tag{4.6}
$$

---

### 5. An exhaustion lemma

For $n>2R+\ell_0+2$, put $\Omega_n:=\Omega\cap B_n(0)$. Let

$$
b(z):=\min\{1,\operatorname{dist}(z,\Omega^c)\}.
$$

Then $b\in H^1(\Omega_n)\cap C^{0,1}$, $0\le b\le1$, $b=0$ on $\partial\Omega$, and $b=1$ on $\partial B_n(0)$.

We will use the following standard compactness result, whose short proof is included because it controls the boundary behavior on the full exterior domain.

#### Lemma 5.1

Let $u_n\in H^1(\Omega_n)$, $0\le u_n\le1$, solve

$$
-\Delta u_n=f(u_n)\quad\text{in }\Omega_n
$$

with trace $u_n=b$ on $\partial\Omega_n$. Then a subsequence converges in $C^2_{\mathrm{loc}}(\Omega)$ to a solution $u\in C^2(\Omega)$ with $0\le u\le1$, and $u$ extends continuously to $\partial\Omega$ with value $0$.

If $u\not\equiv0$, then $0<u<1$ in $\Omega$.

If, in addition, each $u_n$ satisfies

$$
\int_{\Omega_n}\left(|\nabla\varphi|^2-f'(u_n)\varphi^2\right)\ge0
\qquad\forall\,\varphi\in C_c^\infty(\Omega_n),
\tag{5.1}
$$

then the limit is not identically zero.

**Proof.** Since $0\le u_n\le1$ and $f$ is bounded on $[0,1]$, interior $W^{2,p}$ estimates, Sobolev embedding, and Schauder estimates give uniform $C^{2,\gamma}$ bounds on compact subsets of $\Omega$. A diagonal argument yields $C^2_{\mathrm{loc}}$ convergence to a solution $u$.

For boundary continuity, fix $\delta=1/2$. The annuli $R<|x-a_\pm|<R+\delta$ are contained in $\Omega$. Let $B_\pm$ be the radial function in such an annulus solving

$$
-\Delta B_\pm=2,\qquad B_\pm=0\text{ on }|x-a_\pm|=R,\qquad
B_\pm=1\text{ on }|x-a_\pm|=R+\delta .
$$

By the maximum principle $B_\pm\ge0$, and $B_\pm(x)\to0$ as $|x-a_\pm|\downarrow R$. Since $f(u_n)\le2$,

$$
-\Delta(B_\pm-u_n)=2-f(u_n)\ge0,
$$

and on the two boundary components $B_\pm-u_n\ge0$. Hence $0\le u_n\le B_\pm$ in the annulus. Passing to the limit gives $0\le u\le B_\pm$, and therefore $u(x)\to0$ at each boundary point.

If $u\not\equiv0$, then $u\ge0$ and $-\Delta u=f(u)\ge0$, so the strong minimum principle for superharmonic functions gives $u>0$. To prove $u<1$, let $z=1-u\ge0$ and choose $L\ge\sup_{[0,1]}|f'|$. Then

$$
\Delta z=f(u)\le Lz.
$$

On $\Omega\times(-\pi/(2\sqrt L),\pi/(2\sqrt L))$, the function

$$
Z(x,t):=z(x)\cos(\sqrt L\,t)
$$

is nonnegative and satisfies $\Delta_{x,t}Z\le0$. If $z$ had an interior zero, then $Z$ would have an interior zero; the strong minimum principle would force $Z\equiv0$, hence $u\equiv1$, contradicting the boundary value. Thus $z>0$.

Finally assume (5.1) and $u\equiv0$. Passing to the limit in (5.1) gives

$$
\int_\Omega |\nabla\varphi|^2\ge \varepsilon\int_\Omega\varphi^2
\qquad\forall\varphi\in C_c^\infty(\Omega).
$$

Choose a nonzero $\psi\in C_c^\infty(B_1(0))$. For large $S$, put $P_S=(0,4R+4S,0,\dots,0)$ and
$\varphi_S(x)=\psi((x-P_S)/S)$. Then $B_S(P_S)\subset\Omega$, and

$$
\frac{\int|\nabla\varphi_S|^2}{\int\varphi_S^2}
=
S^{-2}\frac{\int|\nabla\psi|^2}{\int\psi^2}\to0,
$$

contradicting the displayed inequality. $\square$

---

### 6. The large-gap solution

We construct a positive solution $U$ satisfying a lower bound in the gap.

Let $K\ge1+\sup_{[0,1]}|f'|$, so $s\mapsto f(s)+Ks$ is nondecreasing on $[0,1]$. On each $\Omega_n$, set $v_0:=W$. Since $W\le b$ on $\partial\Omega_n$ and $W$ is a weak subsolution, while $1$ is a supersolution with $1\ge b$ on $\partial\Omega_n$, the standard monotone iteration

$$
(-\Delta+K)v_{j+1}=f(v_j)+Kv_j,\qquad v_{j+1}=b\text{ on }\partial\Omega_n,
$$

produces a sequence

$$
W=v_0\le v_1\le v_2\le\cdots\le1.
$$

Indeed, the comparison principle for the coercive linear operator $-\Delta+K$ gives $v_1\ge v_0$, and if $v_j\ge v_{j-1}$, then

$$
(-\Delta+K)(v_{j+1}-v_j)
=
\bigl(f(v_j)+Kv_j\bigr)-\bigl(f(v_{j-1})+Kv_{j-1}\bigr)\ge0,
$$

with zero boundary trace. Similarly $1-v_{j+1}\ge0$. Passing to the monotone limit gives $U_n\in H^1(\Omega_n)\cap[0,1]$ solving

$$
-\Delta U_n=f(U_n),\qquad U_n=b\text{ on }\partial\Omega_n,
\qquad W\le U_n\le1.
$$

By Lemma 5.1, a subsequence converges to a solution $U$ on $\Omega$ with $0\le U\le1$, continuous zero boundary data, and $U\ge W$. Since $W\not\equiv0$, $U\not\equiv0$, hence

$$
0<U<1\quad\text{in }\Omega.
$$

Moreover, for every $|y|<T$, $(-\ell_0,\ell_0)\subset(-k(y),k(y))$, so

$$
\int_D U^2\,dxdy
\ge
\int_{|y|<T}\int_{-\ell_0}^{\ell_0} w(x)^2\,dx\,dy
=
I_w\,\omega_m T^m.
\tag{6.1}
$$

---

### 7. The low-gap solution

We now construct a second solution $u$ with small $L^2$-mass in $D$.

On $\Omega_n$, minimize

$$
J_n(v):=\int_{\Omega_n}\left(\frac12|\nabla v|^2-F(v)\right)dz
$$

over $v\in b+H_0^1(\Omega_n)$, where $F$ uses the odd extension $\tilde f$.

Since $F\le F(1)<\infty$ and $F$ is globally Lipschitz, the direct method gives a minimizer. If $v$ is a minimizing competitor, then $T(v):=\min\{1,|v|\}$ has the same boundary trace, $|\nabla T(v)|\le|\nabla v|$, and $F(T(v))\ge F(v)$. Hence we may choose a minimizer $u_n$ with

$$
0\le u_n\le1.
$$

Thus $u_n$ solves

$$
-\Delta u_n=f(u_n)\quad\text{in }\Omega_n,
\qquad u_n=b\text{ on }\partial\Omega_n.
$$

Because $u_n$ is a global minimizer, its second variation is nonnegative:

$$
\int_{\Omega_n}\left(|\nabla\varphi|^2-f'(u_n)\varphi^2\right)\ge0
\qquad\forall\varphi\in C_c^\infty(\Omega_n).
\tag{7.1}
$$

#### 7.1 Energy bound in the gap

Let

$$
E_T:=\{(x,y): T-2<|y|<T+1,\ |x|<k(|y|)\},
$$

$$
C_T:=\{(x,y): T-1<|y|<T,\ |x|<k(|y|)\}.
$$

By (4.5),

$$
|E_T|\le V_E^*(T),\qquad |C_T|\le V_C^*(T).
\tag{7.2}
$$

Choose a Lipschitz cutoff $\zeta=\zeta(|y|)$ such that

$$
\zeta=0\ \text{for }|y|\le T-1,\qquad
\zeta=1\ \text{for }|y|\ge T,\qquad
|\nabla\zeta|\le1.
$$

Replace $u_n$ inside $D$ by $\zeta u_n$, leaving it unchanged outside $D$. This is an admissible variation: the difference vanishes on the horizontal cut $|y|=T$, and on the lateral boundary $|x|=k(|y|)$ one has $u_n=0$ in trace sense. Minimality gives

$$
J_D(u_n):=\int_D\left(\frac12|\nabla u_n|^2-F(u_n)\right)
\le
\int_D\left(\frac12|\nabla(\zeta u_n)|^2-F(\zeta u_n)\right).
$$

On $|y|\le T-1$, $\zeta=0$. On the collars $T-1<|y|<T$, since $F\ge0$ on $[0,1]$, $0\le u_n\le1$, and $|\nabla\zeta|\le1$,

$$
\frac12|\nabla(\zeta u_n)|^2-F(\zeta u_n)
\le |\nabla u_n|^2+1.
$$

Hence

$$
J_D(u_n)\le \int_{C_T}\left(|\nabla u_n|^2+1\right).
\tag{7.3}
$$

To estimate the gradient on $C_T$, choose $\chi=\chi(|y|)$ with

$$
\chi=0\ \text{for }|y|\le T-2,\quad
\chi=1\ \text{for }T-1\le |y|\le T,\quad
\chi=0\ \text{for }|y|\ge T+1,
$$

linear on the remaining annuli, so $|\nabla\chi|\le1$. Testing the equation with $\chi^2u_n$ supported in the gap gives

$$
\int \chi^2|\nabla u_n|^2
\le
2\int\chi^2 f(u_n)u_n
+
4\int u_n^2|\nabla\chi|^2.
$$

Since $0\le f(s)s\le2$ on $[0,1]$, $0\le u_n\le1$, and $|\nabla\chi|\le1$,

$$
\int \chi^2|\nabla u_n|^2
\le
4|E_T|+4|E_T|
=
8|E_T|
\le
8V_E^*(T).
$$

In particular,

$$
\int_{C_T}|\nabla u_n|^2\le8V_E^*(T).
$$

Combining with (7.3) and (7.2),

$$
J_D(u_n)\le 8V_E^*(T)+V_C^*(T).
\tag{7.4}
$$

#### 7.2 Section-wise lower bound

For almost every $y$ with $|y|<T$, Fubini and the zero trace of $u_n$ on the lateral boundary give

$$
u_n(\cdot,y)\in H_0^1(-k(y),k(y)),\qquad 0\le u_n(\cdot,y)\le1.
$$

By (4.5), $k(y)\le\ell_1$, so Corollary 3.2 applies:

$$
\int_{-k(y)}^{k(y)}
\left(\frac12 |\partial_x u_n|^2-F(u_n)\right)dx
\ge
\frac1{40}\int_{-k(y)}^{k(y)}u_n^2dx.
$$

Integrating in $y$ and dropping the nonnegative $|\nabla_yu_n|^2/2$ term yields

$$
J_D(u_n)\ge \frac1{40}\int_D u_n^2.
\tag{7.5}
$$

From (7.4) and (7.5),

$$
\int_D u_n^2\le
40\Bigl(8V_E^*(T)+V_C^*(T)\Bigr).
\tag{7.6}
$$

By Lemma 5.1 and the stability inequality (7.1), a subsequence of $u_n$ converges to a solution $u$ on $\Omega$, the limit is not zero, and therefore

$$
0<u<1\quad\text{in }\Omega,
$$

with continuous zero boundary data. Since $D$ is bounded and $0\le u_n\le1$, dominated convergence in (7.6) gives

$$
\int_D u^2\le
40\Bigl(8V_E^*(T)+V_C^*(T)\Bigr).
\tag{7.7}
$$

---

### 8. Two distinct solutions and dependence on geometry

By the choice (4.4) of $T$,

$$
40\Bigl(8V_E^*(T)+V_C^*(T)\Bigr)
<
I_w\omega_m T^m.
$$

Using (6.1) and (7.7),

$$
\int_D u^2
<
\int_D U^2.
$$

Thus $u$ and $U$ are distinct positive bounded classical solutions. Both satisfy $u=U=0$ on $\partial\Omega$; neither has any prescribed condition at infinity. By the Berestycki--Graham lemma quoted in Section 1, both in fact satisfy $u(x),U(x)\to1$ as $|x|\to\infty$.

The nonlinearity $f$ and the pair of balls constructed above therefore satisfy all hypotheses of the problem, but the problem has at least two positive bounded solutions. Hence the answer to the proposed uniqueness question is negative.

Finally, apply Berestycki--Graham Theorem 1.2 to this same $f$ and this same nonunique domain $\Omega$. There is $\underline\kappa>0$ such that $\kappa\Omega$ has a unique positive bounded solution for every $\kappa\ge\underline\kappa$. The dilated domain is again the exterior of two strictly disjoint balls, with radii $\kappa R$ and centers $\kappa a_\pm$, thus with radii and separation multiplied by $\kappa$. Therefore the answer depends on the geometry: the same reaction gives nonuniqueness for one admissible pair of balls and uniqueness for suitable larger/homothetically separated pairs.

This completes the solution.

## Source

Henri Berestycki and Cole Graham, *A Stable-Compact Method for Qualitative Properties of Semilinear Elliptic Equations*, **Archive for Rational Mechanics and Analysis 250 (2026), Article 21**, **§8.5, “Specific Domains,” Open Question 7(ii)**, referring to Equation (1.1) and the standing assumptions on $f$.

The question is cited from the journal version, DOI **10.1007/s00205-026-02168-6**. The predecessor preprint is **arXiv:2309.16642**.

[Journal article and Open Question 7(ii)](https://link.springer.com/article/10.1007/s00205-026-02168-6) · [DOI](https://doi.org/10.1007/s00205-026-02168-6) · [Preprint record](https://arxiv.org/abs/2309.16642)
