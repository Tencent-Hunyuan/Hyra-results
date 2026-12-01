# Verified proof

[Back to knowledge](../../KNOWLEDGE.md#fact-b5feb5ab320e7c8a)

<!-- hyra:body -->
We prove the displayed counterexample statement. The proof is a high-dimensional radial soft wall, with the wall slope $s$ chosen of order $d=\dim(x)$, so the passive side arms have positive limiting mass while the active wall tail has mass $O(1/d)$.

First define a smooth convex wall. Let $\rho(t)=e^{-1/t}$ for $t>0$ and $\rho(t)=0$ for $t\le0$, and let

$$
\theta(t)=\frac{\rho(t)}{\rho(t)+\rho(1-t)}.
$$

Then $\theta\in C^\infty(\mathbb R)$, $0\le\theta\le1$, $\theta$ is nondecreasing, $\theta=0$ on $(-\infty,0]$, $\theta=1$ on $[1,\infty)$, and $\theta(t)+\theta(1-t)=1$ on $(0,1)$. Hence

$$
\alpha:=\int_0^1\theta(t)\,dt=\frac12.
$$

Let $G(u)=\int_0^u\theta(t)\,dt$. For $s>0$, put $\Delta_s=1/(\alpha s)=2/s$ and define

$$
\psi_s(u)=
\begin{cases}
0,&u\le0,\\
\alpha^{-1}G(u/\Delta_s),&0<u<\Delta_s,\\
1+s(u-\Delta_s),&u\ge\Delta_s.
\end{cases}
$$

Then $\psi_s\in C^\infty(\mathbb R)$, $\psi_s$ is convex, $\psi_s\ge0$, $\psi_s'(u)=s\theta(u/\Delta_s)$ on the transition interval, $0\le\psi_s'\le s$, $\psi_s'(u)=0$ for $u\le0$, and $\psi_s'(u)=s$ for $u\ge\Delta_s$. In particular

$$
\psi_s'(\Delta_s/2)=s/2,
$$

and, since $\Delta_s=2/s$,

$$
J_s:=\int_0^\infty e^{-\psi_s(u)}\,du
\le \Delta_s+\int_{\Delta_s}^\infty e^{-1-s(u-\Delta_s)}\,du
< \frac{3}{s}.
\tag{1}
$$

Fix $0<\delta<1/2$ and $K>0$. We shall choose a large integer $d$; once $d$ is fixed set $n=d+1$ and $s=2d$, so $\Delta_s=1/d$. For $x\in\mathbb R^d$ and $y\in\mathbb R$, write $Z=|x|^2$ and define the unnormalized potential

$$
W(x,y)=\frac{|x|^2+y^2}{2}+\psi_s\bigl(|y|-1-\frac{|x|^2}{2s}\bigr)
=\frac{|x|^2+y^2}{2}+\psi_s\bigl(|y|-1-\frac{Z}{4d}\bigr).
\tag{2}
$$

Near $y=0$ the argument of $\psi_s$ is at most $-1$, so the absolute value causes no lack of smoothness. Away from $y=0$, smoothness follows from smoothness of $\psi_s$. We check convexity. On $y>0$, let $u=y-1-|x|^2/(2s)$, $\lambda=\psi_s'(u)$, and $\mu=\psi_s''(u)$. For a tangent vector $(v,r)\in\mathbb R^d\times\mathbb R$,

$$
D^2W[(v,r),(v,r)]
= |v|^2+r^2+\mu(r-\frac{x\cdot v}{s})^2-\frac{\lambda}{s}|v|^2
= \bigl(1-\frac{\lambda}{s}\bigr)|v|^2+r^2+\mu(r-\frac{x\cdot v}{s})^2.
$$

Indeed $C=1/(2s)$ gives $\nabla u=(-2Cx,1)=(-x/s,1)$ and $D^2u=\operatorname{diag}(-1/s\,I_d,0)$. Since $0\le\lambda\le s$ and $\mu\ge0$, this quadratic form is nonnegative. On $y<0$, the same formula holds with $r+x\cdot v/s$ in the square. Hence $W$ is convex. It is also even, and $e^{-W}\le e^{-(|x|^2+y^2)/2}$, so all moments are finite.

Let $Z_d=\int_{\mathbb R^{d+1}}e^{-W}$, let $\nu_d$ be the probability measure with density $Z_d^{-1}e^{-W}$, and let $Z_x=(2\pi)^{d/2}$. Write $\mathbb E$ for expectation with respect to the standard Gaussian density $Z_x^{-1}e^{-|x|^2/2}\,dx$, so $\mathbb E Z=d$ and $\mathbb E Z^2=d^2+2d\le2d^2$ when $d\ge2$.

For a fixed $x$, put $g=1+Z/(4d)$ and

$$
L(x):=\int_{\mathbb R}e^{-y^2/2-\psi_s(|y|-1-Z/(4d))}\,dy.
$$

Using $s=2d$ and symmetry in $y$,

$$
L(x)=2\int_0^g e^{-y^2/2}\,dy+2\int_0^\infty e^{-(g+u)^2/2-\psi_s(u)}\,du
\le 2g+2J_s
\le 2+\frac{Z}{2d}+\frac{3}{d},
\tag{3}
$$

by (1). Also, because $|y|\le1$ lies in the flat region for every $x$,

$$
Z_d\ge Z_x I_1,\qquad I_1:=\int_{-1}^1e^{-t^2/2}\,dt.
$$

Since $I_1\ge2e^{-1/2}>1$, we have $Z_d\ge Z_x$. From (3),

$$
Z_d\le Z_x\mathbb E\left(2+\frac{Z}{2d}+\frac{3}{d}\right)
=Z_x\left(\frac52+\frac{3}{d}\right)\le3Z_x
\tag{4}
$$

for $d\ge6$.

By the separate $O(d)$-symmetry in $x$ and evenness in $y$, the covariance matrix of $\nu_d$ is $\operatorname{diag}(\sigma_x^2I_d,\sigma_y^2)$. Define

$$
I_2:=\int_{\mathbb R}t^2e^{-t^2/2}\,dt,\quad
I_y:=\int_{-1}^1t^2e^{-t^2/2}\,dt,\quad
m:=\frac{I_y}{3},\quad
S:=\frac{2I_2}{I_1}.
$$

For the $y$-variance, the flat central strip gives $N_y\ge Z_xI_y$, and (4) gives

$$
\sigma_y^2=\frac{N_y}{Z_d}\ge\frac{I_y}{3}=m>0.
\tag{5}
$$

Also, for each fixed $x$, the $y^2$-mass is at most $2I_2$: the flat part contributes at most $I_2$, and the two tails contribute at most $2\int_g^\infty y^2e^{-y^2/2}\,dy\le I_2$. Hence, using $Z_d\ge Z_xI_1$,

$$
\sigma_y^2\le S.
\tag{6}
$$

For the $x$-covariance, using $\sigma_x^2=d^{-1}\mathbb E_{\nu_d}|x|^2$ and (3),

$$
\sigma_x^2
\le\frac1d\,Z_x\mathbb E\left[Z\left(2+\frac{Z}{2d}+\frac{3}{d}\right)\right]\Big/ Z_d
\le \frac52+\frac4d\le3
\tag{7}
$$

for $d\ge8$.

Let

$$
D=\operatorname{diag}(\sigma_x^{-1}I_d,\sigma_y^{-1}),
$$

and let $\mu$ be the push-forward of $\nu_d$ by $w\mapsto q=Dw$. Then $\mu\in\mathcal P_n^\infty$. For a Borel set $E$ in $q$-space write $\widetilde E=D^{-1}E$. For $w=(x,y)$, the chain rule gives

$$
\nabla V(Dw)=(\sigma_x\nabla_xW(w),\sigma_y\partial_yW(w)).
\tag{8}
$$

Thus

$$
\widetilde B_\rho:=\{w:\|(\sigma_x\nabla_xW(w),\sigma_y\partial_yW(w))\|_2\le\rho\}
$$

satisfies $\mu(B_\rho)=\nu_d(\widetilde B_\rho)$.

We now choose $d$. Set

$$
T:=\sqrt{\frac{64d}{\delta}},
$$

and enlarge $d$ so that $d\ge64/\delta$, $d\ge64$, and

$$
\sqrt m\,d>
K\left(8\sqrt{\frac{3d}{\delta}}+\sqrt S\left(1+\frac{16}{\delta}\right)\right).
\tag{9}
$$

This is possible because the right side grows like a fixed multiple of $\sqrt d$ plus a constant, while the left side grows linearly. Define

$$
R:=\sigma_xT+\sigma_y\left(1+\frac{T^2}{4d}\right)
=\sigma_xT+\sigma_y\left(1+\frac{16}{\delta}\right).
\tag{10}
$$

By (6), (7), and $T=8\sqrt{d/\delta}$,

$$
R\le8\sqrt{\frac{3d}{\delta}}+\sqrt S\left(1+\frac{16}{\delta}\right).
\tag{11}
$$

Combining (5), (9), and (11) gives

$$
\sigma_y\,d\ge\sqrt m\,d>KR.
\tag{12}
$$

We first verify that $B_R$ has mass at least $1-\delta$. If $|x|\le T$ and

$$
|y|\le1+\frac{|x|^2}{4d},
$$

then the wall term in (2) is flat, so $\nabla W(x,y)=(x,y)$, and (8) plus the definition of $R$ gives $\|\nabla V(D(x,y))\|\le R$. Therefore

$$
\widetilde B_R^c\subset\{|x|>T\}\cup\left\{|x|\le T,\ |y|>1+\frac{|x|^2}{4d}\right\}.
\tag{13}
$$

For the first set, (3) and $Z_d\ge Z_x$ give

$$
\nu_d(|x|>T)
\le\mathbb E\left[\left(2+\frac{Z}{2d}+\frac{3}{d}\right)\mathbf1_{\{Z>T^2\}}\right].
$$

Since $T^2=64d/\delta$, $\mathbb E Z^2\le2d^2$, and $d\ge64/\delta$, Markov's inequality and $Z\mathbf1_{\{Z>T^2\}}\le Z^2/T^2$ yield

$$
\begin{aligned}
\nu_d(|x|>T)
&\le 2\frac{\mathbb E Z^2}{T^4}
+\frac{1}{2d}\frac{\mathbb E Z^2}{T^2}
+\frac{3}{d}\\
&\le \frac{4\delta^2}{4096}+\frac{\delta}{64}+\frac{3\delta}{64}
<\frac{\delta}{8}.
\end{aligned}
\tag{14}
$$

For the second set in (13), using symmetry in $y$, definition of $J_s$, $s=2d$, and $Z_d\ge Z_x$,

$$
\nu_d\left(|x|\le T,\ |y|>1+\frac{|x|^2}{4d}\right)
\le Z_d^{-1}Z_x\,2J_s
\le\frac{3}{d}
\le\frac{3\delta}{64}
<\frac{\delta}{8}.
\tag{15}
$$

Equations (13), (14), and (15) give $\mu(B_R^c)=\nu_d(\widetilde B_R^c)<\delta/4$, so $\mu(B_R)>1-\delta$.

It remains to prove the quantitative defect. Let

$$
E:=\{x\in\mathbb R^d:\ d/2\le Z\le2d\}.
$$

For $d\ge64$, Chebyshev's inequality and Cauchy--Schwarz give

$$
\mathbb E[Z\mathbf1_{Z<d/2}]\le\frac d2\Pr(Z<d/2)\le4,
$$


$$
\mathbb E[Z\mathbf1_{Z>2d}]
\le(\mathbb E Z^2)^{1/2}\Pr(Z>2d)^{1/2}
\le(2d^2)^{1/2}(2/d)^{1/2}=2\sqrt d,
$$

so

$$
\int_E Z e^{-|x|^2/2}\,dx
=Z_x\mathbb E[Z\mathbf1_E]
\ge Z_x\left(d-4-2\sqrt d\right)
\ge\frac d2Z_x.
\tag{16}
$$

Let $u_0=1/(2d)=\Delta_s/2$. Define the two symmetric side regions

$$
G^+:=\left\{(x,y):x\in E,\ 1+u_0<y<1+\frac{Z}{4d}\right\},
$$


$$
G^-:=\left\{(x,y):x\in E,\ -1-\frac{Z}{4d}<y<-1-u_0\right\}.
$$

For $x\in E$, $Z/(4d)\le1/2$, so every $y$ occurring in $G^\pm$ satisfies $|y|\le3/2$, and every such point has wall argument $<0$; hence $\nabla W(x,y)=(x,y)$. Also $Z\le2d<T^2$, so $G:=G^+\cup G^-\subset\widetilde B_R$. Moreover, for $x\in E$ and $d\ge64$,

$$
\frac{Z}{4d}-u_0=\frac{Z-2}{4d}\ge\frac{Z}{8d}.
$$

Since $e^{-y^2/2}\ge e^{-9/8}$ on $|y|\le3/2$, using (16) gives the unnormalized side mass estimate

$$
\begin{aligned}
\int_G e^{-W}
&=2\int_E e^{-Z/2}\left(\int_{1+u_0}^{1+Z/(4d)}e^{-y^2/2}\,dy\right)dx\\
&\ge 2e^{-9/8}\int_E e^{-Z/2}\frac{Z}{8d}\,dx
\ge \frac{e^{-9/8}}{8}Z_x.
\end{aligned}
\tag{17}
$$

Now consider any symmetric convex Borel $A\subset B_{KR}$ in $q$-space and put $\widetilde A=D^{-1}A$. Then $\widetilde A$ is symmetric convex and $\widetilde A\subset\widetilde B_{KR}$. We claim that for each horizontal section of $G$ at least half of its Gaussian $x$-mass is outside $\widetilde A$. Fix $y$ with $G_y:=\{x:(x,y)\in G\}$ nonempty. Then $|y|\ge1+u_0$ and $|y|\le3/2$. At $w=(0,y)$, the wall argument is $|y|-1\ge u_0=\Delta_s/2$, so $\psi_s'(|y|-1)\ge s/2=d$. If $y>0$, then $\partial_yW(0,y)=y+\psi_s'(y-1)$; if $y<0$, then $\partial_yW(0,y)=y-\psi_s'(|y|-1)$. In both cases (8) and (12) give

$$
\|(\sigma_x\nabla_xW(0,y),\sigma_y\partial_yW(0,y))\|
\ge\sigma_y d>KR.
$$

Thus $(0,y)\notin\widetilde B_{KR}$.

The section $G_y$ is invariant under $x\mapsto -x$. Let $S_y:=\{x\in G_y:(x,y)\in\widetilde A\}$. If both $x$ and $-x$ belonged to $S_y$, convexity of $\widetilde A$ would imply $(0,y)\in\widetilde A\subset\widetilde B_{KR}$, a contradiction. Hence $S_y\cap(-S_y)=\varnothing$. Since $G_y=-G_y$ and the weight $e^{-|x|^2/2}$ is even,

$$
\int_{S_y}e^{-|x|^2/2}\,dx\le\frac12\int_{G_y}e^{-|x|^2/2}\,dx.
$$

Fubini therefore gives

$$
\int_{G\setminus\widetilde A}e^{-W}\ge\frac12\int_Ge^{-W}.
\tag{18}
$$

By (17), (18), and $Z_d\le3Z_x$,

$$
\nu_d(G\setminus\widetilde A)
\ge\frac12\cdot\frac{e^{-9/8}Z_x/8}{3Z_x}
=\frac{e^{-9/8}}{48}=\kappa.
\tag{19}
$$

Since $G\subset\widetilde B_R$,

$$
\begin{aligned}
\mu(A)
&=\nu_d(\widetilde A)
\le\nu_d(\widetilde A\cap\widetilde B_R)+\nu_d(\widetilde B_R^c)\\
&\le\nu_d(\widetilde B_R)-\nu_d(G\setminus\widetilde A)+\nu_d(\widetilde B_R^c)\\
&=1-\nu_d(G\setminus\widetilde A)
\le1-\kappa.
\end{aligned}
\tag{20}
$$

This holds for every symmetric convex Borel $A\subset B_{KR}$, while $\mu(B_R)>1-\delta$. The construction is valid for every $0<\delta<1/2$ and $K>0$ after choosing $d$ as above, which proves the counterexample assertion.

Finally, recall the assertion $Q(c)$ written in the statement and take $c_*=1-\kappa/2$. Suppose $Q(c_*)$ were true, with constants $\delta_*=\delta(c_*)>0$ and $K_*=K(c_*)\in(0,\infty)$. Choose $0<\delta<\min\{\delta_*,1/2\}$. Applying the construction with this $\delta$ and with $K=K_*$ gives $\mu(B_R)\ge1-\delta>1-\delta_*$. Then $Q(c_*)$ would produce a symmetric convex Borel set $A\subset B_{K_*R}$ with $\mu(A)\ge c_*$, contradicting (20), which applies to this same $K=K_*$. Hence $Q(c_*)$ is false.

<!-- hyra:end-body -->
