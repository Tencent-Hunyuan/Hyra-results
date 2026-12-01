# Verified proof

[Back to knowledge](../../KNOWLEDGE.md#fact-9aacadf0ffd6fb5a)

<!-- hyra:body -->
All constants below may depend only on $\Lambda,\alpha$. Choose $0<\eta<\min\{1/320,(1-\Lambda)/2\}$, put

$$
s_*^2:=\frac{\Lambda+\eta}{1+\eta}<1,\qquad
c_\alpha^2:=\frac{\alpha}{1+\eta}.
$$

Let $C_0$ be an absolute constant such that

$$
0\le 1-\frac{\sin z}{z}\cos\delta\le C_0\delta^2
\qquad(0<z\le\delta<1).
$$

Choose $0<\delta_0<1/2$ so small that $\alpha\delta<\eta$, $c_\alpha\sqrt\delta\ge\delta^2$, and $4C_0\delta^2<1/8$ for $0<\delta<\delta_0$. Then for $0<\delta<\delta_0$ and

$$
c_\alpha\sqrt\delta\le x\le s_*,
\tag{Crange}
$$

one has

$$
(1+x)\sin\delta\cos(x^2\delta)\ge\delta.
\tag{C1}
$$

Indeed, in this range $0<x<1$, and $x\ge\delta^2$; using $\sin\delta\ge\delta(1-\delta^2/6)$, $\cos(x^2\delta)\ge\cos\delta\ge1-\delta^2/2$, gives

$$
(1+x)\sin\delta\cos(x^2\delta)
\ge
\delta(1+\delta^2)\left(1-\frac{\delta^2}{6}\right)\left(1-\frac{\delta^2}{2}\right)
\ge\delta
$$

for all sufficiently small $\delta$.

By the orthogonal reflection $(\chi,\psi)\mapsto(\sigma\chi,\tau\psi)$ and reflected controls, it is enough to treat the first quadrant. Also the time-reversal-and-swap map

$$
(\widetilde X,\widetilde Y)(s)=(Y(T-s),X(T-s)),\qquad
(\widetilde b_\chi,\widetilde b_\psi)(s)=(-b_\psi(T-s),-b_\chi(T-s)),
$$

is a duration-preserving bijection from passages $(\delta,u)\to(v,\delta)$ onto passages $(\delta,v)\to(u,\delta)$. Hence the duration and hypothesis (H) are symmetric in $u,v$. We may therefore assume $0\le u\le v$, so $m=u$.

Lower bound. Along $Y$,

$$
Y'=\cos X\sin Y+\epsilon b_\psi\le Y+\epsilon,
$$

so

$$
T\ge \log\frac{\delta+\epsilon}{u+\epsilon}
\ge \log\frac{\delta}{u+\epsilon}.
\tag{L}
$$

Infimizing gives the lower half of (1).

Upper construction. Write

$$
q=\frac\epsilon\delta,\qquad
x=\sqrt{\frac{u+\epsilon}{\delta+\epsilon}},\qquad
X_0=\delta x .
\tag{D}
$$

By $u\le\Lambda\delta$ and $q<\eta$,

$$
x^2\le\frac{\Lambda+q}{1+q}\le s_*^2<1.
\tag{X<1}
$$

By $\epsilon\ge \alpha\delta^2$ and $\epsilon<\eta\delta$,

$$
x^2\ge\frac{\epsilon}{\delta+\epsilon}
\ge \frac{\alpha\delta}{1+\eta}=c_\alpha^2\delta,
\tag{X>0}
$$

so $x$ lies in the range (Crange) and (C1) applies.

Let

$$
\Delta:=\frac{v-u}{\epsilon}.
$$

Hypothesis (H0) says $\Delta\le2(1-x)$. We first check that $v<X_0$. Since $x^2=(u+\epsilon)/(\delta+\epsilon)$, we have $q/(1+q)\le x^2$, equivalently $q\le x^2/(1-x^2)$. Also

$$
\frac u\delta=x^2(1+q)-q.
$$

Using (H0),

$$
\begin{aligned}
\frac v\delta
&=\frac u\delta+q\Delta\\
&\le
x^2(1+q)-q+2q(1-x)\\
&=
x^2+q(1-x)^2\\
&\le
x^2+\frac{x^2}{1-x^2}(1-x)^2\\
&<
x .
\end{aligned}
\tag{V<X0}
$$

The last strict inequality follows from

$$
x-\left(x^2+\frac{x^2}{1-x^2}(1-x)^2\right)
=x-\left(x^2+\frac{x^2(1-x)}{1+x}\right)
=\frac{x(1-x)}{1+x}>0.
$$

Thus $v<X_0$.

Phase A uses $b_\chi=0$, $b_\psi=1$:

$$
X'=-\sin X\cos Y,\qquad Y'=\cos X\sin Y+\epsilon .
$$

Then

$$
J_A(X,Y):=\sin X\sin Y+\epsilon X
$$

is conserved, with initial value $C_A=\sin\delta\sin u+\epsilon\delta$. Put

$$
H_A:=C_A-\epsilon X_0=\sin\delta\sin u+\epsilon\delta(1-x).
\tag{HA}
$$

Because $u=x^2(\delta+\epsilon)-\epsilon=x^2\delta-(1-x^2)\epsilon$, the mean value theorem gives

$$
\sin(x^2\delta)-\sin u
\ge
(x^2\delta-u)\cos(x^2\delta)
=
(1-x^2)\epsilon\cos(x^2\delta).
$$

Therefore, by (C1),

$$
\begin{aligned}
H_A
&=\sin\delta\sin u+\epsilon\delta(1-x)\\
&\le
\sin\delta\sin(x^2\delta)
-\epsilon(1-x^2)\sin\delta\cos(x^2\delta)
+\epsilon\delta(1-x)\\
&=
\sin\delta\sin(x^2\delta)
+\epsilon(1-x)\bigl[\delta-(1+x)\sin\delta\cos(x^2\delta)\bigr]\\
&\le \sin\delta\sin(x^2\delta).
\end{aligned}
\tag{A1}
$$

We claim $\sin\delta\sin(x^2\delta)<\sin^2(x\delta)$. Let $\varphi(s)=\log(\sin(\delta e^s)/(\delta e^s))$ for $s\le0$. With $z=\delta e^s$,

$$
\varphi''(s)=\frac{z\sin z\cos z-z^2}{\sin^2 z}<0
$$

because $\sin z\cos z<z$. Since $0<x<1$, strict concavity gives

$$
\varphi(0)+\varphi(2\log x)<2\varphi(\log x),
$$

which is exactly the claim. Thus $0<H_A<\sin^2 X_0<\sin X_0\sin\delta$. Define

$$
Y_0:=\arcsin\frac{H_A}{\sin X_0}.
\tag{Y0}
$$

Then $0<Y_0<X_0<\delta$.

For $X\in[X_0,\delta]$, define $Y(X)$ by

$$
\sin Y(X)=\frac{C_A-\epsilon X}{\sin X}.
\tag{Acurve}
$$

The numerator is nonnegative on $[X_0,\delta]$ and vanishes only at $X=\delta$ in the case $u=0$. Moreover

$$
F(X):=\sin\delta\sin X+\epsilon X
$$

has $F'(X)=\sin\delta\cos X+\epsilon>0$. Since $F(X_0)>C_A$ by $Y_0<\delta$, $F(X)>C_A$ on $[X_0,\delta]$, so $Y(X)<\delta$. At $X=\delta$, $Y(\delta)=u$; at $X=X_0$, $Y(X_0)=Y_0$. Following $J_A=C_A$ with the Phase-A vector field gives an admissible path from $(\delta,u)$ to $(X_0,Y_0)$.

Let $T_A$ be its duration. On Phase A, $X'=-\sin X\cos Y\le-cX$ and $Y'\ge cY$. Hence

$$
\int_0^{T_A}X^2\,dt+\int_0^{T_A}Y^2\,dt\le C\delta^2.
$$

Also

$$
\frac d{dt}\log X=-\frac{\sin X}{X}\cos Y=-1+E_A,\qquad
0\le E_A\le C(X^2+Y^2).
$$

Thus

$$
T_A=\log\frac{\delta}{X_0}+O(\delta^2).
\tag{TA}
$$

Phase B uses $b_\chi=d$, $b_\psi=0$, where

$$
d:=\frac{\sin\delta\sin v-H_A}{\epsilon(\delta-Y_0)}.
\tag{d}
$$

We check $-1<d<1$. Since $v\ge u$ and $Y_0<X_0$,

$$
d+1
=
\frac{\sin\delta(\sin v-\sin u)+\epsilon(X_0-Y_0)}
{\epsilon(\delta-Y_0)}
>0.
$$

For the upper inequality, using $Y_0<X_0=\delta x$, $\sin\delta\le\delta$, $\sin v-\sin u\le v-u=\Delta\epsilon$, and (H0),

$$
\begin{aligned}
\epsilon(2\delta-X_0-Y_0)-\sin\delta(\sin v-\sin u)
&\ge
\epsilon(2\delta-\delta x-Y_0)-\epsilon\delta\Delta\\
&\ge
\epsilon(\delta x-Y_0)>0.
\end{aligned}
\tag{d<1}
$$

The denominator in the formula for $1-d$ is $\epsilon(\delta-Y_0)>0$, so $1-d>0$.
So $|d|<1$.

For Phase B define

$$
J_B(X,Y):=\sin X\sin Y-\epsilon dY.
\tag{JB}
$$

By (d), $J_B(X_0,Y_0)=J_B(v,\delta)$. We next show

$$
J_{B,Y}(X,Y)=\sin X\cos Y-\epsilon d>0
\tag{JY}
$$

on $[v,\delta]\times[Y_0,\delta]$. If $d\le0$, this is immediate. Suppose $d>0$; then $v>0$, since $d<0$ when $v=0$. Put $V:=v/\epsilon$. If $V>4$, then $d<1$, while $\sin v\cos\delta/\epsilon\ge V/4>1$ after shrinking $\delta_0$, so (JY) holds. If $V\le4$, put $U:=u/\epsilon$ and $y:=Y_0/\delta$. Then $u\le v\le4\epsilon$, so

$$
x^2\le \frac{5\epsilon}{\delta+\epsilon}\le5q<5\eta<\frac1{64},
$$

hence $x<1/8$ and $y<x<1/8$. From the formula for $d$, using $H_A=\sin X_0\sin Y_0$ and $H_A=\sin\delta\sin u+\epsilon\delta(1-x)$,

$$
d
=
\frac{\sin\delta(\sin v-\sin u)-\epsilon\delta(1-x)}
{\epsilon\delta(1-y)}
\le
\frac{\Delta-1+x}{1-y}.
\tag{dupper}
$$

Therefore, with $\Delta=V-U$,

$$
V-d
\ge
V-\frac{\Delta-1+x}{1-y}
=
\frac{U+1-x-Vy}{1-y}
\ge \frac38.
\tag{Vdcorrect}
$$

Also $1-(\sin v/v)\cos\delta\le C_0\delta^2$, and $\delta_0$ was chosen so that $4C_0\delta^2<1/8$. Hence

$$
\frac{\sin v\cos\delta}{\epsilon}-d
=
(V-d)-V\left(1-\frac{\sin v}{v}\cos\delta\right)
\ge \frac38-\frac18>0.
$$

This proves (JY) in the remaining case.

On $[v,\delta]\times[Y_0,\delta]$, $J_{B,X}=\cos X\sin Y>0$, and (JY) gives $J_{B,Y}>0$. Since $v<X_0$ by (V<X0), for each $Y\in[Y_0,\delta]$,

$$
J_B(v,Y)\le J_B(v,\delta)=J_B(X_0,Y_0)\le J_B(\delta,Y).
$$

Thus there is a unique $X(Y)\in[v,\delta]$ with $J_B(X(Y),Y)=J_B(v,\delta)$. Following the Phase-B vector field along this level curve gives an admissible path from $(X_0,Y_0)$ to $(v,\delta)$, with $X$ decreasing and $Y$ increasing.

Let $T_B$ be its duration. Since $X\le X_0$ and $Y'=\cos X\sin Y\ge cY$, we have $T_B\le C\log(\delta/Y_0)$. Also $H_A\ge\epsilon(\delta-X_0)\ge c\epsilon\delta$, because $x\le s_*<1$, and $\sin X_0\le X_0\le\delta$. Hence $Y_0\ge\sin Y_0=H_A/\sin X_0\ge c\epsilon$, so $T_B\le C\log(e/\epsilon)$. Consequently

$$
\int_0^{T_B}Y^2dt\le C\delta^2,\qquad
\int_0^{T_B}X^2dt\le X_0^2T_B\le C\delta^2\log\frac e\epsilon.
$$

Since

$$
\frac d{dt}\log Y=\cos X\frac{\sin Y}{Y}=1-E_B,\qquad
0\le E_B\le C(X^2+Y^2),
$$

we get

$$
T_B=\log\frac{\delta}{Y_0}
+
O\left(\delta^2+\delta^2\log\frac e\epsilon\right).
\tag{TB}
$$

It remains to evaluate $X_0Y_0$. Put

$$
A:=u+\epsilon(1-x).
\tag{Adef}
$$

Then $A>0$, and

$$
H_A=\sin\delta\sin u+\epsilon\delta(1-x)
=\delta A\,(1+O(\delta^2)).
\tag{HA2}
$$

Also $0<X_0,Y_0<\delta$, so

$$
H_A=\sin X_0\sin Y_0=X_0Y_0\,(1+O(\delta^2)).
\tag{XY}
$$

Hence

$$
X_0Y_0=\delta A\,(1+O(\delta^2)).
\tag{XY2}
$$

Let $M:=u+\epsilon$. Since $x^2=M/(\delta+\epsilon)$,

$$
\rho:=\frac{\epsilon x}{M}
=
\frac{\epsilon}{\delta+\epsilon}\frac1x
\le
\sqrt{\frac{\epsilon}{\delta+\epsilon}}
\le
\sqrt q<\frac12
\tag{rho}
$$

because $q<\eta<1/320$. With $A=M-\epsilon x=M(1-\rho)$,

$$
\log\frac{\delta^2}{X_0Y_0}
=
\log\frac{\delta}{A}+O(\delta^2)
=
\log\frac{\delta}{M}-\log(1-\rho)+O(\delta^2).
\tag{LOG}
$$

Combining (TA), (TB), (LOG), and $\rho\le C\sqrt q$,

$$
T_A+T_B
\le
\log\frac{\delta}{\epsilon+u}
+
C\left(\delta^2\log\frac e\epsilon+\sqrt{\frac\epsilon\delta}\right).
$$

Taking the infimum and using (L) proves (1) when $u\le v$. If initially $u>v$, apply the same construction after the reversal-swap bijection; the duration is unchanged and $m=v$, while (H) is symmetric. This proves (1) for the first quadrant and hence for all signs by reflection.

Finally, for fixed $\alpha<1$ as above, in the power regime $\epsilon=A^{-1}$, $\delta=A^{-r}$ with $1/2\le r<1$, one has

$$
\frac{\epsilon}{\delta^2}=A^{2r-1}\ge1>\alpha
$$

for all $A\ge1$, so $\alpha\delta^2\le\epsilon$. Also $\epsilon/\delta=A^{r-1}\to0$, so $\epsilon<\eta\delta$ for all sufficiently large $A$. The error terms satisfy

$$
\sqrt{\epsilon/\delta}=A^{-(1-r)/2},\qquad
\delta^2\log(e/\epsilon)=A^{-2r}\log(eA)\le C A^{-r},
$$

so (1) has remainder $O(A^{-\gamma})$ with $\gamma=\min\{r,(1-r)/2\}>0$.
<!-- hyra:end-body -->
