# Verified proof

[Back to knowledge](../../KNOWLEDGE.md#fact-eb7d1d8e4ab72dfc)

<!-- hyra:body -->
Fix $q=(a,b)\ne(0,0)$. Write lines through $q$ as $q+\mathbb R u_\phi$, where, for $0<\phi<\pi$,

$$
n_\phi:=(\cos\phi,\sin\phi),\qquad u_\phi:=(-\sin\phi,\cos\phi),\qquad
z(\phi):=q\cdot n_\phi .
$$

The two endpoints of the parameter interval represent the same vertical line; ignoring them is harmless for almost-everywhere assertions. For $0<\phi<\pi$, the line meets the interior of $K$ exactly when

$$
|z(\phi)|<R. \tag{1}
$$

For $L=B(0,T)\cap\{y\ge0\}$, since $n_\phi$ has positive second coordinate,

$$
\min_{x\in L} n_\phi\cdot x=-T|\cos\phi|,\qquad
\max_{x\in L} n_\phi\cdot x=T,
$$

so the line meets the interior of $L$ exactly when

$$
-T|\cos\phi|<z(\phi)<T. \tag{2}
$$

Whenever (1) and (2) have different truth values on a nonempty open $\phi$-interval, the chord functions differ on a nonempty open arc.

If $b=0$, the claim follows from predecessor $09aae60d6c3b3f37$: that fact gives the required open arc for $a>0$; for $a<0$, apply the reflection $J(x,y)=(-x,y)$, which fixes $K,L$ and satisfies $\rho_{\alpha,K-Jq}(Ju)=\rho_{\alpha,K-q}(u)$ and similarly for $L$. Hence assume $b\ne0$.

**The upper half-plane.** Suppose $b>0$. If $|q|\le R$, we show failure directly. If $b<R$, the horizontal direction $u=(1,0)$ gives

$$
K\cap(q+\mathbb Ru)=\{(x,b):|x|\le\sqrt{R^2-b^2}\},
$$


$$
L\cap(q+\mathbb Ru)=\{(x,b):|x|\le\sqrt{T^2-b^2}\},
$$

and $T>R$, so the second interval strictly contains the first. Both intersections are transverse and the whole $L$-chord has positive distance $b$ from the line $y=0$; by continuity of the roots, the same strict containment, with the $L$-chord still in $y>0$, holds for all directions in a small neighborhood of $(1,0)$. Positivity of the weight gives $\rho_{\alpha,K-q}<\rho_{\alpha,L-q}$ there.

If $b=R$, then $|q|\le R$ forces $a=0$. For $0<\theta\ll1$, put $u_\theta=(\cos\theta,\sin\theta)$. The $K$-chord on $q+tu_\theta$ has endpoints $t=0$ and $t=-2R\sin\theta$. The $L$-chord in the larger disc has endpoints

$$
t=-R\sin\theta\pm\sqrt{T^2-R^2\cos^2\theta}.
$$

As $\theta\downarrow0$, these tend to $\pm\sqrt{T^2-R^2}$, while the $K$-endpoints tend to $0$; the lower $L$-endpoint has height

$$
R+\sin\theta\left(-R\sin\theta-\sqrt{T^2-R^2\cos^2\theta}\right)\to R>0.
$$

Thus, for all small positive $\theta$, the whole $L$-chord lies in $y>0$ and strictly contains the $K$-chord, giving again $\rho_{\alpha,K-q}<\rho_{\alpha,L-q}$ on an open arc.

Now let $b>0$ and $|q|>R$. The function $z(\phi)$ attains $|q|$ at the interior parameter $n=q/|q|$, and as $\phi$ tends to one endpoint of $(0,\pi)$ its limit is $-|a|\le R$. Hence, by continuity, there is a nonempty open interval on which $R<z<T$. On that interval (1) is false, while (2) is true because $z>0$ and $z<T$. Therefore the chord functions differ on an open arc. This completes $b>0$.

**The lower half-plane.** Suppose $b<0$. If $|a|>R$, we produce an open interval with $R<z<T$, which again gives (1) false and (2) true. If $|a|<T$, perturb the endpoint at which $z$ tends to $|a|$: for small positive $\phi$ if $a>0$, or for $\phi$ close to $\pi$ if $a<0$, we have $R<z<T$. If $|a|=T$, the same perturbation works because $b<0$ makes $z$ strictly smaller than its endpoint limit. If $|a|>T$, choose interior parameters near the two endpoints so that $z>T$ at one of them and $z<-R$ at the other: when $a>T$, take one point near $\phi=0$ and one near $\phi=\pi$; when $a<-T$, reverse them. By the intermediate value theorem applied first to the level $T$ and then to the level $R$ on the interval between these two points, some parameter satisfies $R<z<T$; strictness then gives a nonempty open interval of such parameters. Hence the case $|a|>R$ is settled.

If $a=R$, take $\phi=\pi-\varepsilon$, $\varepsilon>0$ small. Then

$$
z=-R\cos\varepsilon+b\sin\varepsilon<-R,
$$

so (1) is false, while

$$
z+T|\cos\phi|=(T-R)\cos\varepsilon+b\sin\varepsilon>0
$$

for small $\varepsilon$, and $z<T$; hence (2) is true. This gives an open arc with $\rho_{\alpha,K-q}=0<\rho_{\alpha,L-q}$. The case $a=-R$ is the same with $\phi=\varepsilon$.

Thus we may assume $|a|<R$. If $-R<b<0$, then at $\phi=\pi/2$, $z=b$, so $|z|<R$ but $z<0=-T|\cos\phi|$; by strictness, nearby $\phi$ give (1) true and (2) false, hence $\rho_{\alpha,K-q}>0=\rho_{\alpha,L-q}$ on an open arc.

If $b=-R$, use a tangent-line perturbation directly. Let $u_\theta=(\cos\theta,\sin\theta)$, with $\theta$ small and $a\theta<0$ if $a\ne0$, and either sign if $a=0$. A normal to this line is $n_\theta=(-\sin\theta,\cos\theta)$, and

$$
q\cdot n_\theta=-a\sin\theta-R\cos\theta
=-R-a\theta+O(\theta^2).
$$

For small $\theta$ with $a\theta<0$, this lies strictly between $-R$ and $R$, so the line meets $\operatorname{int}K$. At the same time

$$
q\cdot n_\theta+T|-\sin\theta|
=-R-a\theta+T|\theta|+O(\theta^2)<0
$$

for all sufficiently small such $\theta$, so the line misses $L$. Thus $\rho_{\alpha,K-q}>0=\rho_{\alpha,L-q}$ on a small one-sided open interval of $\theta$.

It remains to handle

$$
|a|<R,\qquad b<-R. \tag{3}
$$

Under (3), the maximum of $z$ on $[0,\pi]$ is $|a|<R$, so the upper inequalities $z<R$ and $z<T$ are automatic. Thus (1) and (2) reduce on the right half $0<\phi<\pi/2$ to

$$
A_R(\phi):=a\cos\phi+b\sin\phi+R>0,
$$


$$
F_R(\phi):=(a+T)\cos\phi+b\sin\phi>0.
$$

Both are positive as $\phi\downarrow0$ and negative at $\phi=\pi/2$. Also $F_R$ is strictly decreasing, because

$$
F_R'=-(a+T)\sin\phi+b\cos\phi<0.
$$

We prove that $A_R$ crosses zero exactly once. If $a\ge0$, then

$$
A_R'=-a\sin\phi+b\cos\phi<0
$$

on $(0,\pi/2)$, so $A_R$ is strictly decreasing. If $a<0$, then

$$
A_R''=-a\cos\phi-b\sin\phi>0
$$

on $(0,\pi/2)$, because $a<0$ and $b<0$. Hence $A_R'$ is strictly increasing; since $A_R'(0)=b<0$ and $A_R'(\pi/2)=-a>0$, $A_R'$ has exactly one zero, so $A_R$ first decreases and then increases, with one minimum. After that minimum $A_R$ increases to the negative endpoint value $A_R(\pi/2)=b+R<0$, so there is no zero after the minimum; before the minimum $A_R$ is strictly decreasing from $A_R(0)=a+R>0$ to a negative minimum, so there is exactly one zero. Denote the unique crossing parameters by $\phi_A$ for $A_R$ and $\phi_F$ for $F_R$. If $\phi_A\ne\phi_F$, then on the nonempty interval between them exactly one of (1),(2) holds, so the chord functions differ on an open arc. Hence possible a.e. equality requires $\phi_A=\phi_F$. At this common parameter,

$$
a\cos\phi_A+b\sin\phi_A+R=0,
\qquad
(a+T)\cos\phi_A+b\sin\phi_A=0,
$$

so $T\cos\phi_A=R$.

On the left half $\pi/2<\phi<\pi$, write $\psi=\pi-\phi$, $0<\psi<\pi/2$. The same argument applies to

$$
A_L(\psi):=-a\cos\psi+b\sin\psi+R,\qquad
F_L(\psi):=(T-a)\cos\psi+b\sin\psi.
$$

Both are positive as $\psi\downarrow0$ and negative at $\psi=\pi/2$. Also

$$
F_L'=-(T-a)\sin\psi+b\cos\psi<0,
$$

so $F_L$ crosses exactly once. For $A_L$, if $a\le0$, then

$$
A_L'=a\sin\psi+b\cos\psi<0,
$$

so $A_L$ is strictly decreasing. If $a>0$, then

$$
A_L''=a\cos\psi-b\sin\psi>0
$$

on $(0,\pi/2)$, while $A_L'(0)=b<0$ and $A_L'(\pi/2)=a>0$; the same decrease-then-increase argument, ending at $A_L(\pi/2)=b+R<0$, shows exactly one zero. Unequal crossing parameters again give an open failure arc, so possible a.e. equality requires the crossings to coincide. At their common value,

$$
-a\cos\psi+b\sin\psi+R=0,\qquad
(T-a)\cos\psi+b\sin\psi=0,
$$

so $T\cos\psi=R$.

Put

$$
\sigma:=\sqrt{T^2-R^2}.
$$

The common right and left crossings therefore satisfy

$$
\cos\phi_A=\cos\psi=\frac RT,\qquad
\sin\phi_A=\sin\psi=\frac{\sigma}{T}.
$$

The two crossing equations become

$$
aR+b\sigma+RT=0,\qquad -aR+b\sigma+RT=0.
$$

Subtracting gives $a=0$, and then $b=-RT/\sigma$. Thus, unless an open failure arc has already been found, the only lower-half-plane source not yet settled is

$$
q_*=\left(0,-\frac{RT}{\sqrt{T^2-R^2}}\right). \tag{4}
$$

**The exceptional lower source.** Let $q=q_*$ and write

$$
\sigma:=\sqrt{T^2-R^2},\qquad h:=\frac{RT}{\sigma}.
$$

Choose $\phi_0\in(0,\pi/2)$ by

$$
\cos\phi_0=\frac RT,\qquad \sin\phi_0=\frac{\sigma}{T}.
$$

For $\phi=\phi_0-\delta$, $0<\delta\ll1$, define

$$
d(\phi):=h\cos\phi,\quad
\ell_R(\phi):=\sqrt{R^2-h^2\sin^2\phi},\quad
\ell_T(\phi):=\sqrt{T^2-h^2\sin^2\phi}.
$$

The intersections with the two discs have roots $d\pm\ell_R$ and $d\pm\ell_T$. Since $h>R$, $d>\ell_R$; hence the $K$-chord is entirely beyond the source and

$$
\rho_{\alpha,K-q}(u_\phi)
=\bigl(d+\ell_R\bigr)^\alpha-\bigl(d-\ell_R\bigr)^\alpha. \tag{5}
$$

For $L$, the half-plane condition $y=-h+t\cos\phi\ge0$ is $t\ge h/\cos\phi$. Because $\tan\phi<\tan\phi_0=T/h$, one has $h/\cos\phi<d+\ell_T$, and $d<h/\cos\phi$; therefore

$$
\rho_{\alpha,L-q}(u_\phi)
=\bigl(d+\ell_T\bigr)^\alpha-\left(\frac h{\cos\phi}\right)^\alpha. \tag{6}
$$

As $\delta\downarrow0$, $d\to R^2/\sigma>0$ and $\ell_R\to0$. Moreover

$$
R^2-h^2\sin^2(\phi_0-\delta)
=2h^2\sin\phi_0\cos\phi_0\,\delta+O(\delta^2),
$$

so $\ell_R\asymp\delta^{1/2}$. Applying the mean value theorem to $x^\alpha$ on the interval $[d-\ell_R,d+\ell_R]$, whose endpoints tend to the positive number $R^2/\sigma$, yields a constant $c_K>0$ such that

$$
\rho_{\alpha,K-q}(u_\phi)\ge c_K\sqrt\delta
$$

for all small $\delta>0$.

By contrast, the two arguments in (6), $d+\ell_T$ and $h/\cos\phi$, are $C^1$ functions of $\phi$ and agree at $\phi_0$; their common limiting value is $T^2/\sigma>0$. Hence their difference is $O(\delta)$, and the mean value theorem gives a constant $c_L>0$ with

$$
\rho_{\alpha,L-q}(u_\phi)\le c_L\delta.
$$

For all sufficiently small $\delta>0$, $c_K\sqrt\delta>c_L\delta$. Thus $\rho_{\alpha,K-q}>\rho_{\alpha,L-q}$ for all $\phi\in(\phi_0-\delta,\phi_0)$, a nonempty open arc.

The cases $b>0$, $b=0$, and $b<0$ are now exhaustive. In each case either an open arc with different visual behavior or an explicit containment/asymptotic comparison gives a nonempty relatively open arc on which the chord functions differ. Hence they cannot be equal almost everywhere.
<!-- hyra:end-body -->
