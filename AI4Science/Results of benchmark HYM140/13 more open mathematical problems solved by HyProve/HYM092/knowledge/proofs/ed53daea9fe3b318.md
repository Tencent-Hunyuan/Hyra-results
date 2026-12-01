# Verified proof

[Back to knowledge](../../KNOWLEDGE.md#fact-ed53daea9fe3b318)

<!-- hyra:body -->
All functions are smooth for $0<r<1$. In the coordinates $(r,\theta)$ with $r=e^{-\tau}$,

$$
\Delta=e^{2\tau}(\partial_\tau^2+\partial_\theta^2),\qquad
\partial_r=-e^\tau\partial_\tau .
$$

For $P$ as above, direct differentiation of $\operatorname{csch}$ gives

$$
P''=\mu^2P+\frac{n^2}{2}P^3. \tag{1}
$$

Also

$$
a' = C-\frac{2K\mu^2}{n}\operatorname{csch}^2(\mu(\tau+s))
= C-\frac{nK}{2}P^2,\qquad c'=KP'. \tag{2}
$$

The functions $P$ and $P'$ are bounded near $\tau=0$ and satisfy $P,P'=O(e^{-\mu\tau})$ as $\tau\to\infty$. Hence $P,P'\in L^1(0,\infty)\cap L^2(0,\infty)$, and $a(\tau)=O(1+\tau)$, $c(\tau)=O(e^{-\mu\tau})$.

We first record the integrability of the stream function and the drift. Since

$$
\psi=-P(\tau)\sin(n\theta),
$$

we have, using $dx=e^{-2\tau}d\tau d\theta$,

$$
\int_D|\psi|^2dx=\pi\int_0^\infty P(\tau)^2e^{-2\tau}d\tau<\infty,
$$

and

$$
\int_D|\nabla\psi|^2dx
=
\pi\int_0^\infty\bigl(P'(\tau)^2+n^2P(\tau)^2\bigr)d\tau<\infty.
$$

Thus $\psi\in H^1(D)$. Therefore $b=\nabla^\perp\psi\in L^2(D)$, and $\operatorname{div}b=0$ distributionally by commutativity of second weak derivatives. More explicitly,

$$
b=e^\tau\bigl(nP\cos(n\theta)e_r+P'\sin(n\theta)e_\theta\bigr),
$$

so

$$
\int_D|b|^2dx
=
\pi\int_0^\infty\bigl(n^2P(\tau)^2+P'(\tau)^2\bigr)d\tau<\infty.
$$

Also

$$
\int_D |u|^2dx=\int_0^\infty\int_0^{2\pi}|a+c\cos(n\theta)|^2e^{-2\tau}d\theta d\tau<\infty
$$

because the factor $e^{-2\tau}$ dominates $O(\tau^2)$. Hence $u\in L^2(D)$.

For the punctured equation, the displayed formula for $b$ gives, for smooth $v(\tau,\theta)$,

$$
b\cdot\nabla v=e^{2\tau}\bigl(-nP\cos(n\theta)v_\tau+P'\sin(n\theta)v_\theta\bigr).
$$

Since $\operatorname{div}b=0$, the equation $\Delta u-\operatorname{div}(ub)=0$ on the punctured disk is equivalent to

$$
L:=u_{\tau\tau}+u_{\theta\theta}+nP\cos(n\theta)u_\tau-P'\sin(n\theta)u_\theta=0. \tag{3}
$$

Substituting $u=a+c\cos(n\theta)$, so $u_\tau=a'+c'\cos(n\theta)$ and $u_\theta=-nc\sin(n\theta)$, gives

$$
\begin{aligned}
L={}&a''+(c''-n^2c)\cos(n\theta)
+nP\bigl(a'\cos(n\theta)+c'\cos^2(n\theta)\bigr)
+nP'c\sin^2(n\theta).
\end{aligned}
$$

Using $\cos^2=(1+\cos 2n\theta)/2$ and $\sin^2=(1-\cos 2n\theta)/2$, the Fourier coefficients are

$$
L_0=a''+\frac n2(Pc'+P'c),
$$


$$
L_{\cos(n\theta)}=c''-n^2c+nPa',
$$


$$
L_{\cos(2n\theta)}=\frac n2(Pc'-P'c).
$$

The $\cos(2n\theta)$ coefficient vanishes because $c=KP$. The coefficient $L_0$ vanishes by (2), because

$$
a''+\frac n2(Pc'+P'c)=a''+nKPP'=0.
$$

For the $\cos(n\theta)$ coefficient, (2) and the definition of $C$ give

$$
\begin{aligned}
c''-n^2c+nPa'
&=K(P''-n^2P)+nP\Bigl(C-\frac{nK}{2}P^2\Bigr)\\
&=K\Bigl(P''+\Bigl(\frac{nC}{K}-n^2\Bigr)P-\frac{n^2}{2}P^3\Bigr)\\
&=K\Bigl(P''-\mu^2P-\frac{n^2}{2}P^3\Bigr)=0
\end{aligned}
$$

by (1) and $nC/K=n^2-\mu^2$. Thus (3) holds classically on $D\setminus\{0\}$.

We next justify the distributional calculation at the puncture. Write $a=a_{\log}+a_P$ with $a_{\log}=C\tau$ and $a_P=(2K\mu/n)\coth(\mu(\tau+s))$. In Cartesian magnitude,

$$
|\nabla a_{\log}|=O(e^\tau),\qquad
|\nabla a_P|=O(e^\tau P^2)=O(e^{(1-2\mu)\tau}),
$$


$$
|\nabla(c\cos(n\theta))|\le C e^\tau(|c|+|c'|)=O(e^{(1-\mu)\tau}).
$$

After multiplying by $dx=e^{-2\tau}d\tau d\theta$, the corresponding $L^1$ integrands are $O(e^{-\tau})$, $O(e^{-(1+2\mu)\tau})$, and $O(e^{-(1+\mu)\tau})$, all integrable on $(0,\infty)$. Also

$$
\int_{|x|=\varepsilon}|u|\,ds\le C\varepsilon(1+|\log\varepsilon|)\to0,
$$

so the distributional first derivatives of $u$ are exactly the displayed classical derivatives on the punctured disk. For the advective flux,

$$
|ub|\le C(1+\tau)e^\tau(|P|+|P'|)
=O\bigl((1+\tau)e^{(1-\mu)\tau}\bigr),
$$

and multiplication by $e^{-2\tau}$ gives the integrable bound $O((1+\tau)e^{-(1+\mu)\tau})$. Hence

$$
F:=\nabla u-ub\in L^1(D).
$$

The preceding pointwise identity says $\operatorname{div}F=0$ on $D\setminus\{0\}$.

For $\varphi\in C_c^\infty(D)$, dominated convergence followed by Green's formula on $\{r>\varepsilon\}$ gives

$$
\langle\Delta u-\operatorname{div}(ub),\varphi\rangle
=
-\int_D F\cdot\nabla\varphi\,dx
=
\lim_{\varepsilon\to0}\int_{|x|=\varepsilon}\varphi(\partial_r u-u b_r)\,ds.
$$

With $r=e^{-\tau}$ and $ds=r\,d\theta$,

$$
r\partial_r u=-u_\tau=-a'-c'\cos(n\theta),
$$


$$
rub_r=nP(a+c\cos(n\theta))\cos(n\theta).
$$

The terms with zero angular mean are controlled by $\varphi-\varphi(0)=O(r)$: their boundary integrals are $O(e^{-\tau})$, $O(e^{-(1+\mu)\tau})$, and $O(\tau e^{-(1+\mu)\tau})$, respectively. The only angularly nonzero term contributing through $\varphi(0)$ is $-nPc\cos^2(n\theta)$, whose $\theta$-integral is $-\pi nPc$. Therefore

$$
\lim_{\varepsilon\to0}\int_{|x|=\varepsilon}\varphi(\partial_r u-u b_r)\,ds
=
\lim_{\tau\to\infty}\varphi(0)\bigl(-2\pi a'(\tau)-\pi nP(\tau)c(\tau)\bigr).
$$

Using $c=KP$ and (2),

$$
-2\pi a'-\pi nPc
=
-2\pi\Bigl(C-\frac{nK}{2}P^2\Bigr)-\pi nKP^2
=
-2\pi C.
$$

Thus $\Delta u-\operatorname{div}(ub)=-2\pi C\delta_0$ on $D$.

Finally, since the weak gradient of $u$ is the classical gradient on the punctured disk,

$$
\int_D|\nabla u|^2dx
=
\int_0^\infty\bigl(2\pi(a')^2+\pi(c')^2+\pi n^2c^2\bigr)d\tau .
$$

The $c$-terms are finite because $P,P'\in L^2(0,\infty)$. By (2), $a'(\tau)\to C$ as $\tau\to\infty$. Hence the integral is infinite if $C\neq0$. If $C=0$, then $a'=-(nK/2)P^2$ and is square-integrable, so the integral is finite. Since $K\neq0$ and $n,\mu>0$, $C=0$ is equivalent to $\mu=n$. This proves all assertions.
<!-- hyra:end-body -->
