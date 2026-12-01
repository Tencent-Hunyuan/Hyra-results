# Verified proof

[Back to knowledge](../../KNOWLEDGE.md#fact-5aa2a8a23ac7e6ff)

<!-- hyra:body -->
Write $\Phi(t):=|t|^{p-2}t$ and $\omega_N:=|S^{N-1}|$. Active facts `2a93b186aaa537e3` and `f4a5d1f9cbb1d679` give the nonnegative $L^p$-normalized first eigenfunction $\phi$ on $B_R$, unique among nonnegative normalized extremals, $L^\infty$-bounded and positive a.e. Since the ball is rotationally invariant, uniqueness gives $\phi(Qx)=\phi(x)$ a.e. for every rotation $Q$. We therefore fix a radial representative $\phi(x)=\varphi(|x|)$.

We first record two elementary radial facts. If $v(x)=V(|x|)\in W^{1,p}(B_R)$, then on every compact subinterval of $(0,R)$ the weighted derivative integrability implies $V'\in L^1_{\rm loc}$, so $V$ may be taken locally absolutely continuous. Testing the weak equation with radial functions shows that $J(r):=\omega_Nr^{N-1}\Phi(V'(r))$ has the distributional derivative dictated by the radial PDE. For the eigenfunction this gives

$$
J_\phi'(r)=-\lambda_B\omega_Nr^{N-1}\varphi(r)^{p-1}.
$$

Moreover $J_\phi\in L^1(0,R)$ by Hölder, so $J_\phi$ has a finite trace at $0$. Testing with a radial $\eta\in C_c^\infty(B_R)$ equal to $1$ near $0$, integrating by parts on $(\varepsilon,b)$, and letting $\varepsilon\downarrow0$, gives $J_\phi(0)=0$. Hence

$$
J_\phi(r)=-\lambda_B\omega_N\int_0^r s^{N-1}\varphi(s)^{p-1}\,ds.
$$

Since $\phi>0$ a.e., the integral is strictly positive for every $r>0$. Thus $\varphi'<0$ on $(0,R)$, so $\varphi$ is strictly decreasing. Also $\varphi(r)>0$ for every $r<R$: if $\varphi(r_0)=0$, strict decrease would give $\varphi(r)<0$ for $r>r_0$, contradicting positivity a.e. The limit $\lim_{r\downarrow0}\varphi(r)$ exists and is finite by $L^\infty$-boundedness, and it is at least $\varphi(r)>0$ for each fixed $r>0$. In particular, with $\rho:=R/2$, there is $m_0>0$ such that

$$
\varphi(r)\ge 2m_0\qquad(0<r\le\rho).
\tag{E}
$$

Assume the theorem is false. Choose $\lambda_n\in(\lambda_B,\lambda_B+1/n)$ and positive-core radial interface solutions $u_n$, with interface radii $a_n$. Let $U_n$ be the profile and set

$$
B_n:=B_{a_n},\quad A_n:=B_R\setminus\overline{B_n},\quad
V_n:=u_n^+|_{B_n},\quad W_n:=u_n^-|_{A_n},\quad
M_n:=\|W_n\|_{L^p(A_n)} .
$$

Use active fact `a54e744810a81d42` with $\mathcal R_n:=\|u_n\|_{L^p(B_R)}$. It gives $\mathcal R_n\to\infty$, $\|u_n^+\|_{L^p}/\mathcal R_n\to0$, $\|\nabla u_n^+\|_{L^p}/\mathcal R_n\to0$, and $u_n/\mathcal R_n\to-\phi$ strongly in $W^{1,p}_0(B_R)$. Since $\mathcal R_n^p=M_n^p+\|u_n^+\|_{L^p}^p$, $M_n/\mathcal R_n\to1$, so $M_n\to\infty$. Let $w_n:=u_n^-/M_n$, extended by zero outside $A_n$. From $u_n^-=u_n^+-u_n$ and the gradient identity for positive/negative parts,

$$
w_n\to\phi\quad\text{strongly in }W^{1,p}_0(B_R).
\tag{6}
$$

If $a_n\not\to0$, a subsequence has $a_n\ge\eta>0$; then $w_n=0$ on $B_\eta$ and (6) gives $\int_{B_\eta}\phi^p=0$, contradicting positivity. Hence

$$
a_n\to0.
\tag{7}
$$

Put $\gamma':=\gamma/(\gamma-1)$. We use the following quantitative subset Sobolev estimates contained in the published proof of active fact `b1e186311a9ca95d`: choose $\sigma$ as follows and then, for all $v\in W^{1,p}_0(E)$ with $E\subset B_R$,

$$
\|v\|_{L^p(E)}\le C_p|E|^{\alpha_p}\|\nabla v\|_{L^p(E)},\qquad
\|v\|_{L^{\gamma'}(E)}\le C_\gamma|E|^{\alpha_\gamma}\|\nabla v\|_{L^p(E)},
\tag{1}
$$

where $\alpha_p=1/p-1/\sigma>0$, $\alpha_\gamma=1/\gamma'-1/\sigma>0$, and the constants do not depend on $E$. If $p<N$, choose $\sigma$ with $\max\{p,\gamma'\}<\sigma<p^*:=Np/(N-p)$ so close to $p^*$ that

$$
\theta_u:=2-\frac1\gamma-\frac p\sigma>\frac{N-p}{N}.
\tag{2}
$$

This is possible because at $\sigma=p^*$ the left side minus $(N-p)/N$ equals $2p/N-1/\gamma>0$. If $p=N$, choose any finite $\sigma>\max\{p,\gamma'\}$ so large that $\theta_u>0$. Define

$$
\theta_f:=\frac1{\gamma'}=1-\frac1\gamma,\qquad \theta:=\min\{\theta_f,\theta_u\}.
\tag{3}
$$

Then $\theta>(N-p)/N$ when $p<N$, and $\theta>0$ when $p=N$. Applying the global $\sigma$-Sobolev estimate behind (1) to $w_n-\phi$ and then Hölder gives

$$
w_n\to\phi\quad\text{strongly in }L^{\gamma'}(B_R).
\tag{8}
$$

Also $f\ge0$, $f\not\equiv0$, and $\phi>0$ a.e. give

$$
I_f:=\int_{B_R}f\phi\,dx>0.
\tag{9}
$$

We next prove the capacity-flux lower bound along this actual sequence. Define

$$
\kappa(a):=
\begin{cases}
a^{N-p},&1<p<N,\\
\bigl(\log(eR/a)\bigr)^{1-p},&p=N.
\end{cases}
\tag{10}
$$

Set $q:=1/(p-1)$ and $\mu_n:=M_n^{1-p}$, so $\mu_n\to0$. The normalized profile $w_n$ solves

$$
-\Delta_pw_n=\lambda_nw_n^{p-1}-\mu_nf\quad\text{in }A_n.
\tag{11}
$$

By (E) and (6), for all large $n$,

$$
\int_{B_\rho}w_n^p\ge \frac34\int_{B_\rho}\phi^p
\ge \frac34 |B_\rho|(2m_0)^p .
$$

If $w_n(r)<m_0$ for every $r\in(a_n,\rho)$, then, since $w_n=0$ on $B_{a_n}$,

$$
\int_{B_\rho}w_n^p\le m_0^p|B_\rho|,
$$

a contradiction. Thus for all large $n$ we may choose $b_n\in(a_n,\rho)$ with

$$
w_n(b_n)\ge m_0.
\tag{12}
$$

Let

$$
\tau_n:=\lim_{r\downarrow a_n}\omega_Nr^{N-1}\Phi(w_n'(r)).
$$

Radial testing in (11) shows $J_n(r):=\omega_Nr^{N-1}\Phi(w_n'(r))$ is absolutely continuous on compact subintervals of $(a_n,R)$, has finite endpoint traces, and

$$
J_n(r)=\tau_n+\omega_N\int_{a_n}^r s^{N-1}\bigl(\mu_nf(s)-\lambda_nw_n(s)^{p-1}\bigr)\,ds .
\tag{13}
$$

The inner trace satisfies $\tau_n\ge0$; otherwise continuity of $J_n$ would give $w_n'<0$, hence $w_n<0$, on a right-neighbourhood of $a_n$. From (13),

$$
J_n(r)\le \tau_n+\mu_nF_n(r),\qquad
F_n(r):=\omega_N\int_{a_n}^r s^{N-1}f(s)\,ds .
\tag{14}
$$

Since the right-hand side of (14) is nonnegative, for every $r\in(a_n,b_n)$

$$
w_n'(r)\le \left(\frac{\tau_n+\mu_nF_n(r)}{\omega_Nr^{N-1}}\right)^q .
$$

Indeed, if $J_n(r)<0$ the left side is negative; if $J_n(r)\ge0$ the inequality follows from (14). Integrating from $a_n$, where $w_n(a_n)=0$, to $b_n$, and using $(x+y)^q\le C_q(x^q+y^q)$, yields

$$
m_0\le C_q\omega_N^{-q}\left[
\tau_n^q\int_{a_n}^{b_n}r^{-(N-1)q}\,dr+
\mu_n^q\int_{a_n}^{b_n}F_n(r)^q r^{-(N-1)q}\,dr\right].
\tag{15}
$$

For the first integral, using $b_n<\rho$ and the definition of $\kappa$,

$$
\int_{a_n}^{b_n}r^{-(N-1)q}\,dr\le C\kappa(a_n)^{-q}.
\tag{16}
$$

When $p<N$ this is the explicit power integral; when $p=N$, $q=1/(N-1)$ and the integral is $\log(b_n/a_n)\le\log(eR/a_n)=\kappa(a_n)^{-q}$. For the second integral, Hölder gives, uniformly in $a_n$ and $r\le\rho$,

$$
F_n(r)\le \int_{B_r}f\,dx\le C_f r^{N/\gamma'}.
$$

Since $N/\gamma'-N+1=1-N/\gamma>0$,

$$
\int_{a_n}^{b_n}F_n(r)^q r^{-(N-1)q}\,dr
\le C_f^q\int_0^\rho r^{q(1-N/\gamma)}\,dr<\infty .
\tag{17}
$$

As $\mu_n\to0$, (15)--(17) imply that for all large $n$

$$
\tau_n\ge c_*\kappa(a_n)
\tag{18}
$$

for some $c_*>0$ independent of $n$.

Now estimate the core flux quantitatively. Fix $n$, write $V=V_n$, $a=a_n$, and $\mathcal E=\int_{B_a}|\nabla V|^p$. Testing the core equation with $V$ gives

$$
\mathcal E=\lambda\int_{B_a}V^p+\int_{B_a}fV .
$$

For all large $n$, $\lambda_n\le\Lambda:=\lambda_B+1$. By (1) on $E=B_a$,

$$
\int_{B_a}V^p\le C_p^p|B_a|^{p\alpha_p}\mathcal E,\qquad
\int_{B_a}fV\le \|f\|_{L^\gamma(B_R)}C_\gamma|B_a|^{\alpha_\gamma}\mathcal E^{1/p}.
$$

After discarding finitely many $n$ so that $\Lambda C_p^p|B_{a_n}|^{p\alpha_p}\le1/2$,

$$
\mathcal E^{(p-1)/p}\le C|B_a|^{\alpha_\gamma}.
\tag{19}
$$

Also

$$
\int_{B_a}f\,dx\le \|f\|_{L^\gamma(B_R)}|B_a|^{\theta_f}.
\tag{20}
$$

Using (1) again and then (19),

$$
\begin{aligned}
\int_{B_a}V^{p-1}\,dx
&\le |B_a|^{1/p}\|V\|_{L^p(B_a)}^{p-1}\\
&\le C|B_a|^{1/p+(p-1)\alpha_p}\mathcal E^{(p-1)/p}\\
&\le C|B_a|^{1/p+(p-1)\alpha_p+\alpha_\gamma}.
\end{aligned}
$$

The exponent equals

$$
\frac1p+(p-1)\left(\frac1p-\frac1\sigma\right)+\left(\frac1{\gamma'}-\frac1\sigma\right)
=2-\frac1\gamma-\frac p\sigma=\theta_u .
\tag{21}
$$

For all large $n$, $a_n<1$, so (3), (20), and (21) give

$$
S_n:=\int_{B_n}\bigl(\lambda_nV_n^{p-1}+f\bigr)\,dx
\le C\Bigl(|B_n|^{\theta_f}+|B_n|^{\theta_u}\Bigr)
\le C' a_n^{N\theta}.
\tag{22}
$$

The global radial flux identity gives

$$
S_n=M_n^{p-1}\tau_n .
\tag{23}
$$

Indeed, set $Z(r):=\omega_Nr^{N-1}\Phi(U_n'(r))$. Radial testing gives $Z'=-\omega_Nr^{N-1}(\lambda_n\Phi(U_n)+f)$ in distributions on $(0,R)$, hence $Z$ has an absolutely continuous representative with finite endpoint traces. Testing with a radial function equal to $1$ near $0$ and letting the inner cutoff tend to $0$ gives $Z(0)=0$. On the positive core $U_n=V_n$, so $Z(a_n^-)=-S_n$. On the annulus $U_n=-W_n$, so $Z(a_n^+)=-M_n^{p-1}\tau_n$. The weak equation has no interface atom, hence $Z(a_n^-)=Z(a_n^+)$, proving (23). From (18), (22), and (23),

$$
C'a_n^{N\theta}\ge S_n\ge c_*\kappa(a_n)M_n^{p-1}.
\tag{24}
$$

It remains to bound $M_n$ from below. Let $\lambda_{A_n}:=\lambda_1(A_n)$, finite and positive by active fact `2a93b186aaa537e3`. Testing the transformed annulus equation for $W_n$ with $W_n$ gives

$$
\int_{A_n}|\nabla W_n|^p
=\lambda_nM_n^p-\int_{A_n}fW_n
\ge \lambda_{A_n}M_n^p .
$$

Thus, with $\sigma_n:=\lambda_n-\lambda_{A_n}$,

$$
\sigma_nM_n^{p-1}\ge \int_{A_n}fw_n\,dx=\int_{B_R}fw_n\,dx .
\tag{25}
$$

By $f\in L^\gamma(B_R)$, (8), and (9), the right-hand side tends to $I_f>0$. Hence, for large $n$,

$$
\sigma_nM_n^{p-1}\ge I_f/2 .
\tag{26}
$$

Zero extension gives $W^{1,p}_0(A_n)\subset W^{1,p}_0(B_R)$, so $\lambda_{A_n}\ge\lambda_B$, and therefore

$$
0<\sigma_n\le \lambda_n-\lambda_B=:\varepsilon_n\to0 .
\tag{27}
$$

Combining (26) and (27),

$$
M_n^{p-1}\ge \frac{I_f}{2\sigma_n}\ge \frac{I_f}{2\varepsilon_n}.
\tag{28}
$$

Using (24) and (28),

$$
\frac{\kappa(a_n)}{a_n^{N\theta}}
\le \frac{2C'}{c_*I_f}\,\varepsilon_n\to0 .
\tag{29}
$$

But $a_n\to0$. If $1<p<N$, (3) and the choice of $\sigma$ give $N\theta>N-p$, so

$$
\frac{\kappa(a)}{a^{N\theta}}=a^{N-p-N\theta}\to+\infty .
$$

If $p=N$, then $\theta>0$ and

$$
\frac{\kappa(a)}{a^{N\theta}}
=a^{-N\theta}\bigl(\log(eR/a)\bigr)^{1-p}\to+\infty .
$$

Both contradict (29). Hence no such sequence exists, which proves the asserted existence of $\delta>0$.
<!-- hyra:end-body -->
