# Verified proof

[Back to knowledge](../../KNOWLEDGE.md#fact-a3bd84deffe088c3)

<!-- hyra:body -->
Proof. We prove the lower bound for every $n\ge 100$; the algorithm described below is defined for every $n\ge2$. Global phases of $C_1,C_2,V$ never matter, because all uses are through conjugations.

1. Pauli labels and Bell sampling. For $u,v\in\mathbb F_2^n$ write $u\cdot v=\sum_i u_iv_i\in\mathbb F_2$, $X^u=\bigotimes_iX^{u_i}$, $Z^v=\bigotimes_iZ^{v_i}$, and

$$
P_{(u,v)}=i^{u\cdot v}X^uZ^v .
$$

Each $P_a$ is Hermitian and unitary, $P_a^2=I$, $\operatorname{Tr}(P_aP_b)=N\delta_{a,b}$, and

$$
P_a^T=(-1)^{q(a)}P_a,\qquad q((u,v))=u\cdot v .
$$

Write $a=0$ for $(0,0)$, so $P_0=I$.

If $X=X^\dagger$, $\operatorname{Tr}X=0$, and $X^2=I$, its expansion $X=\sum_a x_aP_a$ has real coefficients $x_a=N^{-1}\operatorname{Tr}(P_aX)$, $x_0=0$, and $\sum_ax_a^2=1$. With $\Phi=N^{-1/2}\sum_z|z z\rangle$, the vectors $\Phi_a=(P_a\otimes I)\Phi$ form an orthonormal basis, and

$$
\left\langle\Phi_a,(X\otimes I)\Phi\right\rangle
=N^{-1}\operatorname{Tr}(P_aX)=x_a .
$$

Thus Bell measurement in this basis samples $a$ with probability $x_a^2$.

2. The algorithm. Let $A=Z\otimes I^{\otimes(n-1)}$. Put $t_n=\lfloor n^3\rfloor$ and $m=\lfloor t_n/2\rfloor$. Repeat $m$ times on fresh pairs of $n$-qubit registers: prepare $\Phi$; call the forward oracle on the first register; apply the known gate $A$ on it; call the inverse oracle on it. Chronologically this implements $W=U^\dagger A U$ on the first register by two oracle calls. Then measure $(W\otimes I)\Phi$ in the Bell-Pauli basis and record the label $b_j$.

After all $m$ labels are recorded, accept iff there are a projective Clifford $C\in\Gamma_n$ and a bit $e\in\{0,1\}$ such that, for every $j$, writing $C^\dagger P_{b_j}C=\varepsilon_jP_{d_j}$ with $\varepsilon_j\in\{\pm1\}$, one has $q(d_j)=e$. This is oracle-independent postprocessing; even exhaustive enumeration of $\Gamma_n$ costs no oracle queries. The algorithm uses exactly $2m\le t_n$ oracle calls. It makes no controlled, transpose, conjugate, or description-based oracle call.

3. CPC acceptance. Let $U=C_1P_\pi C_2$. Then

$$
W=U^\dagger A U=C_2^\dagger M C_2,\qquad
M=P_\pi^\dagger QP_\pi,\qquad Q=C_1^\dagger A C_1 .
$$

Since $A$ is a Pauli and $C_1$ is Clifford, $Q=\varepsilon P_a$ for a nonzero label $a$; set $s=q(a)$, so $Q^T=(-1)^sQ$. Since $P_\pi$ is a real permutation matrix, $P_\pi^\dagger=P_\pi^T$, and therefore

$$
M^T=(P_\pi^TQP_\pi)^T=P_\pi^TQ^TP_\pi=(-1)^sM .
$$

Suppose a label $b$ has positive Bell probability under $W$. Then

$$
0\ne \operatorname{Tr}(P_bW)
=\operatorname{Tr}\!\left(C_2P_bC_2^\dagger M\right).
$$

Write $C_2P_bC_2^\dagger=\eta P_d$, $\eta\in\{\pm1\}$. If $q(d)\ne s$, then

$$
\operatorname{Tr}(P_dM)
=\operatorname{Tr}\!\left((P_dM)^T\right)
=(-1)^{q(d)+s}\operatorname{Tr}(MP_d)
=-\operatorname{Tr}(P_dM),
$$

a contradiction. Hence $q(d)=s$. Choosing the postprocessing Clifford $C=C_2^\dagger$ gives $C^\dagger P_bC=C_2P_bC_2^\dagger=\eta P_d$, so every actually observed $b$ has $q(d)=s$. Thus the CPC acceptance probability is $1$. The identity label has probability zero because $W$ is traceless.

4. Haar, fixed Clifford $C$. Let $X=X(V)=V^\dagger A V=\sum_ax_a(V)P_a$. For $C,e$, the conditional one-shot weight of the accepted class is

$$
w_{C,e}(V)=\sum_{b:\,q(C^\dagger P_bC)=e}x_b(V)^2 ,
$$

where the condition means $q(d)=e$ if $C^\dagger P_bC=\pm P_d$. Put $Y=(VC)^\dagger A(VC)=C^\dagger X(V)C$. For $C^\dagger P_bC=\eta P_d$ one has $x_b(V)=\eta\, y_d$, where $Y=\sum_dy_dP_d$. Hence $w_{C,e}(V)=w_e(VC)$, with

$$
w_e(W)=\sum_{a:q(a)=e} z_a^2\quad\text{for }W=\sum_az_aP_a .
$$

The $m$ repeated Bell outcomes are conditionally independent given $V$, so the probability that a fixed pair $(C,e)$ accepts all of them is

$$
\mathbb E_{V\text{ Haar}}\left[w_e(VC)^m\right]
=\mathbb E_{V\text{ Haar}}\left[w_e(V)^m\right],
$$

by right-invariance of Haar measure.

For $X=X(V)$, define

$$
r(V)=\frac1N\operatorname{Tr}\!\left(X(V)X(V)^T\right).
$$

Since $P_a^T=(-1)^{q(a)}P_a$ and $\sum_ax_a^2=1$,

$$
r=w_0-w_1,\qquad w_0+w_1=1,
$$

so $w_0=(1+r)/2$ and $w_1=(1-r)/2$. On $|r|\le1/2$, both $w_0,w_1\le3/4$; always $w_e\le1$. Therefore, for $e=0,1$,

$$
\mathbb E[w_e^m]\le (3/4)^m+\Pr(|r|>1/2). \tag{4.1}
$$

5. Mean of $r$. For $i\ne j$, replace $V$ by $VD$, with unitary diagonal $D$. Haar invariance gives

$$
\mathbb E[X_{ij}^2]=\mathbb E[(D^\dagger XD)_{ij}^2]
=\mathbb E[(\bar d_i d_j)^2X_{ij}^2].
$$

Choosing $d_i=e^{i\theta}$ with $\theta=\pi/2$ and all other $d$'s equal to $1$ shows $\mathbb E[X_{ij}^2]=0$. Hence

$$
\mathbb E r=\frac1N\sum_{i,j}\mathbb E[X_{ij}^2]=\mathbb E[X_{11}^2].
$$

Let $\psi$ be the first column of Haar $V$, and $p_z=|\psi_z|^2$. By symmetry let $a=\mathbb E[p_z^2]$ and $b=\mathbb E[p_zp_{z'}]$ for $z\ne z'$. Invariance under the two-coordinate unitary $(\psi_0,\psi_1)\mapsto((\psi_0+\psi_1)/\sqrt2,(\psi_0-\psi_1)/\sqrt2)$ gives, with $R=\operatorname{Re}(\psi_0\overline{\psi_1})$,

$$
a=\mathbb E\left(\frac{p_0+p_1+2R}{2}\right)^2
=\frac14\left(2a+2b+4\mathbb E[R^2]\right).
$$

Relative-phase invariance kills $\mathbb E[R(p_0+p_1)]$ and $\mathbb E[(\psi_0\overline{\psi_1})^2]$, so $\mathbb E[R^2]=b/2$. Thus $a=a/2+b$, i.e. $a=2b$. Normalization gives

$$
1=\mathbb E\left(\sum_zp_z\right)^2=Na+N(N-1)b=N(N+1)b,
$$

so $b=1/[N(N+1)]$ and $a=2/[N(N+1)]$. For $A=Z_1$, write $\lambda_z=(-1)^{z_1}$; then $\sum_z\lambda_z=0$, $\sum_z\lambda_z^2=N$, and

$$
\mathbb E r=\mathbb E[X_{11}^2]
=\mathbb E\left(\sum_z\lambda_zp_z\right)^2
=Na+\sum_{z\ne z'}\lambda_z\lambda_{z'}b
=Na-Nb=\frac1{N+1}. \tag{5.1}
$$

6. Haar concentration. We use the following external theorem, with full statement: Bakry and Émery's logarithmic Sobolev inequality says that if $(M,g)$ is a compact connected Riemannian manifold with normalized volume $\mu$ and $\operatorname{Ric}\ge\rho g$ for $\rho>0$, then for every smooth real $f$,

$$
\operatorname{Ent}_\mu(f^2)
\le \frac{2}{\rho}\int_M |\nabla f|^2\,d\mu .
$$

We cite D. Bakry and M. Émery, "Diffusions hypercontractives", Séminaire de Probabilités XIX, Lecture Notes in Mathematics 1123, Springer, 1985, pp. 177-206. The tail consequence is derived rather than quoted. If $F=f-\int f\,d\mu$ is $L$-Lipschitz and $K(\lambda)=\log\mathbb E e^{\lambda F}$, applying the theorem to $e^{\lambda F/2}$ gives

$$
\lambda K'(\lambda)-K(\lambda)
=\frac{\operatorname{Ent}(e^{\lambda F})}{\mathbb E e^{\lambda F}}
\le \frac{L^2\lambda^2}{2\rho}.
$$

Thus $(K(\lambda)/\lambda)'\le L^2/(2\rho)$, and since $K(0)=K'(0)=0$,

$$
K(\lambda)\le \frac{L^2\lambda^2}{2\rho}.
$$

Markov's inequality, optimized over $\lambda>0$, gives

$$
\Pr\left(\left|f-\int f\,d\mu\right|\ge u\right)
\le 2\exp\!\left(-\frac{\rho u^2}{2L^2}\right). \tag{6.1}
$$

Apply this on $PU(N)=U(N)/U(1)$, equivalently $SU(N)/Z_N$, with the quotient of the Hilbert-Schmidt metric. The function $r$ is invariant under $V\mapsto e^{i\theta}V$, so it descends to this quotient. For the bi-invariant metric $g(K,L)=-\operatorname{Tr}(KL)$ on $SU(N)$, the connection identity $\nabla_KL=\frac12[K,L]$ yields $R(X,Y)Z=-\frac14[[X,Y],Z]$, hence $\operatorname{Ric}=-\frac14B$, where $B$ is the Killing form. On $\mathfrak{su}(N)$, complexifying to $\mathfrak{sl}_N(\mathbb C)$ and using $\operatorname{Tr}_{M_N}(L_XL_Y)=N\operatorname{Tr}(XY)$ and $\operatorname{Tr}_{M_N}(L_XR_Y)=\operatorname{Tr}X\operatorname{Tr}Y$ gives $B(X,Y)=2N\operatorname{Tr}(XY)-2\operatorname{Tr}X\operatorname{Tr}Y=2N\operatorname{Tr}(XY)$ for traceless $X,Y$. Thus $B=-2Ng$ on $\mathfrak{su}(N)$, and the finite quotient has

$$
\operatorname{Ric}=\frac N2\,g . \tag{6.2}
$$

For the Lipschitz constant, every quotient curve has a horizontal lift $V(t)$ in $SU(N)$ with $\dot V=VK$, $K\in\mathfrak{su}(N)$, and with quotient speed $\|K\|_{\rm HS}$. For $X(t)=V(t)^\dagger AV(t)$,

$$
\dot X=XK-KX=[X,K],
$$

and $\|X\|_\infty=1$, so $\|\dot X\|_{\rm HS}\le2\|K\|_{\rm HS}$. Since $\|X^T\|_{\rm HS}=\|X\|_{\rm HS}=\sqrt N$,

$$
|\dot r|
\le\frac1N\left(|\operatorname{Tr}(\dot X X^T)|+|\operatorname{Tr}(X\dot X^T)|\right)
\le\frac{2}{N}\|\dot X\|_{\rm HS}\|X^T\|_{\rm HS}
\le\frac{4}{\sqrt N}\|K\|_{\rm HS}.
$$

Thus $r$ is $L=4/\sqrt N$-Lipschitz on the quotient. Combining $L$ with $\rho=N/2$ in (6.1) gives

$$
\Pr\left(|r-\mathbb E r|\ge u\right)
\le2\exp\!\left(-\frac{N^2u^2}{64}\right). \tag{6.3}
$$

For $n\ge2$, $N\ge4$, so by (5.1) $\mathbb E r=1/(N+1)\le1/5\le1/4$. Therefore $|r|\ge1/2$ implies $|r-\mathbb E r|\ge1/4$, and

$$
\Pr(|r|\ge1/2)\le2\exp\!\left(-\frac{N^2}{1024}\right). \tag{6.4}
$$

7. Union bound and quantification. The projective Clifford group $\Gamma_n$ is determined by the signed images of the $2n$ generators $X_i,Z_i$ under $C^\dagger(\cdot)C$: if two projective Cliffords give the same signed image of every generator, their quotient commutes with every Pauli, hence is scalar. Therefore

$$
|\Gamma_n|\le [2(N^2-1)]^{2n}\le 2^{(2n+1)2n}\le2^{5n^2}\quad(n\ge2). \tag{7.1}
$$

From (4.1), (6.4), Haar invariance for each $C$, and the union bound over $C,e$,

$$
p_H:=\Pr_{V\text{ Haar}}[\text{accept}]
\le 2|\Gamma_n|\left((3/4)^m+2e^{-N^2/1024}\right). \tag{7.2}
$$

Let $T_1=2|\Gamma_n|(3/4)^m$ and $T_2=4|\Gamma_n|e^{-N^2/1024}$. For $n\ge100$, $m\ge(n^3-1)/2$. Also $\log(4/3)=\int_1^{4/3}dx/x>(1/3)(3/4)=1/4$ and $\log2<1$. Using (7.1),

$$
\log T_1
\le (5n^2+1)\log2-\frac m4
< 5n^2+1-\frac{n^3-1}{8}
=5n^2+\frac98-\frac{n^3}{8}
< -8,
$$

because $n\ge100$ gives $n^3/8\ge12.5n^2$. Thus $T_1<e^{-8}<1/8$.

For $T_2$, $N^2=4^n=2^{2n}$, so $N^2/1024=2^{2n-10}$. For $n\ge10$, $2^n\ge5n^2+10$: the base $n=10$ is $1024\ge510$, and if $2^n\ge5n^2+10$ then

$$
2^{n+1}\ge10n^2+20\ge5(n+1)^2+10
$$

because the difference is $5(n-1)^2\ge0$. Also $2^{2n-10}\ge2^n$ for $n\ge10$. Using (7.1), $\log4<2$, and $\log2<1$,

$$
\log T_2
\le \log4+5n^2\log2-2^{2n-10}
<2+5n^2-(5n^2+10)=-8,
$$

so $T_2<e^{-8}<1/8$. Equation (7.2) gives $p_H<1/4$ for every $n\ge100$.

The CPC acceptance probability is $1$, while Haar acceptance is $<1/4$. As this algorithm uses at most $t_n=\lfloor n^3\rfloor$ calls, it is admissible in $\Delta$, and

$$
\Delta(n,\lfloor n^3\rfloor)\ge 1-\frac14=\frac34\ge n^{-1}
\qquad(n\ge100).
$$

This violates the asserted negligibility property for $a=3$ and $b=1$; the violation holds for every $n\ge100$, not merely infinitely often. Therefore the answer to the original question is no.
<!-- hyra:end-body -->
