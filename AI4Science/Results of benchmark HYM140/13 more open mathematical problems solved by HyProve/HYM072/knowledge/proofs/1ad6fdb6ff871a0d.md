# Verified proof

[Back to knowledge](../../KNOWLEDGE.md#fact-1ad6fdb6ff871a0d)

<!-- hyra:body -->
All bits below are written additively in $\mathbb F_2$.

**1. Full one-branch spectrum and ground vector.** Consider one branch

$$
B:=(h_\gamma)_{ab}+(h_\gamma)_{ua}+(h_\gamma)_{vb}
$$

on qubits $u,a,b,v$. Introduce the invertible coordinates

$$
u,\qquad s:=a\oplus u,\qquad t:=a\oplus b,\qquad r:=b\oplus v.
$$

Then

$$
a=u\oplus s,\quad b=u\oplus s\oplus t,\quad v=u\oplus s\oplus t\oplus r.
$$

The branch parity is $P=Z_uZ_aZ_bZ_v=(-1)^{s\oplus r}$, and the complement $G=X_uX_aX_bX_v$ sends $u\mapsto u\oplus1$ while fixing $s,t,r$.

Let $T_j$ denote the bit flip on coordinate $j$, and let $D_j$ denote multiplication by $(-1)^{\text{bit }j}$. In the coordinate basis, $T_j$ and $D_j$ are the Pauli matrices $X$ and $Z$, respectively. The diagonal part is $\gamma(D_s+D_t+D_r)$. The three $XX$-terms act as

$$
XX_{ua}: (u,s,t,r)\mapsto(u\oplus1,s,t\oplus1,r),
$$


$$
XX_{bv}: (u,s,t,r)\mapsto(u,s,t\oplus1,r),
$$


$$
XX_{ab}: (u,s,t,r)\mapsto(u,s\oplus1,t,r\oplus1).
$$

Hence

$$
B=\gamma(D_s+D_t+D_r)-T_uT_t-T_t-T_sT_r.
\tag{5}
$$

After Fourier transform in the $u$-coordinate, $T_u$ becomes its eigenvalue $g\in\{\pm1\}$. On the joint sector $(P=(-1)^p,\ G=g)$ with $p\in\{0,1\}$:

- if $p=0$, set $r=s$, obtaining

$$
B_{0,g}=\gamma(2D_s+D_t)-(g+1)T_t-T_s;
$$

- if $p=1$, set $r=s\oplus1$, obtaining

$$
B_{1,g}=\gamma D_t-(g+1)T_t-T_s.
$$

In the computational $s,t$ coordinate basis, these are

$$
B_{0,+}=(2\gamma Z_s-X_s)+(\gamma Z_t-2X_t),
$$


$$
B_{0,-}=(2\gamma Z_s-X_s)+\gamma Z_t,
$$


$$
B_{1,+}=(-X_s)+(\gamma Z_t-2X_t),
$$


$$
B_{1,-}=(-X_s)+\gamma Z_t.
$$

Their eigenvalue sets are respectively

$$
\{\pm A\pm B\},\quad \{\pm A\pm\gamma\},\quad
\{\pm1\pm B\},\quad \{\pm1\pm\gamma\}.
$$

Since $A>1$ and $B>\gamma$, the unique lowest eigenvalue is

$$
\epsilon=-A-B,
$$

attained only in $(P,G)=(+,+)$.

We now identify the full spectral gap above $\epsilon$. The smallest gaps supplied by the three other blocks are

$$
B-\gamma,\qquad A-1,\qquad A+B-1-\gamma=(A-1)+(B-\gamma).
$$

Within the ground block $\{\pm A\pm B\}$, the other gaps include $2A$, $2B$, and $2(A+B)$; within the other blocks the additional gaps include $2A,2B,2\gamma,A+1$ and positive sums thereof. Each omitted gap exceeds one of $A-1$ or $B-\gamma$: $2A>A-1$, $2B>B-\gamma$, $2\gamma>A-1$ because $A<1+2\gamma$, $A+1>A-1$, and the sum $A+B-1-\gamma$ exceeds both. Hence the exact one-branch spectral gap is

$$
\Delta=\min\{A-1,B-\gamma\}>0.
\tag{6}
$$

The normalized ground vector is explicit. Define

$$
\tau_0:=1-\nu,\quad \tau_1:=1+\nu,\qquad
\omega_0:=1-\mu,\quad \omega_1:=1+\mu .
$$

The identities

$$
\frac{1+\nu}{1-\nu}=A+2\gamma,\qquad
\frac{1+\mu}{1-\mu}=\frac{B+\gamma}{2}
$$

follow from $A^2=4\gamma^2+1$ and $B^2=\gamma^2+4$. Thus $(\tau_0,\tau_1)$ is the positive ground vector of $2\gamma Z-X$, and $(\omega_0,\omega_1)$ is the positive ground vector of $\gamma Z-2X$. Also $0<\mu,\nu<1$, because $2<B<\gamma+2$ and $1<A<1+2\gamma$. In the original computational basis, $P=+1$ means $a\oplus u=b\oplus v$, and $G=+1$ means invariance under complement. Therefore

$$
g_{u,a,b,v}
=
C\,\omega_{u\oplus v}\,\tau_{a\oplus u}\,
\mathbf 1_{\{a\oplus u=b\oplus v\}},
\qquad
C^{-2}=2(\omega_0^2+\omega_1^2)(\tau_0^2+\tau_1^2).
\tag{7}
$$

By (6),

$$
B-\epsilon I\succeq\Delta(I-\Pi),
\tag{8}
$$

where $\Pi=|g\rangle\langle g|$ is the one-branch ground projector.

**2. Two parallel branches.** Let $L_2=B_1+B_2$ on $u,v,a_1,b_1,a_2,b_2$, where $B_r$ uses mediator pair $(a_r,b_r)$. Let $\Pi_r$ be $\Pi$ lifted to the six-qubit space. From (8),

$$
L_2-2\epsilon I\succeq\Delta(2I-\Pi_1-\Pi_2).
\tag{9}
$$

For two orthogonal projections $P,Q$, $\lambda_{\max}(P+Q)\le1+\|PQ\|$. Indeed, for unit $\psi$, with $S=\langle\psi,(P+Q)\psi\rangle$,

$$
S^2\le S+2\Re\langle P\psi,Q\psi\rangle
\le S+2\|QP\|\,\|P\psi\|\,\|Q\psi\|
\le(1+\|PQ\|)S.
$$

Thus

$$
\lambda_{\min}(2I-P-Q)\ge1-\|PQ\|.
\tag{10}
$$

We compute $\rho:=\|\Pi_1\Pi_2\|$. Since $\rho^2=\|\Pi_1\Pi_2\Pi_1\|$, restrict $\Pi_1\Pi_2\Pi_1$ to $\operatorname{ran}\Pi_1$, identified with branch-two basis states $|c,d\rangle$ by $|g\rangle_{u,v,a_1,b_1}\otimes|c,d\rangle$. Write

$$
S_0:=\tau_0^2+\tau_1^2,\qquad S_1:=2\tau_0\tau_1.
$$

Using (7), the contraction matrix $K_{(c,d),(c',d')}=\langle g,c,d|\Pi_2|g,c',d'\rangle$ is zero if $c\oplus d\ne c'\oplus d'$. If $q:=c\oplus d=c'\oplus d'$, then

$$
K_{(c,d),(c',d')}
=
C^4\omega_q^4
\begin{cases}
S_0^2+S_1^2,& c=c',\\
2S_0S_1,& c\ne c'.
\end{cases}
\tag{11}
$$

For completeness: the support constraints force

$$
u\oplus v=u'\oplus v'=c\oplus d=c'\oplus d'=q.
$$

Write $u'=u\oplus h$, $e=a_1\oplus u$, $r=c\oplus u$, $r'=c'\oplus u'$. The summand is

$$
C^4\omega_q^4\,\tau_e\tau_r\tau_{r'}\tau_{e\oplus h}.
$$

Summing over $u,h,e$ gives

$$
C^4\omega_q^4\sum_h
\Bigl(\sum_e\tau_e\tau_{e\oplus h}\Bigr)
\Bigl(\sum_u\tau_{c\oplus u}\tau_{c'\oplus u\oplus h}\Bigr)
=
C^4\omega_q^4\sum_hS_hS_{c\oplus c'\oplus h},
$$

which is (11). Each $2\times2$ block has eigenvalues $C^4\omega_q^4(S_0\pm S_1)^2$. Since $\omega_1>\omega_0>0$, $S_0+S_1=(\tau_0+\tau_1)^2=4$, and $S_0-S_1=(\tau_0-\tau_1)^2$, the largest eigenvalue is

$$
\rho^2=C^4\omega_1^4(S_0+S_1)^2=C^4(1+\mu)^4\cdot16.
$$

Using

$$
\tau_0^2+\tau_1^2=2(1+\nu^2),\qquad
\omega_0^2+\omega_1^2=2(1+\mu^2),
$$

normalization (7) gives $C^{-2}=8(1+\mu^2)(1+\nu^2)$. Hence

$$
\rho
=
C^2\omega_1^2(\tau_0+\tau_1)^2
=
\frac{(1+\mu)^2}{2(1+\mu^2)(1+\nu^2)}.
\tag{12}
$$

Because $0<\mu<1$, $(1+\mu)^2<2(1+\mu^2)$, and because $\nu>0$, the right side lies in $(0,1)$. Combining (9), (10), and (12),

$$
\lambda_{\min}(L_2)\ge2\epsilon+\Delta(1-\rho)=2\epsilon+\chi,
\tag{13}
$$

with $\chi>0$. This proves (2).

**3. Repetition on one work pair.** Pair the $Q$ branches arbitrarily into $\lfloor Q/2\rfloor$ disjoint pairs, leaving at most one branch unpaired. Each pair Hamiltonian is unitarily equivalent to $L_2$, and an unpaired branch is $L_1$. For Hermitian $Y_1,\dots,Y_k$,

$$
\lambda_{\min}\Bigl(\sum_iY_i\Bigr)\ge\sum_i\lambda_{\min}(Y_i),
$$

by minimizing Rayleigh quotients. Therefore

$$
\lambda_{\min}(L_Q)
\ge
\Bigl\lfloor\frac Q2\Bigr\rfloor\lambda_{\min}(L_2)
+
(Q\bmod2)\lambda_{\min}(L_1).
$$

Using $\lambda_{\min}(L_1)=\epsilon$ and (13) gives

$$
\lambda_{\min}(L_Q)
\ge
Q\epsilon+\Bigl\lfloor\frac Q2\Bigr\rfloor\chi,
$$

which is (1).

**4. Arbitrary C012 list.** For each unordered support $\{i,j\}$, collect the $m_{ij}R$ branches with that support. Because $h_\gamma$ is symmetric under swapping tensor factors, a reversed oriented occurrence has the same Hamiltonian after renaming its two fresh mediators. The full Hamiltonian is the sum over supports of these support Hamiltonians, with tensor identities outside. Applying the Rayleigh-quotient inequality again and then (1) to each support gives (3). The added term is nonnegative for every support and strictly positive exactly when $m_{ij}R\ge2$, so the stated strictness follows.

For (4), take $|+\rangle$ on every work qubit and $|\psi^+\rangle=(|01\rangle+|10\rangle)/\sqrt2$ on every mediator pair $(a,b)$. Each core edge has expectation $-1-\gamma$ in $|\psi^+\rangle$; each work-to-mediator edge has expectation $0$, since the mediator marginal is maximally mixed and $\langle Z\rangle_{|+\rangle}=0$. There are $MR$ core edges, so the product-state expectation is $-MR(1+\gamma)$, and the minimum is no larger. This proves the theorem.
<!-- hyra:end-body -->
