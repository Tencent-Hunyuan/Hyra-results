# Verified proof

[Back to knowledge](../../KNOWLEDGE.md#fact-98a0b0fd6e5d3ceb)

<!-- hyra:body -->
Proof. Let $k\ge2$ be fixed, let $\alpha:=\lceil k/2\rceil$, $\beta:=k-\alpha$, and $k':=\alpha+1$. Put $C_k:=4^k$. Let the input be

$$
x=(1^n,(S_t,H_t)_{t=1}^M,A_{\rm in},B_{\rm in}),
$$

with binary length $N:=|x|$, $A_{\rm in}<B_{\rm in}$, and gap

$$
\Gamma:=B_{\rm in}-A_{\rm in}\ge \frac1{P_G(N)}.
$$

Let $H_{\rm in}:=\sum_{t=1}^M H_t$. Terms may have the same support; $M\le N$. A zero-local term means a scalar multiple of the global identity, as allowed in the statement.

For each $t$, choose

$$
\omega_t:=\max\{0,\lceil \max_z\langle z|H_t|z\rangle\rceil\},
\qquad
R_t:=H_t-\omega_t I,
$$

and set $\Omega:=\sum_t\omega_t$. Since $\|H_t\|\le P_B(N)$, one has $0\le\omega_t\le P_B(N)+1$ and $\|R_t\|\le2P_B(N)+1$. Every matrix entry of $R_t$ is nonpositive. Also

$$
H_{\rm in}=\Omega I+H_{\rm sh},\qquad H_{\rm sh}:=\sum_tR_t.
$$

Split each support $S_t=\mathcal A_t\sqcup\mathcal B_t$ with $|\mathcal A_t|\le\alpha$ and $|\mathcal B_t|\le\beta$, treating an empty factor as the scalar algebra. Write a basis string on $S_t$ as $(\xi,\eta)$. We claim that $R_t$ has a finite decomposition

$$
R_t=-\sum_{i\in I_t}\left(C_i\otimes D_i+C_i^\dagger\otimes D_i^\dagger\right),
$$

where $C_i$ acts on $\mathcal A_t$, $D_i$ acts on $\mathcal B_t$, both have nonnegative matrix entries, $C_i^\dagger C_i$ and $D_iD_i^\dagger$ are diagonal, and

$$
\|C_i\|,\|D_i\|\le B_0:=2(P_B(N)+1).
$$

Indeed, put $B:=P_B(N)$. Every matrix entry of $R_t$ has absolute value at most $2B+1\le B_0$. For a diagonal entry $-w|\xi,\eta\rangle\langle\xi,\eta|$, $w\ge0$, choose

$$
C=(w/2)|\xi\rangle\langle\xi|,\qquad D=|\eta\rangle\langle\eta|.
$$

For an off-diagonal pair $x=(\xi,\eta)<y=(\xi',\eta')$ with entry $-w$, $w\ge0$, choose

$$
C=w|\xi\rangle\langle\xi'|,\qquad D=|\eta\rangle\langle\eta'|.
$$

Then $C\otimes D+C^\dagger\otimes D^\dagger$ is exactly $w(|x\rangle\langle y|+|y\rangle\langle x|)$. The displayed norm bound and diagonality of $C^\dagger C,DD^\dagger$ are immediate. There are at most $4^k=C_k$ diagonal-plus-ordered-pair entries handled per term, so the total number $s$ of all pairs $i\in\bigcup_tI_t$ satisfies $s\le C_kM\le C_kN$. Relabel them $i=1,\dots,s$, and write $\mathcal A_i,\mathcal B_i$ for their disjoint supports.

Set

$$
B_0:=2(P_B(N)+1),\qquad
L:=10\max\{1,s\}B_0^2,\qquad
K:=\left\lceil10^5L^4\left(1+\frac1\Gamma\right)\right\rceil .
$$

Then $K$ is a positive integer with polynomial bit length, and

$$
K\ge10^4L^4,\qquad \frac{212L^4}{K}\le\frac \Gamma{16}. \tag{1}
$$

The second inequality follows because if $0<\Gamma<1$, then $K\ge10^5L^4/\Gamma$, while if $\Gamma\ge1$, then $K\ge10^5L^4$ and $212/10^5\le\Gamma/16$.

Introduce fresh mediator qubits $m_1,\dots,m_s$, choose

$$
n':=\max\{N,n+s\},
$$

and add unused qubits up to $n'$. Let $\sigma_i^+:=|1\rangle\langle0|_{m_i}$, $\sigma_i^-:=|0\rangle\langle1|_{m_i}$. Define

$$
\mathcal G:=\sum_{i=1}^s |1\rangle\langle1|_{m_i},\qquad
D_{\rm work}:=\sum_{i=1}^s\left(C_i^\dagger C_i+D_iD_i^\dagger\right),
$$

and

$$
V:=-\sum_{i=1}^s\left[
(C_i+D_i^\dagger)\sigma_i^+ +(C_i^\dagger+D_i)\sigma_i^-
\right].
$$

Here $C_i+D_i^\dagger$ means $C_i$ plus $D_i^\dagger$ on the disjoint tensor factors of the original support. Output the Hamiltonian

$$
H_{\rm out}:=K^2\mathcal G+D_{\rm work}+KV.
$$

Expanded as local terms, this is the sum of $K^2|1\rangle\langle1|_{m_i}$, $C_i^\dagger C_i$, $D_iD_i^\dagger$,
$-K(C_i\sigma_i^++C_i^\dagger\sigma_i^-)$, and $-K(D_i^\dagger\sigma_i^++D_i\sigma_i^-)$. Every term has locality at most $\alpha+1=k'$, and all off-diagonal entries are nonpositive because every $C_i,D_i$ has nonnegative entries. This also covers scalar $C_i$ or $D_i$ as terms on one or zero original qubits.

The output is legal with the claimed bounds. Let $R:=N_{\rm out}$ be its ordinary binary length. Since $n'\ge s$ and $n'\ge N$, we have $R\ge N$. The number of mediators is $s\le C_kN$. Also $B_0\le2(P_B(N)+1)$, so

$$
L\le40C_kN(P_B(N)+1)^2\le10^2C_k(N+1)(P_B(N)+1)^2.
$$

Because $1/\Gamma\le P_G(N)$,

$$
K\le 2\cdot10^5L^4(P_G(N)+1)
\le10^{14}C_k^4(N+1)^4(P_B(N)+1)^8(P_G(N)+1).
$$

Using $R\ge N$ and monotonicity,

$$
K^2\le10^{28}C_k^8(R+1)^8(P_B(R)+1)^{16}(P_G(R)+1)^2
\le P'_B(R).
$$

If $s=0$, all output coefficients are zero. If $s>0$, then $K\ge B_0$, so $K\|C_i\|,K\|D_i\|,K^2,\|C_i^\dagger C_i\|,\|D_iD_i^\dagger\|\le K^2\le P'_B(R)$. The output is computed with rational arithmetic from polynomial-bit data, hence in polynomial time.

We now compare spectra. Let $\Pi$ project every mediator onto $|0\rangle$, and let $\mathsf P_m$ be the spectral projection of $\mathcal G$ with eigenvalue $m$; $\Pi=\mathsf P_0$ and $\bar\Pi\mathcal G\bar\Pi\ge\bar\Pi$. Write

$$
V_+:=-\sum_i(C_i+D_i^\dagger)\sigma_i^+,\qquad
V_-:=-\sum_i(C_i^\dagger+D_i)\sigma_i^-.
$$

Since $C_i,D_i$ commute with $\mathcal G$, $[\mathcal G,V_+]=V_+$ and $[\mathcal G,V_-]=-V_-$. Also $V=V_++V_-$, $V_-^\dagger=V_+$, and

$$
\max\{\|\mathcal G\|,\|D_{\rm work}\|,\|V\|\}\le L,\qquad
\|V_\pm\|\le L.
$$

Indeed, $\|\mathcal G\|=s$, $\|D_{\rm work}\|\le2sB_0^2$, and $\|V\|\le4sB_0$.

Set $Y:=K^{-1}(V_+-V_-)$. Then $\|Y\|\le2L/K$, and

$$
[Y,K^2\mathcal G]=-KV.
$$

Let $H':=e^YH_{\rm out}e^{-Y}$. By (1), $2\|Y\|\le4L/K\le1/2$. The Baker--Campbell--Hausdorff expansion gives

$$
H'=K^2\mathcal G+D_{\rm work}+\frac12[Y,KV]+E,
$$

with

$$
\frac12[Y,KV]=[V_+,V_-].
$$

The remainder obeys

$$
\|[Y,D_{\rm work}]\|\le\frac{4L^2}{K},\quad
\frac12\|[Y,[Y,KV]]\|\le\frac{8L^3}{K},\quad
\frac12\|[Y,[Y,D_{\rm work}]]\|\le\frac{8L^3}{K},
$$

and, since $\|H_{\rm out}\|\le3K^2L$ and $\sum_{r\ge3}(2\|Y\|)^r/r!\le(2\|Y\|)^3$,

$$
\|E\|\le\frac{212L^4}{K}\le\frac \Gamma{16}. \tag{2}
$$

The commutator $[V_+,V_-]$ preserves each eigenspace of $\mathcal G$. On the ground space $\Pi$, $V_-\Pi=0$, hence

$$
\Pi[V_+,V_-]\Pi=-\Pi V_-V_+\Pi.
$$

For $i\ne j$, $V_{-,i}V_{+,j}\Pi=0$: $V_{+,j}$ excites mediator $j$, while $V_{-,i}$ can lower only mediator $i$. Therefore

$$
\Pi V_-V_+\Pi
=
\sum_i(C_i^\dagger+D_i)(C_i+D_i^\dagger).
$$

Because $C_i$ and $D_i$ act on disjoint factors,

$$
(C_i^\dagger+D_i)(C_i+D_i^\dagger)
=
C_i^\dagger C_i+D_iD_i^\dagger+C_i^\dagger D_i^\dagger+C_iD_i.
$$

Thus the ground block of the block-diagonal operator

$$
H_{\rm block}:=K^2\mathcal G+D_{\rm work}+[V_+,V_-]
$$

is exactly

$$
\Pi H_{\rm block}\Pi
=
-\sum_i(C_i\otimes D_i+C_i^\dagger\otimes D_i^\dagger)
=
H_{\rm sh}.
$$

On $\bar\Pi$,

$$
\bar\Pi H_{\rm block}\bar\Pi
\ge
(K^2-L-2L^2)\bar\Pi.
$$

The ground block has norm at most $\|D_{\rm work}\|+\|V_-\|\|V_+\|\le L+L^2$. Since (1) gives $K^2\ge10^8L^8$, for $L\ge1$,

$$
K^2-L-2L^2>L+L^2.
$$

Hence the smallest eigenvalue of $H_{\rm block}$ is its smallest eigenvalue on $\Pi$, namely $\lambda_{\min}(H_{\rm sh})$. Combining this with (2) and unitary invariance of spectrum,

$$
\left|\lambda_{\min}(H_{\rm out})-\lambda_{\min}(H_{\rm sh})\right|
\le\frac \Gamma{16}. \tag{3}
$$

The same conclusion is immediate when $s=0$, since then $H_{\rm out}=H_{\rm sh}=0$.

Let $\eta:=\Gamma/16$, and output thresholds

$$
A_{\rm out}:=A_{\rm in}+\eta-\Omega,\qquad
B_{\rm out}:=B_{\rm in}-\eta-\Omega.
$$

Since $H_{\rm sh}=H_{\rm in}-\Omega I$, (3) gives

$$
\left|\lambda_{\min}(H_{\rm out})-
\left(\lambda_{\min}(H_{\rm in})-\Omega\right)\right|\le\eta.
$$

A YES instance has $\lambda_{\min}(H_{\rm in})\le A_{\rm in}$, hence $\lambda_{\min}(H_{\rm out})\le A_{\rm out}$. A NO instance has $\lambda_{\min}(H_{\rm in})\ge B_{\rm in}$, hence $\lambda_{\min}(H_{\rm out})\ge B_{\rm out}$. The output gap is

$$
B_{\rm out}-A_{\rm out}
=\Gamma-2\eta
=\frac{7\Gamma}{8}.
$$

As $R\ge N$ and $P_G$ is nondecreasing,

$$
B_{\rm out}-A_{\rm out}
\ge\frac{7}{8P_G(R)}
\ge\frac1{2P_G(R)}
=\frac1{P'_G(R)}.
$$

This proves a deterministic polynomial-time many-one reduction from $\mathrm{StoqLH}_k(P_B,P_G)$ to $\mathrm{StoqLH}_{k'}(P'_B,P'_G)$. The stated hardness consequence follows by composing any reduction into the bounded $k$-local source with this reduction. $\square$
<!-- hyra:end-body -->
