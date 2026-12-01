# Verified proof

[Back to knowledge](../../KNOWLEDGE.md#fact-61bd52eccb4ebd03)

<!-- hyra:body -->
Proof. We first describe and analyze one normalization round for an arbitrary input convention $(U,V)$. Let the input be $x=(1^n,(S_t,H_t)_{t=1}^M,A_{\rm in},B_{\rm in})$ of binary length $N$, Hamiltonian $H_x=\sum_tH_t$, gap $\Gamma=B_{\rm in}-A_{\rm in}>0$, and assume the input promise $\|H_t\|\le U(N)$ and $\Gamma\ge1/V(N)$. Fix $C_3:=4^3=64$, put $B_{\rm bd}:=U(N)$, $B_0:=2(B_{\rm bd}+1)$, and set

$$
\epsilon:=\Gamma/64,\qquad
L:=10^4C_3(N+1)(B_{\rm bd}+1)^2,\qquad
K:=\left\lceil10^5L^4\left(1+\epsilon^{-1}\right)\right\rceil .
$$

For later reference note that on promised inputs $1/\epsilon=64/\Gamma\le64V(N)$, so $K$ has polynomial bit length.

For each term with $|S_t|\le2$, keep $H_t$ unchanged and call such terms low terms. For each term with $|S_t|=3$, define

$$
\omega_t:=\max\{0,\lceil\max_{z\in\{0,1\}^{S_t}}\langle z|H_t|z\rangle\rceil\},
\qquad R_t:=H_t-\omega_t I .
$$

Keep $\omega_t I$ as a zero-local low term and process $R_t$. Since $\|H_t\|\le B_{\rm bd}$, every matrix entry of $R_t$ has absolute value at most $2B_{\rm bd}+1\le B_0$, $0\le\omega_t\le B_{\rm bd}+1$, and every entry of $R_t$ is nonpositive. Thus $H_x=\Omega I+\sum_{|S_t|\le2}H_t+\sum_{|S_t|=3}R_t$, where $\Omega I$ denotes the sum of the kept scalar terms.

We decompose each $R_t$. Write each diagonal entry as $-w|r\rangle\langle r|$ with $w\ge0$. Choose any two-element set $\mathcal A\subset S_t$, write $r=(\xi,\eta)$ according to $S_t=\mathcal A\sqcup\mathcal B$, and set $C:=(w/2)|\xi\rangle\langle\xi|$, $D:=|\eta\rangle\langle\eta|$. For an off-diagonal pair $r<s$ with entry $-w$, $w>0$, let $\Delta(r,s)\subseteq S_t$ be the coordinates on which $r,s$ differ. Choose a two-element set $\mathcal A\subset S_t$ containing $\Delta(r,s)$ if $|\Delta(r,s)|\le2$, and choose any two elements of $\Delta(r,s)$ if $|\Delta(r,s)|=3$; again write $S_t=\mathcal A\sqcup\mathcal B$ and $r=(\xi,\eta)$, $s=(\xi',\eta')$. Set $C:=w|\xi\rangle\langle\xi'|$, $D:=|\eta\rangle\langle\eta'|$. In both cases

$$
C\otimes D+C^\dagger\otimes D^\dagger
$$

is precisely the selected entry of $-R_t$, $C,D$ have nonnegative entries, $C^\dagger C$ and $DD^\dagger$ are diagonal, and $\|C\|,\|D\|\le B_0$. Omitting zero entries, relabel all pairs as $i=1,\dots,s$. Since a three-qubit matrix has $8+28<64$ diagonal-plus-unordered-pair entries and $M\le N$, we have $s\le C_3N$.

Introduce fresh mediator qubits $m_1,\dots,m_s$, set $n':=\max\{N,n+s\}$, and add isolated qubits if necessary. Write $\sigma_i^\pm$ for $|1\rangle\langle0|_{m_i}$ and $|0\rangle\langle1|_{m_i}$, define

$$
\mathcal G:=\sum_{i=1}^s|1\rangle\langle1|_{m_i},\quad
D_{\rm work}:=\sum_{i=1}^s(C_i^\dagger C_i+D_iD_i^\dagger),
$$


$$
V_+:=-\sum_i(C_i+D_i^\dagger)\sigma_i^+,\quad
V_-:=-\sum_i(C_i^\dagger+D_i)\sigma_i^-,\quad
V:=V_++V_- .
$$

Let $W_0$ be the sum of all kept low terms, including the scalars $\omega_tI$, and put $W:=W_0+D_{\rm work}$. Output

$$
H_{\rm out}:=K^2\mathcal G+W+KV
$$

and thresholds $A_{\rm out}:=A_{\rm in}+\epsilon$, $B_{\rm out}:=B_{\rm in}-\epsilon$. This is a legal $\mathrm{StoqLH}_3$ instance: every displayed term has support at most three, and every off-diagonal matrix entry is nonpositive.

Let $R$ denote the output binary length. Because $n'\ge N$, $R\ge N$. We next check the quantitative bounds. The kept low terms have total norm at most $N B_{\rm bd}+N(B_{\rm bd}+1)\le2N(B_{\rm bd}+1)$. Also $s\le C_3N$, $\|\mathcal G\|=s$, $\|D_{\rm work}\|\le2sB_0^2$, and $\|V_\pm\|\le2sB_0$. Hence

$$
\max\{\|\mathcal G\|,\|W\|,\|V\|,\|V_\pm\|\}\le L .
$$

Since $K\ge10^5L^4$, one also has $K\ge B_0$ and $K^2\ge L$. For promised inputs,

$$
K\le2\cdot10^5L^4(1+\epsilon^{-1})
\le128\cdot10^5L^4(V(N)+1).
$$

Using the displayed definition of $L$, $R\ge N$ and monotonicity of $U,V$,

$$
K^2\le10^{50}C_3^8(R+1)^8(U(R)+1)^{16}(V(R)+1)^2
=\Phi_B(U,V)(R).
$$

Therefore every output local term has norm at most $\Phi_B(U,V)(R)$. The output gap is

$$
B_{\rm out}-A_{\rm out}=\Gamma-2\epsilon=\frac{31}{32}\Gamma
\ge\frac1{2V(R)}=\frac1{\Phi_G(U,V)(R)} .
$$

All data are produced by rational arithmetic on polynomial-bit values, and the number of terms and mediators is $O(N)$; if $s=0$ the same conclusion is immediate with $H_{\rm out}=H_x$. Hence the one-round output is a legal instance of $\mathrm{StoqLH}_3(\Phi_B(U,V),\Phi_G(U,V))$.

We now prove the spectral estimate for this round. Let $\Pi$ project all mediators onto $|0\rangle$ and $\bar\Pi:=I-\Pi$. Since $C_i,D_i$ commute with $\mathcal G$, $[\mathcal G,V_+]=V_+$ and $[\mathcal G,V_-]=-V_-$. Set

$$
Y:=K^{-1}(V_+-V_-).
$$

Then $\|Y\|\le2L/K\le1/2$ and $[Y,K^2\mathcal G]=-KV$. By the Baker--Campbell--Hausdorff expansion,

$$
e^YH_{\rm out}e^{-Y}
=
K^2\mathcal G+W+[V_+,V_-]+E,
$$

where

$$
E=[Y,W]+\frac12[Y,[Y,KV]]+\frac12[Y,[Y,W]]+R_{\ge3}.
$$

The commutator identity $\frac12[Y,KV]=[V_+,V_-]$ was used. The terms in $E$ obey

$$
\|[Y,W]\|\le\frac{4L^2}{K},\quad
\frac12\|[Y,[Y,KV]]\|\le\frac{8L^3}{K},\quad
\frac12\|[Y,[Y,W]]\|\le\frac{8L^3}{K},
$$

and $\|H_{\rm out}\|\le3K^2L$, $\sum_{r\ge3}(2\|Y\|)^r/r!\le(2\|Y\|)^3$, so

$$
\|E\|\le\frac{4L^2}{K}+\frac{16L^3}{K}+\frac{192L^4}{K}
\le\frac{212L^4}{K}\le\epsilon .
\tag{1}
$$

The last inequality follows from the definition of $K$: if $\epsilon\le1$ then $K\ge10^5L^4/\epsilon$, while if $\epsilon>1$ then $K\ge10^5L^4$; in both cases $212L^4/K\le\epsilon$.

Let

$$
H_{\rm block}:=K^2\mathcal G+W+[V_+,V_-].
$$

This operator is block diagonal for $\Pi,\bar\Pi$. On $\Pi$, $V_-\Pi=0$, and for $i\ne j$, $V_{-,i}V_{+,j}\Pi=0$ because $V_{+,j}$ excites mediator $j$ while $V_{-,i}$ can lower only mediator $i$. Therefore

$$
\Pi[V_+,V_-]\Pi=-\sum_i(C_i^\dagger+D_i)(C_i+D_i^\dagger).
$$

Since $C_i$ and $D_i$ act on disjoint tensor factors,

$$
(C_i^\dagger+D_i)(C_i+D_i^\dagger)
=
C_i^\dagger C_i+D_iD_i^\dagger+C_i^\dagger D_i^\dagger+C_iD_i .
$$

The first two summands are exactly $D_{\rm work}$; the last two are the entries selected in $R_t$. Hence

$$
\Pi H_{\rm block}\Pi
=
W_0-\sum_i(C_i\otimes D_i+C_i^\dagger\otimes D_i^\dagger)
=
H_x .
\tag{2}
$$

On $\bar\Pi$, using $\bar\Pi\mathcal G\bar\Pi\ge\bar\Pi$,

$$
\bar\Pi H_{\rm block}\bar\Pi
\ge
(K^2-L-2L^2)\bar\Pi .
\tag{3}
$$

The right side is larger than $L\cdot\bar\Pi$. By the source promise, $\|H_x\|\le M U(N)\le N B_{\rm bd}\le L$. Thus the smallest eigenvalue of $H_{\rm block}$ equals $\lambda_{\min}(H_x)$. Combining this with (1) and unitary invariance of spectrum gives

$$
\left|\lambda_{\min}(H_{\rm out})-\lambda_{\min}(H_x)\right|\le\epsilon .
\tag{4}
$$

For source YES, $\lambda_{\min}(H_x)\le A_{\rm in}$, so $\lambda_{\min}(H_{\rm out})\le A_{\rm out}$; for source NO, $\lambda_{\min}(H_x)\ge B_{\rm in}$, so $\lambda_{\min}(H_{\rm out})\ge B_{\rm out}$. This completes the one-round reduction.

We also record the combinatorial effect of one round. A three-local term in the output can only arise from $-K(C_i\sigma_i^++C_i^\dagger\sigma_i^-)$. If the corresponding selected input entry was diagonal, then $C_i$ is diagonal and the new three-local matrix element has Hamming distance $1$. If the selected input entry connected strings of Hamming distance $d\ge1$, the chosen set $\mathcal A$ contains $\min\{d,2\}$ differing coordinates, so $C_i$ has Hamming distance $\min\{d,2\}$, and the new three-local element has Hamming distance $\min\{d,2\}+1$. Thus every three-local Hamming distance $d\in\{0,1,2,3\}$ is replaced by $\min\{d,2\}+1$. After three rounds the value is $3$ in all cases.

Now return to the theorem. Define $\Phi_B,\Phi_G$ as in the statement and recursively set $P_B^{[0]}:=P_B$, $P_G^{[0]}:=P_G$,

$$
P_B^{[r]}:=\Phi_B(P_B^{[r-1]},P_G^{[r-1]}),\qquad
P_G^{[r]}:=\Phi_G(P_G^{[r-1]}),\qquad r=1,2,3.
$$

Apply the one-round construction three times, each time with the current input convention $(P_B^{[r-1]},P_G^{[r-1]})$ and its output convention $(P_B^{[r]},P_G^{[r]})$. Each application uses $\epsilon_{r-1}:=\Gamma_{r-1}/64$, where $\Gamma_{r-1}$ is the current threshold gap, and replaces thresholds by $A_r=A_{r-1}+\epsilon_{r-1}$, $B_r=B_{r-1}-\epsilon_{r-1}$. Hence $\Gamma_r=(31/32)\Gamma_{r-1}$. From (4) and induction, if $E_3:=\epsilon_0+\epsilon_1+\epsilon_2$, then

$$
\left|\lambda_{\min}(H_3)-\lambda_{\min}(H_0)\right|\le E_3,\quad
A_3=A_0+E_3,\quad B_3=B_0-E_3 .
$$

In particular $\Gamma_3=\Gamma_0-2E_3=(31/32)^3\Gamma_0$. Therefore source YES maps to target YES and source NO maps to target NO. If $N_3$ is the final binary length, then $N_3\ge N$ at every round, and

$$
\Gamma_3\ge\frac12\Gamma_0
\ge\frac1{2P_G(N)}
\ge\frac1{8P_G(N_3)}
=\frac1{P_G^{[3]}(N_3)} ,
$$

so the final instance satisfies the target gap promise. The one-round legality bounds show by induction that all final local terms obey the $P_B^{[3]}$ bound.

Finally, after three rounds every three-local term has Hamming distance $3$, by the combinatorial observation above. Such a term is $-\kappa(|r\rangle\langle s|+|s\rangle\langle r|)$ with $r,s\in\{0,1\}^{\{u,v,w\}}$ and $r_j\ne s_j$ for each of the three coordinates $u,v,w$. For each coordinate choose $\alpha_j=+$ if $r_j=0,s_j=1$, and $\alpha_j=-$ if $r_j=1,s_j=0$. Then $|r\rangle\langle s|=\sigma_u^{\alpha_1}\sigma_v^{\alpha_2}\sigma_w^{\alpha_3}$ and $|s\rangle\langle r|$ is its adjoint. Thus the final instance has exactly the syntax of $\mathrm{TL}_3(P_B^{[3]},P_G^{[3]})$. Since three fixed polynomial-time rounds are used and all constructed integers and rationals have polynomial bit length on source-promised inputs, the composite map is a deterministic polynomial-time many-one reduction. $\square$
<!-- hyra:end-body -->
