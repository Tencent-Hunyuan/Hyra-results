# Verified proof

[Back to knowledge](../../KNOWLEDGE.md#fact-d3bbdd1cff82ba76)

<!-- hyra:body -->
The fixed fallback instance is $y_0=(1^1,0,\varnothing,\varnothing,\varnothing,\varnothing,\varnothing,0,1)$. Its target space $\mathcal B_{0,2}(\varnothing)$ is the one-dimensional span of $|\varnothing\rangle$, its Hamiltonian is zero, and its threshold gap is $1$. Since $P'_B\ge1$ and $P'_G=2P_G\ge2$, this instance is target-promised. Hence the algorithm is total and all checks in the statement are well defined. In the rest of the proof let $x$ be source-promised; then all explicit checks pass, so the construction below is used.

Write $N:=|x|$, $J:=P_B(N)$, $G_0:=P_G(N)$, and $\Gamma:=b-a$. The self-delimited encoding and unary $n$ give $n\le N$, and the total number of list entries in $x$ is at most $N$.

First aggregate repeated hopping supports. For each unordered pair $e=\{u,v\}$ with $u<v$, let

$$
T_e:=\sum_{\ell:\,\{u_\ell,v_\ell\}=e} t_\ell ,
$$

where $L_{\rm h}=\{(u_\ell,v_\ell,t_\ell)\}_\ell$. Then $T_e\in\mathbb Q_{\ge0}$ and $\sum_e T_e\le NJ$. Let $e_1,\dots,e_s$ be the supports with $T_e>0$, in lexicographic order, and write $e_i=\{u_i,v_i\}$ with $u_i<v_i$. Thus $s\le N$. Put

$$
\eta:=\min\{\Gamma/16,1\},\qquad
\Lambda:=4N(N+1)(J+1),\qquad
K:=30000(G_0+1)\Lambda^4 .
$$

Then $K$ is a positive integer. Also $1/\eta\le16G_0$: if $\Gamma\le16$, then $1/\eta=16/\Gamma\le16G_0$; if $\Gamma>16$, then $1/\eta=1\le16G_0$.

If $s>0$, set $\theta:=\eta/(4s)$ and

$$
L:=\left\lceil\frac{4(NJ+2)}{\theta}\right\rceil .
$$

For each $i$, let $j_i$ be the largest nonnegative integer satisfying $j_i^2\le L^2T_{e_i}$, and set $q_i:=j_i/L$. Such $j_i$ can be computed by binary search using the exact rational comparison $j^2\le L^2T_{e_i}$. Its binary length is polynomial in $N$, because $j_i\le L\sqrt{T_{e_i}}\le L(NJ+1)$, while

$$
L\le \frac{4(NJ+2)}{\theta}+1
   =4(NJ+2)\frac{4s}{\eta}+1
   \le256N(NJ+2)G_0+1 .
$$

For later use, note that $q_i\le\sqrt{T_{e_i}}$, so $q_i^2\le T_{e_i}$, and

$$
0\le T_{e_i}-q_i^2
 =(\sqrt{T_{e_i}}-q_i)(\sqrt{T_{e_i}}+q_i)
 \le \frac{2\sqrt{T_{e_i}}}{L}
 \le \frac{2(NJ+1)}{L}
 \le \theta .
\tag{1}
$$

Here we used $\sqrt{T_{e_i}}\le T_{e_i}+1\le NJ+1$. If $s=0$, all sums over $i$ below are empty and there is no rational-approximation error.

Define the target instance $y$ as follows. If $s=0$, set $n':=n$ and $E':=\varnothing$. If $s>0$, set $n':=n+s$, introduce fresh labels $z_i:=n+i$, and set

$$
E':=\{\{u_i,z_i\},\{v_i,z_i\}:1\le i\le s\}.
$$

Use the same particle number $m$. Copy all scalar, one-local and two-local diagonal source terms into $L_0',L_1',L_2'$. Append $N$ zero scalar terms to $L_0'$. For each $i$, add to $L_1'$ the terms

$$
(z_i,K^2),\quad (u_i,q_i^2),\quad (v_i,q_i^2),
$$

add to $L_2'$ the term

$$
(u_i,v_i,-2q_i^2),
$$

and add to $L_{\rm h}'$ the two terms

$$
(u_i,z_i,Kq_i),\quad (v_i,z_i,Kq_i).
$$

Finally set

$$
A:=a+\eta,\qquad B:=b-\eta .
$$

This is a finite list description: $q_i^2\in\mathbb Q_{\ge0}$, $Kq_i\in\mathbb Q_{\ge0}$, and $K^2$ is an integer. The added half-edges are exactly in $E'$, so the string is syntactically valid. Zero and repeated terms are permitted.

We next identify the effective Hamiltonian. Let $\mathcal H:=\mathcal B_{m,2}(E')$. There are no edges of $E'$ between two original vertices. Hence two distinct original vertices are not adjacent in $E'$, so their graph distance is either a finite integer at least $2$ or $+\infty$. Therefore every $m$-subset of the original node set $[n]$ is a basis vector of $\mathcal H$. Since $0\le m\le n$, at least one such subset exists. Let $P$ project onto the span of those encoded states $|R\rangle$ with $R\subseteq[n]$, $|R|=m$, and put $Q:=I-P$. Then $P\ne0$, and the target nonzero-sector promise $\mathcal H\ne0$ follows immediately. Define

$$
G:=\sum_{i=1}^s n_{z_i},\qquad
V:=-\sum_{i=1}^s q_i\bigl(W_{u_i,z_i}+W_{v_i,z_i}\bigr),
$$

and

$$
D:=H_{\rm diag}+\sum_{i=1}^s q_i^2(n_{u_i}-n_{v_i})^2 ,
$$

where $H_{\rm diag}$ denotes the copied source scalar/one-local/two-local diagonal part. The constructed output is exactly

$$
H_y=K^2G+KV+D
\tag{2}
$$

on $\mathcal H$.

We verify the hypotheses of the published perturbation lemma with internal ID $1625125c60d107e9$ (F076). If $Q\ne0$, every basis state in $Q\mathcal H$ has at least one subdivision node occupied, so $G$ has eigenvalue $|R\cap\{z_i\}|\ge1$ there; hence $QGQ\ge Q$, and the assertion is vacuous when $Q=0$. Also $GP=0$. From a $P$-state, $W_{u_i,z_i}$ either annihilates the state or creates exactly one occupied subdivision node; hence $PVP=0$. The operator $D$ is diagonal, so $PDQ=0$. Each $W$, $n_a$, and $(n_u-n_v)^2$ has operator norm at most $1$. The copied diagonal part has at most $N$ terms and thus norm at most $NJ$. Moreover $\sum_iq_i^2\le\sum_iT_{e_i}\le NJ$, and

$$
\|V\|\le2\sum_iq_i\le2s(NJ+1)\le2N(NJ+1).
$$

Thus both $\|V\|$ and $\|D\|$ are at most $\Lambda$. Since $G_0\ge1$, $K\ge10^4\Lambda^4$. Let $S_{\rm aux}$ denote the reduced inverse appearing in F076, namely $S_{\rm aux}=0$ on $P\mathcal H$, $S_{\rm aux}=(QGQ|_{Q\mathcal H})^{-1}$ on $Q\mathcal H$ when $Q\ne0$, and $S_{\rm aux}=0$ when $Q=0$. F076 gives

$$
\left|\lambda_{\min}(H_y)-\lambda_{\min}(T_{\rm eff})\right|
\le\frac{300\Lambda^4}{K}
=\frac1{100(G_0+1)} ,
\tag{3}
$$

where $T_{\rm eff}=PDP-PVS_{\rm aux}VP$ on $P\mathcal H$.

We compute $T_{\rm eff}$. For a basis state $|R\rangle$ in $P\mathcal H$ and an index $i$ with $e_i=\{u,v\}$, the vector $W_{u,z_i}|R\rangle$ is nonzero exactly when $u\in R$ and $v\notin R$; in that case it is the unique basis vector with $u$ replaced by $z_i$. This is $2$-sparse precisely because $v\notin R$. Its penalty eigenvalue under $G$ is $1$, so $S_{\rm aux}$ acts as the identity on this vector. Applying the same two half-edge transfers back gives two possibilities: returning to $u$ contributes $q_i^2 n_u(1-n_v)$, while moving to $v$ contributes $q_i^2W_{uv}$. The endpoint $v$ gives the symmetric term $q_i^2 n_v(1-n_u)$. No term belonging to a different subdivision vertex can return from the intermediate state to $P\mathcal H$. Therefore, under the basis-preserving identification $P\mathcal H\simeq\mathcal B_m([n])$,

$$
PVS_{\rm aux}VP
=
\sum_{i=1}^s q_i^2\Bigl(W_{u_i,v_i}
+n_{u_i}(1-n_{v_i})+n_{v_i}(1-n_{u_i})\Bigr)
=
\sum_{i=1}^s q_i^2\Bigl(W_{u_i,v_i}+(n_{u_i}-n_{v_i})^2\Bigr).
$$

Also

$$
PDP=H_{\rm diag}+\sum_iq_i^2(n_{u_i}-n_{v_i})^2.
$$

The diagonal $q_i^2$-terms cancel, so

$$
T_{\rm eff}=H_{\rm app}:=
H_{\rm diag}-\sum_{i=1}^s q_i^2W_{u_i,v_i}.
\tag{4}
$$

Let

$$
H_x=H_{\rm diag}-\sum_{i=1}^sT_{e_i}W_{u_i,v_i}
$$

be the original source Hamiltonian, with repeated hopping terms aggregated. By (1),

$$
\|H_x-H_{\rm app}\|
\le\sum_i(T_{e_i}-q_i^2)\|W_{u_i,v_i}\|
\le s\theta
\le\frac\eta4 .
\tag{5}
$$

(The sum is zero if $s=0$.) The Rayleigh-quotient characterization gives $|\lambda_{\min}(A_0)-\lambda_{\min}(B_0)|\le\|A_0-B_0\|$ for Hermitian $A_0,B_0$ on the same nonzero finite-dimensional space: evaluate $A_0$ on a unit minimizer of $B_0$ and reverse the roles.

For the F076 error in (3), observe first that $\eta/4=\min\{\Gamma/64,1/4\}\ge1/(64G_0)$, using $\Gamma\ge1/G_0$. Also

$$
\frac1{100(G_0+1)}\le\frac1{100G_0}\le\frac1{64G_0}\le\frac\eta4 .
\tag{6}
$$

Combining (3), (4), (5) and (6) with Weyl's inequality gives

$$
|\lambda_{\min}(H_y)-\lambda_{\min}(H_x)|
\le\frac\eta4+\frac\eta4
\le\eta .
\tag{7}
$$

The threshold part is immediate from (7). If $x$ is YES, $\lambda_{\min}(H_x)\le a$, hence $\lambda_{\min}(H_y)\le a+\eta=A$. If $x$ is NO, $\lambda_{\min}(H_x)\ge b$, hence $\lambda_{\min}(H_y)\ge b-\eta=B$. Since $\eta\le\Gamma/16$,

$$
B-A=\Gamma-2\eta\ge\frac{7\Gamma}{8}>0 .
\tag{8}
$$

It remains to verify polynomial size, target promises and gap. The output contains $n'\le n+s\le2N$ nodes, $O(N)$ list terms, and the $N$ added zero scalars make $R:=|y|\ge N$. The displayed bounds on $L$ and $j_i$, together with the displayed formulas for $\Lambda$ and $K$, show that all new numerators and denominators have binary length polynomial in $N$; copied source terms already have total binary length at most $N$. Hence $R\le\operatorname{poly}(N)$ and the construction is deterministic polynomial time.

Let $J_R:=P_B(R)$ and $G_R:=P_G(R)$. Since $R\ge N$ and the fixed polynomials are nondecreasing,

$$
J\le J_R,\qquad G_0\le G_R,\qquad
\Lambda\le4(R+1)^2(J_R+1).
$$

Also

$$
K\le10^7(R+1)^8(J_R+1)^4(G_R+1),
$$

because $30000\cdot4^4<10^7$. For every $i$, $q_i^2\le T_{e_i}\le NJ\le R J_R$ and $q_i\le q_i^2+1\le(R+1)(J_R+1)$. Therefore every output term has norm at most

$$
C:=10^{14}(R+1)^{16}(J_R+1)^8(G_R+1)^2 .
\tag{9}
$$

The cost is generous enough to dominate $K^2$, $Kq_i$, $q_i^2$, $2q_i^2$, and copied source terms. The number of Hamiltonian terms in $y$ is at most $10N$, because the construction copies at most $N$ source diagonal/scalar terms, adds $N$ zero scalars, adds at most $s$ subdivision penalties, $2s$ endpoint one-body corrections, $s$ endpoint two-body corrections and $2s$ half-hoppings, with $s\le N$. Thus

$$
\|H_y\|\le10N\,C\le10R\,C .
$$

The chosen polynomial

$$
P'_B(R)=10^{20}(R+1)^{20}(P_B(R)+1)^{10}(P_G(R)+1)^4
$$

dominates both $C$ and $10R\,C$, so every produced output satisfies the termwise bound and the extra total-operator bound in the target promise.

Finally, by (8), the output gap satisfies

$$
B-A\ge\frac{7\Gamma}{8}
\ge\frac7{8G_0}
\ge\frac7{8G_R}
\ge\frac1{2G_R}
=\frac1{P'_G(R)} .
$$

This proves the syntactically valid target promise and the required reduction. The affine parameters are $\alpha=1$, $\beta=0$, and the displayed $\eta\le\Gamma/16\le\Gamma/8$, so they are F038-compatible in the sense used by this project. The cases $s=0$, $m=0$, $m=n$, scalar terms, repeated terms, zero terms and isolated original nodes are all included in the argument: for $s=0$ the sums are empty and the output is the copied diagonal plus zero padding; for boundary particle numbers $Q$ may be zero, which F076 explicitly permits; and in every case $P\ne0$ because the source syntax has $0\le m\le n$. No computation was run; all estimates are textual operator-norm and Rayleigh-quotient inequalities.
<!-- hyra:end-body -->
