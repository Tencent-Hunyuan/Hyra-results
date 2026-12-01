# Verified proof

[Back to knowledge](../../KNOWLEDGE.md#fact-cf0e3e35a95deae7)

<!-- hyra:body -->
Let $M=|\mathcal L|$.  If $M=0$, then $H_R(\mathcal L)=0$, $C(\mathcal L)=0$, and all displayed inequalities are equalities at $0$.  Assume $M\ge1$ in the estimates below.

For the first upper bound, put $|+\rangle=(|0\rangle+|1\rangle)/\sqrt2$ on every work qubit.  Let $\phi$ be a normalized ground vector, to be computed now, of the two-qubit operator

$$
P_{\rm free}:=\gamma Z_aZ_b-X_aX_b-X_a-X_b .
$$

In the $X$-basis $|++\rangle,|+-\rangle,|-+\rangle,|--\rangle$, the diagonal entries of $P_{\rm free}$ are $-3,1,1,1$, and $Z_aZ_b$ couples the first and fourth coordinates and the second and third coordinates.  Thus

$$
P_{\rm free}\cong
\begin{pmatrix}
-3&0&0&\gamma\\
0&1&\gamma&0\\
0&\gamma&1&0\\
\gamma&0&0&1
\end{pmatrix}.
$$

The $2\times2$ block on $|++\rangle,|--\rangle$ has eigenvalues $-1\pm B_\gamma$, and the block on $|+-\rangle,|-+\rangle$ has eigenvalues $1\pm\gamma$.  Since $B_\gamma>\gamma$ and $B_\gamma>2$, the ground value is

$$
\lambda_{\min}(P_{\rm free})=-1-B_\gamma.
\tag{1}
$$

Take the product state with $|+\rangle$ on every work qubit and $\phi$ on every mediator pair.  In this state, on a work-to-mediator edge $(u,a)$,

$$
\langle -X_uX_a+\gamma Z_uZ_a\rangle=-\langle X_a\rangle,
$$

because $\langle X_u\rangle=1$ and $\langle Z_u\rangle=0$; similarly for $(v,b)$.  The core edge contributes the remaining terms in $P_{\rm free}$.  Hence every branch has expectation $\lambda_{\min}(P_{\rm free})=-1-B_\gamma$, and, by multiplying over all $MR$ branch copies,

$$
\lambda_{\min}(H_R(\mathcal L))\le -MR(1+B_\gamma).
\tag{2}
$$

For the second upper bound, fix a classical assignment $z_i\in\{0,1\}$ to every work label appearing in $\mathcal L$.  Consider one branch with work bits $p,q$, fresh bits $a,b$, and a product state $|z_p\rangle_p|z_q\rangle_q|\eta\rangle_{a,b}$.  The two work-mediator $X$-terms have expectation $0$, because $\langle z_p|X|z_p\rangle=\langle z_q|X|z_q\rangle=0$.  The remaining branch expectation is the quadratic form of

$$
P_{z_p,z_q}:=
\gamma(-1)^{z_p}Z_a+\gamma(-1)^{z_q}Z_b+\gamma Z_aZ_b-X_aX_b .
\tag{3}
$$

Only whether $z_p=z_q$ matters, up to swapping $a,b$.

If $z_p=0,z_q=1$, then in the computational basis $00,01,10,11$

$$
P_{\ne}=
\begin{pmatrix}
\gamma&0&0&-1\\
0&\gamma&-1&0\\
0&-1&-3\gamma&0\\
-1&0&0&\gamma
\end{pmatrix}.
$$

The block on $00,11$ has eigenvalues $\gamma\pm1$, and the block on $01,10$ has eigenvalues $-\gamma\pm A_\gamma$.  The smallest is $-\gamma-A_\gamma$: indeed

$$
(\gamma-1)-(-\gamma-A_\gamma)=2\gamma-1+A_\gamma>0,
$$

because if $\gamma\ge1/2$ this is immediate from $A_\gamma>0$, while if $\gamma<1/2$ then

$$
A_\gamma^2-(1-2\gamma)^2=4\gamma>0.
$$

The case $z_p=1,z_q=0$ is obtained by swapping $a,b$, so it has the same ground value.

If $z_p=z_q=0$, then

$$
P_{=}=
\begin{pmatrix}
3\gamma&0&0&-1\\
0&-\gamma&-1&0\\
0&-1&-\gamma&0\\
-1&0&0&-\gamma
\end{pmatrix}.
$$

The block on $00,11$ has eigenvalues $\gamma\pm A_\gamma$, and the block on $01,10$ has eigenvalues $-\gamma\pm1$.  The smallest is $-\gamma-1$, since

$$
(\gamma-A_\gamma)-(-\gamma-1)=2\gamma+1-A_\gamma>0
$$

by $A_\gamma^2=(2\gamma)^2+1<(2\gamma+1)^2$.  The case $z_p=z_q=1$ gives the same spectrum after exchanging $00$ with $11$.  Therefore

$$
\lambda_{\min}(P_{z_p,z_q})=
\begin{cases}
-\gamma-A_\gamma,& z_p\ne z_q,\\
-\gamma-1,& z_p=z_q.
\end{cases}
\tag{4}
$$

Now take the product state in which each work qubit $i$ is fixed to $z_i$, and each fresh mediator pair for a branch $(p,q)$ is in a ground vector of $P_{z_p,z_q}$.  Repetition copies are independent because their mediator pairs are fresh.  If

$$
\ell(z):=\#\{t\in[M]:z_{p_t}\ne z_{q_t}\},
$$

then by (3) and (4) the total expectation is

$$
R\bigl[\ell(z)(-\gamma-A_\gamma)+(M-\ell(z))(-\gamma-1)\bigr]
=
-R\bigl[M(\gamma+1)+\ell(z)(A_\gamma-1)\bigr].
$$

Choosing $z$ with $\ell(z)=C(\mathcal L)$ gives

$$
\lambda_{\min}(H_R(\mathcal L))
\le
-R\bigl[M(\gamma+1)+(A_\gamma-1)C(\mathcal L)\bigr].
\tag{5}
$$

Since the left side is bounded above by both right sides of (2) and (5), it is bounded above by their minimum.  Writing this as the negative of the larger positive coefficient yields the main assertion.

For the bipartite special case, $C(\mathcal L)=M$, so (5) gives $-MR(\gamma+A_\gamma)$.  Combining with (2) gives the displayed maximum.  For $\gamma=2^{1/3}>1$, one has $A_\gamma>B_\gamma$, since $A_\gamma^2-B_\gamma^2=3(\gamma^2-1)>0$; hence the coefficient $\gamma+A_\gamma$ is larger than $1+B_\gamma$, and the maximum coefficient is $\gamma+A_\gamma$.  This proves the special adjacent/repeated support statements.  When $M=0$, all relevant coefficients are multiplied by $MR=0$, so the inequalities are equalities.

No property of $C(\mathcal L)$ beyond its definition as a finite maximum is used.  The result is only a variational upper bound on the displayed finite-coupling Hamiltonian; it does not decide C012.
<!-- hyra:end-body -->
