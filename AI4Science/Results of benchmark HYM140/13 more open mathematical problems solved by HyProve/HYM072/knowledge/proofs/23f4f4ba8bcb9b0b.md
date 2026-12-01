# Verified proof

[Back to knowledge](../../KNOWLEDGE.md#fact-23f4f4ba8bcb9b0b)

<!-- hyra:body -->
Proof. Use the convention $Z|0\rangle=|0\rangle$ and $Z|1\rangle=-|1\rangle$. Put

$$
U_0:=\begin{pmatrix}3/2&-1\\-1&0\end{pmatrix},\qquad
U_1:=\begin{pmatrix}-1&0\\0&10\end{pmatrix}.
$$

For an edge $(c,u)$ with fresh first factor, fixing $u=0$ leaves $U_0$ on $c$, and fixing $u=1$ leaves $U_1$ on $c$. Hence, for one fresh qubit $c_j$ carrying the two edges $(c_j,u),(c_j,v)$, the least energies in the four fixed-work sectors are

$$
e_{11}=-2,\qquad e_{00}=-1,\qquad
e_{01}=e_{10}=e:=\frac{21-\sqrt{377}}4 .
$$

Let

$$
\Delta:=e-e_{11}=e+2=\frac{29-\sqrt{377}}4 .
$$

Since $\sqrt{377}<20$, we have $\Delta>9/4$, and since $\sqrt{377}<29$, we have $\Delta>0$. The Hamiltonian $H_R$ preserves the work computational basis, and the $R$ fresh qubits are independent in each fixed-work sector. Therefore

$$
E_0:=\lambda_{\min}(H_R)=-2R,
$$

including $R=0$, with sector lower bounds

$$
(1,1):E_0,\qquad (0,1),(1,0):E_0+R\Delta,\qquad (0,0):E_0+R. \tag{1}
$$

We shall also need the trial gap $D$ from F145. Let

$$
\alpha_0:=\frac{|0\rangle+2|1\rangle}{\sqrt5},\qquad
\Psi:=\alpha_0{}_u\otimes\alpha_0{}_v\otimes|0\rangle^{\otimes F},
\qquad
\tau:=\langle\Psi|H_R|\Psi\rangle,\qquad
D:=\tau-\lambda_{\min}(H_R).
$$

Here $\langle\alpha_0|Z|\alpha_0\rangle=-3/5$. If the first endpoint of an edge is fixed to $0$, the diagonal operator left on the second endpoint is $\operatorname{diag}(3/2,-1)=\frac14I+\frac54Z$, whose expectation in $\alpha_0$ is $-1/2$. There are $2R$ such edges, so $\tau=-R$. Together with $\lambda_{\min}(H_R)=-2R$, this gives

$$
D=R. \tag{2}
$$

Split into two cases.

**Case 1: $R\le L$.** Instantiate F145 with the present graph $H_R$, the present $L$, $\Gamma=17$, and $k=27$. It uses the same $B=A_u+A_v$ and $C=Z_uZ_v$ as here, and its threshold is

$$
R_{17}=\frac{27}{20}-\frac1{4\cdot17}=\frac{227}{170}>1.
$$

By (2), $D=R\le L<R_{17}L$. F145 says that for this $H_R$ no real $\beta,\eta$ with $0\le\eta\le L/(8\cdot17)=L/136$ can satisfy the empty-list inequality and the repeated-list inequality

$$
\left|\lambda_{\min}(H_R)-\bigl(\beta+\lambda_{\min}(LC)\bigr)\right|\le\eta,
$$


$$
\left|\lambda_{\min}(H_R+27LB)
-\bigl(\beta+\lambda_{\min}(L(27B+C))\bigr)\right|\le\eta.
$$

Thus they cannot satisfy all three displayed inequalities in the statement.

**Case 2: $R>L$.** We show that the empty-list and one-$A_u$ inequalities alone are impossible. Put

$$
F:=\lambda_{\min}(H_R+LA_u).
$$

The target values are

$$
\lambda_{\min}(LC)=-L,\qquad
\lambda_{\min}(L(A_u+C))=-\frac{\sqrt{65}}4L. \tag{3}
$$

The first identity is immediate. For the second, condition on $v$. If $v=0$, the operator on $u$ is $-X_u+\frac74Z_u$, with least eigenvalue $-\sqrt{65}/4$. If $v=1$, it is $-X_u-\frac14Z_u$, with least eigenvalue $-\sqrt{17}/4$. Since $\sqrt{65}>\sqrt{17}$, the smaller conditioned value is $-\sqrt{65}/4$.

First prove the lower bound

$$
F-E_0>-L. \tag{4}
$$

Both $H_R$ and $LA_u$ commute with $Z_v$, so consider the two $v$-blocks.

For $v=1$, write a normalized vector as $\psi_1+\psi_0$, where $\psi_1$ is supported on $u=1$, $\psi_0$ on $u=0$, and let $s:=\|\psi_1\|$, $t:=\|\psi_0\|$. Using (1), the diagonal part of $LA_u=L(-X_u+\frac34Z_u)$ equals $-3L/4$ on $u=1$ and $+3L/4$ on $u=0$, and the flip part $-LX_u$ has matrix element of magnitude at most $Lst$. Thus

$$
\langle\psi|(H_R+LA_u-E_0)|\psi\rangle
\ge
-\frac34Ls^2+\left(R\Delta+\frac34L\right)t^2-2Lst.
$$

Set $x:=R\Delta/L$. The minimum over $s,t\ge0$, $s^2+t^2=1$, is

$$
L g(x),\qquad
g(x):=\frac x2-\sqrt{\left(\frac x2+\frac34\right)^2+1}.
$$

Since $R>L$ and $\Delta>9/4$, we have $x>9/4$. For $x>9/4$,

$$
\left(\frac x2+\frac34\right)^2+1
<
\left(\frac x2+1\right)^2,
$$

because the difference of the right side and left side is $x/4-9/16>0$. Hence $g(x)>-1$, so the $v=1$ block is strictly above $E_0-L$.

For $v=0$, with the same notation $s=\|\psi_{u=1}\|$, $t=\|\psi_{u=0}\|$, (1) gives

$$
\langle\psi|(H_R+LA_u-E_0)|\psi\rangle
\ge
\left(R\Delta-\frac34L\right)s^2+\left(R+\frac34L\right)t^2-2Lst.
$$

Since $R>L$ and $\Delta>9/4$,

$$
R\Delta-\frac34L>\frac32L,\qquad
R+\frac34L>\frac74L.
$$

Using $2st\le1$, this $v=0$ Rayleigh quotient is at least

$$
\min\left\{R\Delta-\frac34L,\ R+\frac34L\right\}-L
>\frac12L>0.
$$

Thus the $v=0$ block is strictly above $E_0$, and the $v=1$ block is strictly above $E_0-L$. Therefore (4) holds.

Now suppose the empty-list and one-$A_u$ inequalities were satisfied by some $\beta,\eta$ with $0\le\eta\le L/136$. Using (3), write

$$
E_0=\beta-L+\varepsilon_0,\qquad
F=\beta-\frac{\sqrt{65}}4L+\varepsilon_1,
\qquad |\varepsilon_0|,|\varepsilon_1|\le\eta.
$$

Then

$$
F-E_0
=
L\left(1-\frac{\sqrt{65}}4\right)+\varepsilon_1-\varepsilon_0
\le
L\left(1-\frac{\sqrt{65}}4\right)+2\eta
\le
L\left(1-\frac{\sqrt{65}}4+\frac1{68}\right).
$$

Since

$$
\left(\frac{137}{17}\right)^2=\frac{18769}{289}<\frac{18785}{289}=65,
$$

we have $\sqrt{65}>137/17=8+1/17$. Therefore

$$
1-\frac{\sqrt{65}}4+\frac1{68}<-1.
$$

The inequalities would force $F-E_0<-L$, contradicting (4). Hence the empty-list and one-$A_u$ inequalities cannot both hold.

The two cases $R\le L$ and $R>L$ exhaust all $R\ge0$, so no $\beta,\eta$ with $0\le\eta\le L/136$ satisfy all three displayed inequalities.
<!-- hyra:end-body -->
