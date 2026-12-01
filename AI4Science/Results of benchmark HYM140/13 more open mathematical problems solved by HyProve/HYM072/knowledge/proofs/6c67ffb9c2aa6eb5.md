# Verified proof

[Back to knowledge](../../KNOWLEDGE.md#fact-6c67ffb9c2aa6eb5)

<!-- hyra:body -->
Write

$$
R_0:=rI+A=\begin{pmatrix}r+\frac34&-1\\-1&r-\frac34\end{pmatrix},
\qquad
R_1:=sI+fZ=\begin{pmatrix}s+f&0\\0&s-f\end{pmatrix}.
$$

For an edge $h_{c_j,u}$, fixing $u=0$ gives $R_0$ on $c_j$, while fixing $u=1$ gives $R_1$ on $c_j$. The analogous statement holds for $h_{c_j,v}$. Thus, for one copy $c_j$, the fixed-work fibre operators are

$$
K_{00}=2R_0,\qquad
K_{01}=K_{10}=R_0+R_1,\qquad
K_{11}=2R_1.
$$

Their least eigenvalues are

$$
e_{00}=2r-\frac52,\qquad
e_{11}=2(s+f),\qquad
e_{01}=e_{10}=r+s-\nu,
$$

because $A$ has least eigenvalue $-\frac54$, $R_1$ is diagonal with $f<0$, and

$$
R_0+R_1=(r+s)I-X+\left(f+\frac34\right)Z.
$$

First note that $e_{11}$ is strictly below the other two fibre minima. We have

$$
e_{00}-e_{11}=2(r-s-f)-\frac52=2D-\frac52>0
$$

by $D>\frac54$. Also

$$
e_{01}-e_{11}=r-s-2f-\nu=D-f-\nu=\Delta.
$$

To see $\Delta>0$, use $D>\frac54$ to get

$$
\Delta>\frac54-f-\nu.
$$

Both $\frac54-f$ and $\nu$ are positive, and

$$
\left(\frac54-f\right)^2-\nu^2
=
\left(\frac54-f\right)^2-\left(1+\left(f+\frac34\right)^2\right)
=
-4f>0.
$$

Hence $\frac54-f>\nu$, so $\Delta>0$. Likewise

$$
\delta=\frac25\left(D+\frac34\right)>\frac25\left(\frac54+\frac34\right)=\frac45>0.
$$

Every edge in $H_R$ has fresh first factor, so $H_R$ is block diagonal with respect to the computational basis of $u,v$. Since the $R$ fresh factors are independent copies,

$$
E_0:=\lambda_{\min}(H_R)=R e_{11},
$$

also for $R=0$. For later use put

$$
\Theta:=e_{00}-e_{11}=2D-\frac52>0,\qquad
\Gamma:=R\Delta.
$$

Then the sector lower bounds are

$$
E_{11}=E_0,\qquad
E_{01}=E_{10}=E_0+\Gamma,\qquad
E_{00}=E_0+R\Theta. \tag{1}
$$

We now treat the first rate regime, $R\le L/\delta$. Let

$$
B:=A_u+A_v,\qquad
E_B:=\lambda_{\min}(H_R+LB).
$$

Let $\alpha=(|0\rangle+2|1\rangle)/\sqrt5$, so $A\alpha=-\frac54\alpha$, $\langle\alpha|X|\alpha\rangle=\frac45$, and $\langle\alpha|Z|\alpha\rangle=-\frac35$. Let $\phi:=\alpha_u\otimes\alpha_v$, and let $\xi:=|0\rangle^{\otimes R}$. For one fresh copy fixed by $\xi$, the edge $h_{c_j,u}$ contributes the diagonal operator on $u$ with values $r+\frac34$ at $u=0$ and $s+f$ at $u=1$. Hence its expectation in $\phi\otimes\xi$ is

$$
\frac15\left(r+\frac34\right)+\frac45(s+f).
$$

The same value is contributed by $h_{c_j,v}$. Subtracting the no-port energy $2(s+f)$ of that copy gives

$$
2\left(\frac15\left(r+\frac34\right)+\frac45(s+f)-(s+f)\right)
=
\frac25\left(r-s-f+\frac34\right)
=
\delta .
$$

Also $\langle\phi|LB|\phi\rangle=-\frac52L$. Therefore the variational principle gives

$$
E_B-E_0\le \delta R-\frac52L. \tag{2}
$$

We need one elementary lower bound for the target two-A operator. Let

$$
G:=B+C=A_u+A_v+Z_uZ_v,\qquad
m:=\lambda_{\min}(G).
$$

The antisymmetric vector $(|01\rangle-|10\rangle)/\sqrt2$ has eigenvalue $-1$ for $G$. On the ordered symmetric basis

$$
|00\rangle,\qquad
s_{01}:=\frac{|01\rangle+|10\rangle}{\sqrt2},\qquad
|11\rangle,
$$

the matrix of $G$ is

$$
S=\begin{pmatrix}
\frac52&-\sqrt2&0\\
-\sqrt2&-1&-\sqrt2\\
0&-\sqrt2&-\frac12
\end{pmatrix}.
$$

Thus $S+\frac{49}{20}I$ has matrix

$$
\begin{pmatrix}
\frac{99}{20}&-\sqrt2&0\\
-\sqrt2&\frac{29}{20}&-\sqrt2\\
0&-\sqrt2&\frac{39}{20}
\end{pmatrix}.
$$

Its leading principal minors are

$$
\frac{99}{20}>0,\qquad
\frac{99\cdot29}{400}-2=\frac{2071}{400}>0,
$$

and

$$
\frac{99\cdot29\cdot39}{8000}
-2\left(\frac{99}{20}+\frac{39}{20}\right)
=
\frac{1569}{8000}>0.
$$

By Sylvester's criterion $S+\frac{49}{20}I$ is positive definite, while the shifted antisymmetric eigenvalue is $-1+\frac{49}{20}=\frac{29}{20}>0$. Therefore

$$
m>-\frac{49}{20}. \tag{3}
$$

Assume the four inequalities displayed in the statement hold, and apply them to the A-lists $\varnothing$ and $(u,v)$. There are errors $\varepsilon_0,\varepsilon_B$ with $|\varepsilon_0|,|\varepsilon_B|\le\eta$ such that

$$
E_0=\beta+\lambda_{\min}(LC)+\varepsilon_0=\beta-L+\varepsilon_0,
$$


$$
E_B=\beta+\lambda_{\min}(LG)+\varepsilon_B=\beta+Lm+\varepsilon_B.
$$

Since $2\eta\le L/68$, inequalities (3) imply

$$
E_B-E_0
=
L(m+1)+\varepsilon_B-\varepsilon_0
>
L\left(-\frac{29}{20}\right)-\frac{L}{68}
=
-\frac{249}{170}L. \tag{4}
$$

If $R\le L/\delta$, then (2) gives

$$
E_B-E_0\le L-\frac52L=-\frac32L=-\frac{255}{170}L,
$$

contradicting (4). This proves the statement in the small-rate regime.

It remains to treat the second rate regime, $R\Delta\ge3L$. Let

$$
F:=\lambda_{\min}(H_R+LA_u).
$$

Both $H_R$ and $A_u$ commute with $Z_v$, so condition on the value of $v$.

First take $v=1$. Write a normalized vector in this block as $\psi_1+\psi_0$, where $\psi_1$ is supported on $u=1$, $\psi_0$ on $u=0$, and put $\omega_i:=\|\psi_i\|$, so $\omega_1^2+\omega_0^2=1$. The diagonal part of $LA_u$ contributes $-\frac34L\omega_1^2+\frac34L\omega_0^2$, and the flip part $-LX_u$ contributes a real number bounded below by $-2L\omega_1\omega_0$. Using (1),

$$
\langle\psi|(H_R+LA_u-E_0)|\psi\rangle
\ge
-\frac34L\omega_1^2+\left(\Gamma+\frac34L\right)\omega_0^2-2L\omega_1\omega_0.
$$

The right side is at least the least eigenvalue of

$$
L\begin{pmatrix}
-\frac34&-1\\
-1&\Gamma/L+\frac34
\end{pmatrix}.
$$

Writing $x:=\Gamma/L$ and $Y:=x/2+\frac34$, that least eigenvalue equals

$$
L\,g(x),\qquad
g(x):=\frac x2-\sqrt{Y^2+1}
=
-\frac34-\left(\sqrt{Y^2+1}-Y\right).
$$

If $x\ge3$, then $Y\ge\frac94$, and

$$
\sqrt{Y^2+1}-Y=\frac1{\sqrt{Y^2+1}+Y}<\frac1{2Y}\le\frac29.
$$

Therefore every $v=1$ Rayleigh quotient of $H_R+LA_u-E_0$ is strictly larger than

$$
L\left(-\frac34-\frac29\right)=-\frac{35}{36}L. \tag{5}
$$

Now take $v=0$, with the analogous decomposition and weights $\omega_1,\omega_0$. By (1), the $u=1$ sector is at least $E_0+\Gamma$, and the $u=0$ sector is at least $E_0+R\Theta$. Hence

$$
\langle\psi|(H_R+LA_u-E_0)|\psi\rangle
\ge
\left(\Gamma-\frac34L\right)\omega_1^2+
\left(R\Theta+\frac34L\right)\omega_0^2
-2L\omega_1\omega_0.
$$

Since $x\ge3$ implies $\Gamma\ge3L$, and $R>0$ here gives $R\Theta>0$, the two diagonal coefficients are at least $\frac94L$ and strictly larger than $\frac34L$. Using $2\omega_1\omega_0\le1$, this Rayleigh quotient is strictly larger than

$$
\frac34L-L=-\frac14L>-\frac{35}{36}L. \tag{6}
$$

Together (5) and (6) give

$$
F-E_0>-\frac{35}{36}L. \tag{7}
$$

For the comparison operator with one A occurrence, condition on an eigenvalue $z\in\{\pm1\}$ of $Z_v$. On $u$ the operator is

$$
A_u+zZ_u=-X+\left(\frac34+z\right)Z,
$$

whose least eigenvalue is $-\sqrt{1+(\frac34+z)^2}$. The smaller of the two values is

$$
t:=-\frac{\sqrt{65}}4.
$$

Thus $\lambda_{\min}(L(A_u+C))=Lt$. Applying the assumed inequalities to the A-lists $\varnothing$ and $(u)$ gives errors $\varepsilon_0,\varepsilon_1$ with $|\varepsilon_i|\le\eta$ and

$$
E_0=\beta-L+\varepsilon_0,\qquad
F=\beta+Lt+\varepsilon_1.
$$

Therefore

$$
F-E_0
=
L(t+1)+\varepsilon_1-\varepsilon_0
\le
L\left(1-\frac{\sqrt{65}}4\right)+\frac{L}{68}. \tag{8}
$$

We claim the right side of (8) is strictly below $-\frac{35}{36}L$. This is equivalent to

$$
\sqrt{65}>
4\left(1+\frac1{68}+\frac{35}{36}\right)
=
\frac{1216}{153}.
$$

The inequality holds because

$$
1216^2=1478656<1521585=65\cdot153^2.
$$

Thus (8) forces $F-E_0<-\frac{35}{36}L$, contradicting (7). This proves the statement in the large-rate regime.

In the small-rate regime the two A-lists $\varnothing$ and $(u,v)$ already contradict the required bound; in the large-rate regime the two A-lists $\varnothing$ and $(u)$ already contradict it. Hence no single $L,\beta,\eta$ with $\eta\le L/136$ can satisfy the four-list test in either displayed regime.

<!-- hyra:end-body -->
