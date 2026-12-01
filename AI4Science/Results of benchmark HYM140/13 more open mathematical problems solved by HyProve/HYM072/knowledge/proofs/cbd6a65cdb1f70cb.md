# Verified proof

[Back to knowledge](../../KNOWLEDGE.md#fact-cbd6a65cdb1f70cb)

<!-- hyra:body -->
Define

$$
E_0:=\lambda_{\min}(H),\qquad E_1:=\lambda_{\min}(H+LkB).
$$

Since $\langle\alpha|X|\alpha\rangle=4/5$ and $\langle\alpha|Z|\alpha\rangle=-3/5$, we have

$$
\langle\alpha|A|\alpha\rangle=-\frac45-\frac{9}{20}=-\frac54,
\qquad
\langle\Psi|LkB|\Psi\rangle=-\frac52kL.
$$

Therefore the variational principle gives

$$
E_1-E_0\le \tau-\frac52kL-E_0=D-\frac52kL. \tag{1}
$$

We next prove the target-side bound

$$
\mu_k:=\lambda_{\min}(kB+C)>-\frac52k+\frac7{20}. \tag{2}
$$

The operator $kB+C$ commutes with the swap of $u$ and $v$. The antisymmetric vector

$$
\omega:=\frac{|01\rangle-|10\rangle}{\sqrt2}
$$

satisfies $(A_u+A_v)\omega=0$ and $C\omega=-\omega$, hence $(kB+C)\omega=-\omega$. On the symmetric basis

$$
|00\rangle,\qquad s:=\frac{|01\rangle+|10\rangle}{\sqrt2},\qquad |11\rangle,
$$

the matrix of $kB+C$ is

$$
S_k=\begin{pmatrix}
1+\frac32k&-k\sqrt2&0\\
-k\sqrt2&-1&-k\sqrt2\\
0&-k\sqrt2&1-\frac32k
\end{pmatrix}.
$$

Set $\rho:=\frac52k-\frac7{20}$. The antisymmetric shifted eigenvalue is

$$
-1+\rho=\frac52k-\frac{27}{20}>0.
$$

The symmetric shifted matrix $S_k+\rho I$ has diagonal entries

$$
d_1:=4k+\frac{13}{20},\qquad
d_2:=\frac52k-\frac{27}{20},\qquad
d_3:=k+\frac{13}{20},
$$

with off-diagonal entries $-k\sqrt2$ in the two adjacent positions. Its leading principal minors are as follows. The first is $d_1>0$. The second is

$$
\Delta_2=d_1d_2-2k^2
=8k^2-\frac{151}{40}k-\frac{351}{400}.
$$

For $k\ge27$, using $k^2\ge k$,

$$
\Delta_2\ge\left(8-\frac{151}{40}\right)k-\frac{351}{400}
=\frac{169}{40}k-\frac{351}{400}>0.
$$

The third is

$$
\Delta_3=d_1(d_2d_3-2k^2)-2k^2d_3.
$$

Here

$$
d_2d_3-2k^2
=\frac12k^2+\frac{11}{40}k-\frac{351}{400},
$$

and expanding gives

$$
\Delta_3=\frac18k^2-\frac{533}{160}k-\frac{4563}{8000}.
$$

Multiplying by $8000$, we need positivity of

$$
1000k^2-26650k-4563.
$$

For $k\ge27$, $k^2\ge27k$, so

$$
1000k^2-26650k-4563
\ge27000k-26650k-4563
=350k-4563
\ge4887>0.
$$

Thus all leading principal minors of $S_k+\rho I$ are positive. Sylvester's criterion gives $S_k+\rho I\succ0$; together with the antisymmetric shift this gives $kB+C+\rho I\succ0$, which is exactly (2).

Suppose now that both displayed simulation inequalities held for some $\beta,\eta$ with $0\le\eta\le L/(8\Gamma)$. Since $\lambda_{\min}(LC)=-L$ and $\lambda_{\min}(L(kB+C))=L\mu_k$, there are errors $\varepsilon_0,\varepsilon_1$ with $|\varepsilon_i|\le\eta$ such that

$$
E_0=\beta-L+\varepsilon_0,\qquad
E_1=\beta+L\mu_k+\varepsilon_1.
$$

Subtracting and using (2) and $2\eta\le L/(4\Gamma)$,

$$
E_1-E_0
=L(\mu_k+1)+\varepsilon_1-\varepsilon_0
>
L\left(-\frac52k+\frac{27}{20}-\frac1{4\Gamma}\right)
=
L\left(-\frac52k+R_\Gamma\right). \tag{3}
$$

If $D\le R_\Gamma L$, then (1) gives

$$
E_1-E_0\le L\left(R_\Gamma-\frac52k\right),
$$

contradicting the strict inequality (3). Therefore no such $\beta,\eta$ exist under $D\le R_\Gamma L$.

Finally, active fact F134 (`1791314a8b22e9df`) applies to the same $h_\star$-graph. In F134, $m=a+b+c=|\mathcal E|$, and its $M$, $\tau$, $D$, and $T=\tau+(m+M)/2$ are exactly the quantities defined here; hence F134 proves $D\le T$. Thus $T\le R_\Gamma L$ implies $D\le R_\Gamma L$, and the same nonexistence conclusion follows under the explicit $T$-condition.
<!-- hyra:end-body -->
