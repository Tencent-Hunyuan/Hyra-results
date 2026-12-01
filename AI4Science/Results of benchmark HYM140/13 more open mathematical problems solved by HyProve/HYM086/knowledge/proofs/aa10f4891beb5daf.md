# Verified proof

[Back to knowledge](../../KNOWLEDGE.md#fact-aa10f4891beb5daf)

<!-- hyra:body -->
Write $\Phi(s):=|s|s$. The statement is proved by contradiction.

First note that $\lambda_1>0$. If $w\in W^{1,3}_0(0,1)$, use its absolutely continuous representative with $w(0)=0$. For $x\in[0,1]$,

$$
|w(x)|\le \int_0^x|w'(t)|\,dt\le \|w'\|_{L^3(0,1)},
$$

so $\|w\|_{L^3(0,1)}\le \|w'\|_{L^3(0,1)}$. Hence every Rayleigh quotient is at least $1$.

Assume that $\lambda_n>\lambda_1$, $\lambda_n\to\lambda_1$, and $v_n$ satisfy the displayed weak identities, $v_n\ge0$ a.e., $v_n\not\equiv0$, and $M:=\sup_n\|v_n\|_{L^3(0,1)}<\infty$. Set $\Lambda:=\sup_n\lambda_n<\infty$. Choose the continuous representatives, still denoted $v_n$, with $v_n(0)=v_n(1)=0$. Since $v_n\ge0$ a.e. and $v_n$ is continuous, $v_n\ge0$ everywhere. Testing the weak identity with $\eta=v_n$ gives

$$
\|v_n'\|_{L^3(0,1)}^3
=
\lambda_n\|v_n\|_{L^3(0,1)}^3-\int_0^1fv_n\,dx
\le \Lambda M^3.
\tag{1}
$$

Thus, with $C:=(\Lambda M^3)^{1/3}$,

$$
\|v_n\|_{L^\infty(0,1)}\le C,
\qquad
|v_n(x)-v_n(y)|\le C|x-y|^{2/3}
\quad(0\le x,y\le1).
\tag{2}
$$

The second inequality follows from Hölder:
$|v_n(x)-v_n(y)|\le\int_x^y|v_n'|\le |x-y|^{2/3}\|v_n'\|_{L^3}$. From (2) we obtain a uniformly convergent subsequence by the following diagonal argument. Enumerate the dyadic rationals in $[0,1]$ as $q_1,q_2,\ldots$. Since $\{v_n(q_1)\}$ is bounded, choose a subsequence converging at $q_1$; from it choose a further subsequence converging at $q_2$, and continue diagonally. The diagonal sequence converges at every dyadic rational. Given $\sigma>0$, choose $m$ so that $C2^{-2m/3}<\sigma/3$, then choose $K$ so that the diagonal values differ by less than $\sigma/3$ at all points $j2^{-m}$, $0\le j\le2^m$, whenever both indices exceed $K$. For any $x$, pick such a grid point with $|x-j2^{-m}|\le2^{-m}$; the Hölder bound (2) then gives a uniform Cauchy estimate below $\sigma$. Hence, after relabelling,

$$
v_n\to v\quad\text{uniformly on }[0,1].
\tag{3}
$$

By (1), $v_n'$ is bounded in $L^3(0,1)$. Since $L^3$ is reflexive, pass to a further subsequence with $v_n'\rightharpoonup z$ weakly in $L^3$. For every $\eta\in C_c^\infty(0,1)$,

$$
\int_0^1v\eta'\,dx
=
\lim_n\int_0^1v_n\eta'\,dx
=
-\lim_n\int_0^1v_n'\eta\,dx
=
-\int_0^1z\eta\,dx.
$$

Thus $v\in W^{1,3}(0,1)$ and $v'=z$. The uniform convergence and the endpoint values $v_n(0)=v_n(1)=0$ give $v(0)=v(1)=0$, so $v\in W^{1,3}_0(0,1)$. Also $v\ge0$ in $[0,1]$, and we retain $v_n'\rightharpoonup v'$ weakly in $L^3$.

We claim that $v\not\equiv0$. If $v\equiv0$, then $\|v_n\|_{L^\infty}\to0$, hence $\|v_n\|_{L^3}\to0$. From the energy identity and $\int fv_n\ge0$,

$$
0\le \|v_n'\|_{L^3}^3\le \Lambda\|v_n\|_{L^3}^3\to0.
$$

Therefore $\||v_n'|v_n'\|_{L^{3/2}}=\|v_n'\|_{L^3}^2\to0$. Fix $\eta\in W^{1,3}_0(0,1)$. As $W^{1,3}_0(0,1)\subset C([0,1])$, $\eta$ is bounded, so $\lambda_n\int v_n^2\eta\to0$, while

$$
\left|\int_0^1 |v_n'|v_n'\eta'\,dx\right|
\le
\||v_n'|v_n'\|_{L^{3/2}}\|\eta'\|_{L^3}\to0.
$$

Passing to the limit in the weak identity gives $-\int f\eta=0$ for every $\eta\in C_c^\infty(0,1)$. Since $f\in L^2(0,1)\subset L^1_{\mathrm{loc}}(0,1)$, this forces $f=0$ a.e., contrary to $f\not\equiv0$. Hence $v\not\equiv0$.

Next we pass the equation to the limit. For $w\in W^{1,3}_0(0,1)$, define

$$
\langle A(w),\eta\rangle:=\int_0^1\Phi(w')\eta'\,dx,
\qquad
g(\eta):=\lambda_1\int_0^1v^2\eta\,dx-\int_0^1f\eta\,dx.
$$

These are continuous linear functionals on $W^{1,3}_0(0,1)$. For each fixed $\eta$, uniform convergence (3) and $\lambda_n\to\lambda_1$ give

$$
\langle A(v_n),\eta\rangle
=
\lambda_n\int_0^1v_n^2\eta\,dx-\int_0^1f\eta\,dx
\longrightarrow g(\eta),
\tag{4}
$$

because $\eta$ is bounded. The same convergence with $\eta=v_n$, using $\int fv_n\to\int fv$, gives

$$
\langle A(v_n),v_n\rangle
=
\lambda_n\int_0^1v_n^3\,dx-\int_0^1fv_n\,dx
\longrightarrow g(v).
\tag{5}
$$

Let $w\in W^{1,3}_0(0,1)$. Monotonicity of $\Phi$ gives

$$
0\le \langle A(v_n)-A(w),v_n-w\rangle.
$$

The term $\langle A(v_n),v_n-w\rangle$ converges to $g(v)-g(w)=g(v-w)$ by (4) and (5). The term $\langle A(w),v_n-w\rangle$ converges to $\langle A(w),v-w\rangle$, because $\Phi(w')\in L^{3/2}$ and $v_n'\rightharpoonup v'$ in $L^3$. Hence

$$
0\le g(v-w)-\langle A(w),v-w\rangle.
\tag{6}
$$

Take $w=v-t\eta$, where $t>0$ and $\eta\in W^{1,3}_0(0,1)$. Dividing (6) by $t$ gives

$$
0\le g(\eta)-\int_0^1\Phi(v'-t\eta')\eta'\,dx.
$$

As $t\downarrow0$, $\Phi(v'-t\eta')\to\Phi(v')$ in $L^{3/2}$: pointwise convergence is clear, and for $0<t<1$ the functions are dominated by $(|v'|+|\eta'|)^2\in L^{3/2}$. Therefore

$$
0\le g(\eta)-\langle A(v),\eta\rangle.
$$

Replacing $\eta$ by $-\eta$ yields the reverse inequality. Thus, for every $\eta\in W^{1,3}_0(0,1)$,

$$
\int_0^1\Phi(v')\eta'\,dx
=
\lambda_1\int_0^1v^2\eta\,dx-\int_0^1f\eta\,dx.
\tag{7}
$$

Testing (7) with $\eta=v$ gives

$$
\int_0^1|v'|^3\,dx
=
\lambda_1\int_0^1v^3\,dx-\int_0^1fv\,dx.
\tag{8}
$$

Since $v\not\equiv0$, the Rayleigh definition gives

$$
\int_0^1|v'|^3\,dx\ge\lambda_1\int_0^1v^3\,dx.
$$

Because $f\ge0$ and $v\ge0$, (8) also gives the reverse inequality. Consequently

$$
\int_0^1fv\,dx=0,
\qquad
\int_0^1|v'|^3\,dx
=
\lambda_1\int_0^1v^3\,dx.
\tag{9}
$$

It remains to show that $v$ is strictly positive on $(0,1)$. We shall use the scaling of the first eigenvalue on subintervals. If $I=(a,b)$, $L=b-a$, and $z\in W^{1,3}_0(I)$, put $\tilde z(t):=z(a+Lt)$. Then

$$
\int_I|z'|^3\,dx
=
L^{-2}\int_0^1|\tilde z'|^3\,dt,
\qquad
\int_I|z|^3\,dx
=
L\int_0^1|\tilde z|^3\,dt.
$$

Hence the Rayleigh quotient on $I$ equals $L^{-3}$ times the Rayleigh quotient of $\tilde z$ on $(0,1)$, and therefore

$$
\lambda_1(I)=L^{-3}\lambda_1.
\tag{10}
$$

Suppose for contradiction that $v(c)=0$ for some $c\in(0,1)$. Since $v$ is continuous and $v(0)=v(1)=0$, the restrictions $v|_{(0,c)}$ and $v|_{(c,1)}$ belong respectively to $W^{1,3}_0(0,c)$ and $W^{1,3}_0(c,1)$. Set

$$
A_-:=\int_0^cv^3\,dx,\qquad A_+:=\int_c^1v^3\,dx.
$$

Because $v\ge0$ and $v\not\equiv0$, $A_-+A_+>0$. Using (10) and the Rayleigh inequality on each subinterval,

$$
\int_0^1|v'|^3\,dx
=
\int_0^c|v'|^3\,dx+\int_c^1|v'|^3\,dx
\ge
\lambda_1c^{-3}A_-+\lambda_1(1-c)^{-3}A_+.
$$

Since $0<c<1$, $c^{-3}>1$ and $(1-c)^{-3}>1$. At least one of $A_-,A_+$ is positive, so the last display is strictly larger than $\lambda_1(A_-+A_+)=\lambda_1\int_0^1v^3\,dx$, contradicting (9). Thus $v(x)>0$ for every $x\in(0,1)$.

Finally, $\int_0^1fv\,dx=0$ from (9), while $f\ge0$ a.e. and $v>0$ on $(0,1)$. Hence $fv=0$ a.e.; because $v>0$ a.e. on $(0,1)$, this implies $f=0$ a.e., contradicting $f\not\equiv0$. The assumed bounded sequence therefore cannot exist.
<!-- hyra:end-body -->
