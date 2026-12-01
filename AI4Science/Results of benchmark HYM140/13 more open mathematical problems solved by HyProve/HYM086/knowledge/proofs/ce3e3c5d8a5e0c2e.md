# Verified proof

[Back to knowledge](../../KNOWLEDGE.md#fact-ce3e3c5d8a5e0c2e)

<!-- hyra:body -->
Let

$$
D:=\{x\in\Omega:\nabla\phi(x)\ne0\},
$$

and put $s=|\nabla\phi|$, $n=\nabla\phi/s$ on $D$. We use the convention that the vector $|\nabla\phi|^{p-2}\nabla\phi$ is $0$ outside $D$; the gradient integrals in the statement are explicitly taken only over $D$.

First, $D$ is dense in $\Omega$. If some ball $B\Subset\Omega$ were contained in $\Omega\setminus D$, then $\nabla\phi=0$ on $B$, so $\phi\equiv c$ on $B$ for some $c>0$. Choosing $\xi\in C_c^\infty(B)$, $\xi\ge0$, with $\int_B\xi>0$, the weak equation gives

$$
0=\int_B|\nabla\phi|^{p-2}\nabla\phi\cdot\nabla\xi\,dx
=\lambda_1\int_B\phi^{p-1}\xi\,dx
=\lambda_1c^{p-1}\int_B\xi\,dx>0,
$$

a contradiction. Thus the complement of $D$ has empty interior.

Fix $h=\phi\chi\in\mathcal A_\phi$. Since $\chi\in C^1(\overline\Omega)$, it is bounded, as are $\nabla\chi$ and $\phi$. Hence $h\in C^1(\overline\Omega)$ and

$$
\nabla h=\chi\nabla\phi+\phi\nabla\chi.
$$

Also $h\in W_0^{1,p}(\Omega)$: its trace is zero because $h=\phi\chi$, and its gradient belongs to $L^p(\Omega)$ because both $\nabla\phi\in L^p(\Omega)$ and $\Omega$ has finite measure. Moreover,

$$
\int_\Omega\phi^{p-2}h^2\,dx
:=\int_\Omega\phi^p\chi^2\,dx
\le \|\chi\|_{L^\infty(\Omega)}^2\int_\Omega\phi^p\,dx<\infty.
$$

By the hypothesis defining $\mathcal A_\phi$, $\int_Ds^{p-2}|\nabla h|^2<\infty$. On $D$, for any vector $v$,

$$
|v|^2+(p-2)(n\cdot v)^2
=|v-(n\cdot v)n|^2+(p-1)(n\cdot v)^2,
$$

so, since $1<p<2$,

$$
(p-1)|v|^2\le |v|^2+(p-2)(n\cdot v)^2\le |v|^2.
$$

Therefore $\mathcal Q_\phi(h)$ is finite. Also

$$
\int_D\phi^2s^{p-2}|\nabla\chi|^2
\le 2\int_Ds^{p-2}|\nabla h|^2
  +2\int_D\chi^2s^p<\infty,
$$

because $\nabla(\phi\chi)=\chi\nabla\phi+\phi\nabla\chi$. Hence the right-hand side in the desired identity is finite as well.

The function

$$
\eta:=\phi\chi^2
$$

belongs to $C^1(\overline\Omega)$, has trace zero, and

$$
\nabla\eta=\chi^2\nabla\phi+2\phi\chi\nabla\chi\in L^p(\Omega).
$$

Thus $\eta\in W_0^{1,p}(\Omega)$. Testing the weak equation by $\eta$ yields

$$
\int_D\chi^2s^p\,dx
+2\int_D\chi\phi s^{p-2}\nabla\phi\cdot\nabla\chi\,dx
=
\lambda_1\int_\Omega\phi^p\chi^2\,dx. \tag{1}
$$

All terms in (1) are absolutely integrable: the first because $\chi$ is bounded and $\nabla\phi\in L^p$, and the cross term because

$$
|\chi\phi s^{p-2}\nabla\phi\cdot\nabla\chi|
\le \|\chi\|_\infty\|\phi\|_\infty\|\nabla\chi\|_\infty s^{p-1}
$$

and $s^{p-1}\in L^{p/(p-1)}(\Omega)$.

On $D$, write $h=\phi\chi$. Then

$$
\nabla h=\chi\nabla\phi+\phi\nabla\chi,\qquad
n\cdot\nabla h=\chi s+\phi n\cdot\nabla\chi.
$$

Consequently,

$$
\begin{aligned}
&s^{p-2}\Big(|\nabla h|^2+(p-2)(n\cdot\nabla h)^2\Big)\\
&=s^{p-2}\Big(\chi^2s^2+2\chi\phi\nabla\phi\cdot\nabla\chi+\phi^2|\nabla\chi|^2\\
&\qquad +(p-2)\big(\chi^2s^2+2\chi\phi s\,n\cdot\nabla\chi+\phi^2(n\cdot\nabla\chi)^2\big)\Big)\\
&=s^{p-2}\Big((p-1)\chi^2s^2+2(p-1)\chi\phi\nabla\phi\cdot\nabla\chi\\
&\qquad+\phi^2\big(|\nabla\chi|^2+(p-2)(n\cdot\nabla\chi)^2\big)\Big).
\end{aligned}
$$

Integrating this identity over $D$ and using (1) gives

$$
\begin{aligned}
&\int_Ds^{p-2}\Big(|\nabla h|^2+(p-2)(n\cdot\nabla h)^2\Big)\\
&=(p-1)\lambda_1\int_\Omega\phi^p\chi^2
+\int_D\phi^2s^{p-2}
\Big(|\nabla\chi|^2+(p-2)(n\cdot\nabla\chi)^2\Big).
\end{aligned}
$$

Since $\int_\Omega\phi^{p-2}h^2=\int_\Omega\phi^p\chi^2$, this is precisely the claimed identity.

The integrand on the right-hand side is nonnegative on $D$, because

$$
|v|^2+(p-2)(n\cdot v)^2
=|v-(n\cdot v)n|^2+(p-1)(n\cdot v)^2\ge0.
$$

Hence $\mathcal Q_\phi(h)\ge0$. If $\mathcal Q_\phi(h)=0$, then the right-hand integral is zero. Suppose $\nabla\chi(x_0)\ne0$ at some $x_0\in D$. Since $D$ is open and $\nabla\chi$ is continuous, there is a ball $B\Subset D$ on which $|\nabla\chi|\ge\varepsilon>0$. On $\overline B$, the functions $\phi$ and $s$ are continuous and strictly positive, so

$$
\phi^2s^{p-2}
\Big(|\nabla\chi|^2+(p-2)(n\cdot\nabla\chi)^2\Big)
\ge (p-1)\phi^2s^{p-2}|\nabla\chi|^2
$$

has a positive integral over $B$, a contradiction. Therefore $\nabla\chi=0$ at every point of $D$. By density of $D$ and continuity of $\nabla\chi$, $\nabla\chi=0$ throughout $\Omega$. As $\Omega$ is connected, $\chi$ is constant, so $h\in\operatorname{span}\{\phi\}$. Conversely, every $h=c\phi$ belongs to $\mathcal A_\phi$ and has $\chi=c$, hence $\mathcal Q_\phi(h)=0$. Thus the kernel in $\mathcal A_\phi$ is exactly $\operatorname{span}\{\phi\}$.

Finally, let $h\in C_c^1(\Omega)$ with $\int_Ds^{p-2}|\nabla h|^2<\infty$. Since $h$ vanishes on a neighbourhood of $\partial\Omega$ and $\phi>0$ with $\phi\in C^1(\overline\Omega)$, the quotient $\chi=h/\phi$, extended by $0$ near $\partial\Omega$, belongs to $C_c^1(\Omega)\subset C^1(\overline\Omega)$; also $h^2/\phi=\phi\chi^2\in C_c^1(\Omega)$. Hence $h\in\mathcal A_\phi$. The previous kernel description gives $h=c\phi$. If $c\ne0$, then $h$ is nonzero everywhere in $\Omega$, so its support is not compact in $\Omega$; therefore $c=0$ and $h=0$. The same conclusion applies to $h\in C_c^\infty(\Omega)$ satisfying the displayed finiteness condition.
<!-- hyra:end-body -->
