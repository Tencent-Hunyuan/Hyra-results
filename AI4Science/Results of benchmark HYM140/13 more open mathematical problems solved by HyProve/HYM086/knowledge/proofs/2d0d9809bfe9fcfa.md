# Verified proof

[Back to knowledge](../../KNOWLEDGE.md#fact-2d0d9809bfe9fcfa)

<!-- hyra:body -->
Let

$$
a:=u^+,\qquad s:=u^-,\qquad E:=\{u>0\},\qquad Z:=\{u=0\}.
$$

By active fact F070, $a\in W^{1,p}_0(\Omega)$, $\nabla a=1_E\nabla u$ a.e., and $\nabla a=0$ a.e. on $\Omega\setminus E$.

Fix $\chi\in W^{1,p}_0(\Omega)\cap L^\infty(\Omega)$. All integrals below are finite. Indeed, $a^{p-1}\chi\in L^1(\Omega)$ because $a^{p-1}\in L^{p'}(\Omega)$ and $\chi\in L^p(\Omega)$. Also $|\nabla a|^{p-2}\nabla a\in L^{p'}(\Omega)$ and $\nabla\chi\in L^p(\Omega)$. For the forcing term, write $f=f_0+f_1$ with $f_0\in L^{p'}(\Omega)$ and $f_1\in L^\gamma(\Omega)$. Then $f_0\chi\in L^1(\Omega)$. Active fact F067 applied with the open set $D=\Omega$ gives $\chi\in L^{\gamma'}(\Omega)$, so $f_1\chi\in L^1(\Omega)$. Thus $f\chi\in L^1(\Omega)$.

For $\varepsilon>0$, define the Lipschitz function

$$
H_\varepsilon(t):=
\begin{cases}
0,&t\le0,\\
t/\varepsilon,&0<t<\varepsilon,\\
1,&t\ge\varepsilon.
\end{cases}
$$

By F070, $H_\varepsilon(a)\in W^{1,p}_0(\Omega)\cap L^\infty(\Omega)$ and

$$
\nabla H_\varepsilon(a)=\varepsilon^{-1}1_{\{0<a<\varepsilon\}}\nabla a
\quad\text{a.e. in }\Omega .
$$

Also $\chi H_\varepsilon(a)\in W^{1,p}_0(\Omega)\cap L^\infty(\Omega)$. For completeness: choose $\eta_k\in C_c^\infty(\Omega)$ with $\eta_k\to\chi$ in $W^{1,p}_0(\Omega)$; after replacing $\eta_k$ by a bounded Lipschitz truncation at level $\|\chi\|_\infty+1$, the $\eta_k$ remain compactly supported and uniformly bounded and still converge to $\chi$ in $W^{1,p}_0(\Omega)$. Then $\eta_kH_\varepsilon(a)\in W^{1,p}_0(\Omega)$, and the product formula and dominated convergence give $\eta_kH_\varepsilon(a)\to\chi H_\varepsilon(a)$ in $W^{1,p}_0(\Omega)$.

Use $\psi=\chi H_\varepsilon(a)$ in the weak equation. Since $H_\varepsilon(a)=0$ on $\Omega\setminus E$, and $u=a>0$ on $E$, this gives

$$
\begin{aligned}
&\varepsilon^{-1}\int_{\{0<a<\varepsilon\}}\chi|\nabla a|^p\,dx
+\int_\Omega H_\varepsilon(a)|\nabla a|^{p-2}\nabla a\cdot\nabla\chi\,dx\\
&\qquad=
\int_E \bigl(\lambda a^{p-1}+f\bigr)H_\varepsilon(a)\chi\,dx .
\tag{1}
\end{aligned}
$$

As $\varepsilon\downarrow0$, $H_\varepsilon(a(x))\to1_E(x)$ for a.e. $x$, and $0\le H_\varepsilon(a)\le1$. Dominated convergence therefore yields

$$
\int_\Omega H_\varepsilon(a)|\nabla a|^{p-2}\nabla a\cdot\nabla\chi\,dx
\to
\int_E|\nabla a|^{p-2}\nabla a\cdot\nabla\chi\,dx
$$

and

$$
\int_E \bigl(\lambda a^{p-1}+f\bigr)H_\varepsilon(a)\chi\,dx
\to
\int_E \bigl(\lambda a^{p-1}+f\bigr)\chi\,dx .
$$

For the $f$-part, the domination follows separately from $|f_0\chi|\in L^1$ and $|f_1\chi|\in L^1$ as above. Taking limits in (1) proves that the limit defining $\Phi^+_\chi(u)$ exists, is finite, and satisfies the displayed identity.

Finally, if $\chi=1$ a.e. on $E$, then F070 gives $\nabla\chi=0$ a.e. on $\{\chi-1=0\}$, hence a.e. on $E$. The gradient term in the identity vanishes, giving the stated simplification.
<!-- hyra:end-body -->
