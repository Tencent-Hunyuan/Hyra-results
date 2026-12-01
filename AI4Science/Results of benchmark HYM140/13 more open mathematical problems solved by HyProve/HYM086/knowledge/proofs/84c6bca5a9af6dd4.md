# Verified proof

[Back to knowledge](../../KNOWLEDGE.md#fact-84c6bca5a9af6dd4)

<!-- hyra:body -->
Write all integrals over $\Omega$, and put $T_z:=|\nabla z|^{p-2}\nabla z$ for $z\in W$. We first record that, under $\gamma>N$, the term $\int f\xi$ is a continuous functional on $W$. If $p<N$, then $W\hookrightarrow L^{p^*}$ and $\gamma>N>(p^*)'$; if $p=N$, then $N\ge2$, $W\hookrightarrow L^q$ for every $q<\infty$, and we take $q=\gamma'$; if $p>N$, then $W\hookrightarrow L^\infty$ and $f\in L^1$. Hence $\mathcal E_z$ is a well-defined element of $W^{-1,p'}$ whenever $z\in W$ and $z\ge0$.

The Sobolev lattice chain rule gives $m,M\in W$. Also $\nabla d=0$ a.e. on $\{d=0\}$: indeed, $\nabla d^+={\bf1}_{\{d>0\}}\nabla d$ and $\nabla d^-=-{\bf1}_{\{d<0\}}\nabla d$, while $d=d^+-d^-$. Thus $T_v=T_w$ a.e. on $\{d=0\}$, and

$$
\nabla M={\bf1}_{\{d>0\}}\nabla v+{\bf1}_{\{d\le0\}}\nabla w,\qquad
\nabla m={\bf1}_{\{d>0\}}\nabla w+{\bf1}_{\{d\le0\}}\nabla v
$$

(with the value on $\{d=0\}$ immaterial).

Fix $\theta$ as in the statement and put $\theta_\varepsilon(s)=\theta(s/\varepsilon)$. Since $\theta_\varepsilon'\in L^\infty$, the functions $\varphi\theta_\varepsilon(d)$ and $\varphi(1-\theta_\varepsilon(d))$ belong to $W$ for every $\varphi\in C_c^\infty(\Omega)$, because $\varphi$ has compact support. Testing the $v$-equation by $\varphi\theta_\varepsilon(d)$ and the $w$-equation by $\varphi(1-\theta_\varepsilon(d))$, and adding, gives

$$
\int\bigl[\theta_\varepsilon(d)T_v+(1-\theta_\varepsilon(d))T_w\bigr]\cdot\nabla\varphi
+\int\varphi\theta_\varepsilon'(d)Q
=
\lambda\int\varphi\bigl[\theta_\varepsilon(d)v^{p-1}+(1-\theta_\varepsilon(d))w^{p-1}\bigr]
-\int f\varphi.
\tag{3}
$$

Here $Q\in L^1$, since $T_v,T_w\in L^{p'}$ and $\nabla d\in L^p$. As $\varepsilon\downarrow0$, $\theta_\varepsilon(d)\to{\bf1}_{\{d>0\}}$ a.e. off $\{d=0\}$; on $\{d=0\}$, $v=w$ and $T_v=T_w$, so the choice of the value is irrelevant in every term of (3). Dominated convergence therefore yields convergence of the last integral in (3), and its limit satisfies

$$
\lim_{\varepsilon\downarrow0}\int\varphi\theta_\varepsilon'(d)Q
=
\lambda\int M^{p-1}\varphi-\int f\varphi-\int T_M\cdot\nabla\varphi
=
-\mathcal E_M(\varphi).
\tag{4}
$$

Now test the $v$-equation by $\varphi(1-\theta_\varepsilon(d))$ and the $w$-equation by $\varphi\theta_\varepsilon(d)$, and add:

$$
\int\bigl[(1-\theta_\varepsilon(d))T_v+\theta_\varepsilon(d)T_w\bigr]\cdot\nabla\varphi
-\int\varphi\theta_\varepsilon'(d)Q
=
\lambda\int\varphi\bigl[(1-\theta_\varepsilon(d))v^{p-1}+\theta_\varepsilon(d)w^{p-1}\bigr]
-\int f\varphi.
\tag{5}
$$

Passing to the limit in the non-layer terms gives

$$
\int T_m\cdot\nabla\varphi
-\lim_{\varepsilon\downarrow0}\int\varphi\theta_\varepsilon'(d)Q
=
\lambda\int m^{p-1}\varphi-\int f\varphi,
$$

so

$$
\lim_{\varepsilon\downarrow0}\int\varphi\theta_\varepsilon'(d)Q
=
\mathcal E_m(\varphi).
\tag{6}
$$

Equations (4) and (6) show that the limit in (1) exists for every $\varphi\in C_c^\infty(\Omega)$ and is independent of $\theta$; define $\mu$ to be $\mathcal E_m\in W^{-1,p'}$. Then $\mathcal E_m=\mu$ on $W$, and for smooth tests $\mathcal E_M=-\mu$; since both sides are in $W^{-1,p'}$, $\mathcal E_M=-\mu$ on $W$. If $\varphi\ge0$, then $Q\ge0$ by monotonicity of $a\mapsto|a|^{p-2}a$ and $\theta_\varepsilon'\ge0$; hence every approximating integral is nonnegative, and $\mu(\varphi)\ge0$.

Assume (T). Let $\varphi\in C_c^\infty(\Omega)$, $\varphi\ge0$, and $K:=\operatorname{supp}\varphi$. Since $\|\theta_\varepsilon'\|_\infty\le\|\theta'\|_\infty/\varepsilon$ and $\theta_\varepsilon'$ is supported in $\{|d|<\varepsilon\}$,

$$
0\le\int\varphi\theta_\varepsilon'(d)Q
\le \|\varphi\|_\infty\|\theta'\|_\infty
\frac1\varepsilon\int_{K\cap\{|d|<\varepsilon\}}Q \to0.
$$

Thus $\mu(\varphi)=0$ for every nonnegative $\varphi\in C_c^\infty(\Omega)$. If $\psi\in C_c^\infty(\Omega)$ has arbitrary sign, choose $\eta\in C_c^\infty(\Omega)$, $\eta\ge0$, with $\eta=1$ on $\operatorname{supp}\psi$, and $C>\|\psi\|_\infty$. Then $\psi=(\psi+C\eta)-C\eta$ is a difference of two nonnegative compactly supported smooth functions, so $\mu(\psi)=0$. Density of $C_c^\infty(\Omega)$ in $W$ and $\mu\in W^{-1,p'}$ imply $\mu=0$ on $W$. Therefore $\mathcal E_m=0$, so $m$ is a nonnegative weak solution of the transformed problem. Since $m\le v$ and $m\le w$, active fact `b86ed945ef441238` applied to the ordered pair $(v,m)$ gives $m=v$, and applied to $(w,m)$ gives $m=w$. Hence $v=w$.

Finally, suppose $v\ne w$. If for every compact $K\Subset\Omega$ one had

$$
\limsup_{\varepsilon\downarrow0}\frac1\varepsilon\int_{K\cap\{|d|<\varepsilon\}}Q=0,
$$

then, because the integrals are nonnegative, (T) would hold and the preceding paragraph would force $v=w$, a contradiction. Hence some compact $K$ has a positive $\limsup$. Choosing $\eta>0$ smaller than that $\limsup$ gives a sequence $\varepsilon_j\downarrow0$ satisfying (2).
<!-- hyra:end-body -->
