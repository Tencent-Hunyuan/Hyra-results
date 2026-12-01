# Verified proof

[Back to knowledge](../../KNOWLEDGE.md#fact-fb8d0d84afbae62b)

<!-- hyra:body -->
Write $W:=W^{1,p}_0(\Omega)$. Active facts F007 (`46a1373f447decf1`) and F014 (`f4a5d1f9cbb1d679`) give the normalized nonnegative eigenfunction $\phi$, its boundedness, strict a.e. positivity and simplicity. Active fact F091 (`afc26a5890a5c2f2`) gives the affine/normalized quotients and their localization properties used below. Active fact F070 (`e2acc793254f4482`) gives the Sobolev positive/negative-part chain rule, and active fact F035 (`df2a7330d9e3ee50`) gives a constant $c_\Omega>0$ for disjointly supported nonzero functions.

Define

$$
R(w):=\frac{A(w)-\lambda_1}{1-F(w)^p}
$$

whenever $\|w\|_{L^p}=1$, $F(w)>0$, $w\ne\phi$. For $v\ge0$ with $\|v\|_{L^p}=1$ and $v\ne\phi$, Hölder gives

$$
F(v)=\int_\Omega\phi^{p-1}v\,dx\le \|v\|_{L^p}=1,
$$

with equality only when $v=\phi$; also $F(v)>0$ because $\phi>0$ a.e. Hence $1-F(v)^p>0$. The positive admissible set is nonempty: choose a nonzero nonnegative $\eta\in C_c^\infty(\Omega)$ whose compact support is strictly inside $\Omega$, and normalize it in $L^p$; then $F(\eta/\|\eta\|_p)>0$ and the normalized function is not $\phi$.

Assume $\Xi_{\mathrm{pos}}>0$. We prove $\Xi_N>0$; F091 then yields $\Xi=\Xi_N>0$.

First choose a local radius. Let $c_\Omega>0$ be the constant from F035. We claim there exists $\rho_0>0$ such that, if $\|w-\phi\|_W<\rho_0$, $\|w\|_{L^p}=1$, and $F(w)>0$, then, with

$$
t:=\|w^-\|_{L^p}^p,\qquad \alpha:=\|w^+\|_{L^p}=(1-t)^{1/p},\qquad
v:=\frac{w^+}{\alpha}
$$

when $\alpha>0$, one has

$$
t<\frac12,\qquad A(v)<\lambda_1+\frac{c_\Omega}{2}.
\tag{1}
$$

For $\|w-\phi\|_W$ small, positivity of $F(w)$ forces $w^+\not\equiv0$, so $\alpha>0$. Suppose no such $\rho_0$ exists. Then there are normalized $w_n$ with $F(w_n)>0$, $\|w_n-\phi\|_W\to0$, and either $t_n\ge1/2$ or $A(v_n)\ge\lambda_1+c_\Omega/2$ for each $n$. Since $w_n^-:=(-w_n)^+$ satisfies $|w_n^-|\le|w_n-\phi|$, we have $t_n\to0$. Also $\alpha_n\to1$. By F070,

$$
\nabla w_n^+=1_{\{w_n>0\}}\nabla w_n.
$$

Set $E_n:=\{w_n\le0\}$. On $E_n$, $\phi\le |w_n-\phi|$, hence

$$
\int_{E_n}\phi^p\,dx\le \|w_n-\phi\|_{L^p}^p\to0.
\tag{2}
$$

We show $\int_{E_n}|\nabla\phi|^p\to0$. Fix $\varepsilon>0$. Since $\phi>0$ a.e. and $\{\phi<\sigma\}\downarrow\{\phi=0\}$ as $\sigma\downarrow0$, choose $\sigma>0$ with $\int_{\{\phi<\sigma\}}|\nabla\phi|^p<\varepsilon$. By (2),

$$
|E_n\cap\{\phi\ge\sigma\}|
\le \sigma^{-p}\int_{E_n}\phi^p\to0.
$$

Absolute continuity of the integral of $|\nabla\phi|^p$ then gives

$$
\limsup_{n\to\infty}\int_{E_n\cap\{\phi\ge\sigma\}}|\nabla\phi|^p=0.
$$

Since $\varepsilon>0$ was arbitrary, $\int_{E_n}|\nabla\phi|^p\to0$. Therefore

$$
\|\nabla w_n^+-\nabla\phi\|_{L^p}
\le \|\nabla w_n-\nabla\phi\|_{L^p}
 +\left(\int_{E_n}|\nabla\phi|^p\right)^{1/p}\to0.
$$

Also $w_n^+=w_n+w_n^-\to\phi$ in $L^p$. Hence $w_n^+\to\phi$ strongly in $W$, and $\alpha_n\to1$ gives $v_n\to\phi$ strongly in $W$. Thus $t_n\to0$ and $A(v_n)\to A(\phi)=\lambda_1$, contradicting the choice of $w_n$. This proves the existence of $\rho_0$ satisfying (1).

By F091 part 3, for this $\rho_0$ there is $m_{\rho_0}>0$ such that

$$
R(w)\ge m_{\rho_0}
\quad\text{whenever }\|w-\phi\|_W\ge\rho_0.
\tag{3}
$$

It remains to bound $R(w)$ when $\|w-\phi\|_W<\rho_0$. If $w\ge0$, then directly $R(w)\ge\Xi_{\mathrm{pos}}$. Suppose now that $w^-\not\equiv0$. Then $w^+\not\equiv0$, because $F(w)>0$ while $F(w^-)\ge0$. Let $\alpha,t,v$ be as above. If $v=\phi$, then $w^+=\alpha\phi>0$ a.e.; since $w^+w^-=0$ a.e., this would force $w^-=0$, a contradiction. Hence $v\ne\phi$, and the definition of $\Xi_{\mathrm{pos}}$ applies to $v$. Put

$$
x:=F(v),\qquad D_v:=1-x^p>0,\qquad s:=F(w^-),\qquad
\mu:=\int_{\{w<0\}}\phi^p\,dx.
$$

We need an upper bound for $s$. Since $w^+=0$ on $\{w<0\}$, Hölder on $\Omega\setminus\{w<0\}$ gives

$$
\alpha x=F(w^+)
\le \alpha(1-\mu)^{1/p'}.
$$

Thus $x^p\le(1-\mu)^{p/p'}=(1-\mu)^{p-1}$, where $p'=p/(p-1)$. Consequently

$$
D_v=1-x^p\ge 1-(1-\mu)^{p-1}\ge c_p\mu,
\qquad c_p:=\min\{1,p-1\}>0.
\tag{4}
$$

Indeed, if $p\ge2$, then $(1-\mu)^{p-1}\le1-\mu$; if $1<p<2$, concavity of $r\mapsto r^{p-1}$ on $[0,1]$ gives $(1-\mu)^{p-1}\le1-(p-1)\mu$. Hölder and Young on the negative set give

$$
s=\int_{\{w<0\}}\phi^{p-1}w^-\,dx
\le \mu^{1/p'}t^{1/p}
\le \frac{\mu}{p'}+\frac{t}{p}.
$$

Using (4) and observing that $1/(p'c_p)<1$, we obtain

$$
s\le D_v+t.
\tag{5}
$$

The denominator of $R(w)$ satisfies $0<F(w)\le1$, because $\|w\|_p=1$ and $\|\phi^{p-1}\|_{p'}=1$. Hence

$$
1-F(w)^p\le p(1-F(w)).
$$

Since $F(w)=\alpha x-s$, $\alpha=(1-t)^{1/p}\ge1-t$, and $1-x\le1-x^p=D_v$,

$$
\begin{aligned}
1-F(w)^p
&\le p(1-\alpha x+s)\\
&=p\bigl((1-x)+x(1-\alpha)+s\bigr)\\
&\le p(D_v+t+s)\\
&\le 2p(D_v+t),
\end{aligned}
\tag{6}
$$

where the last inequality uses (5).

For the numerator, F070 and the disjoint supports give

$$
A(w)-\lambda_1
=\alpha^p(A(v)-\lambda_1)
+\bigl(A(w^-)-\lambda_1t\bigr).
\tag{7}
$$

By (1), $\alpha^p=1-t>1/2$ and $A(v)<\lambda_1+c_\Omega/2$. The positive term is controlled by the assumed positive gap:

$$
\alpha^p(A(v)-\lambda_1)
\ge \frac{\Xi_{\mathrm{pos}}}{2}D_v.
\tag{8}
$$

For the negative term, $w^+$ and $w^-$ are nonzero and disjointly supported. F035 gives

$$
\max\left\{A(v),\frac{A(w^-)}{t}\right\}\ge\lambda_1+c_\Omega.
$$

Since $A(v)<\lambda_1+c_\Omega/2$, necessarily

$$
\frac{A(w^-)}{t}\ge\lambda_1+c_\Omega,
\qquad\text{so}\qquad
A(w^-)-\lambda_1t\ge c_\Omega t.
\tag{9}
$$

Combining (7)–(9),

$$
A(w)-\lambda_1\ge
\min\left\{\frac{\Xi_{\mathrm{pos}}}{2},c_\Omega\right\}(D_v+t).
\tag{10}
$$

Equations (6) and (10) yield

$$
R(w)\ge
\frac{1}{2p}\min\left\{\frac{\Xi_{\mathrm{pos}}}{2},c_\Omega\right\}
\quad\text{whenever }\|w-\phi\|_W<\rho_0\text{ and }w^-\not\equiv0.
\tag{11}
$$

Together, the nonnegative local case, (11), and the away-from-$\phi$ bound (3) give

$$
\Xi_N\ge
\min\left\{
\Xi_{\mathrm{pos}},
m_{\rho_0},
\frac{1}{2p}\min\left\{\frac{\Xi_{\mathrm{pos}}}{2},c_\Omega\right\}
\right\}>0.
$$

Finally $\Xi=\Xi_N$ by active fact F091. Therefore $\Xi>0$, as claimed.
<!-- hyra:end-body -->
