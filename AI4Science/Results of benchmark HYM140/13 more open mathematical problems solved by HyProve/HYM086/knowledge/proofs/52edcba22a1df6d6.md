# Verified proof

[Back to knowledge](../../KNOWLEDGE.md#fact-52edcba22a1df6d6)

<!-- hyra:body -->
Proof. Define $\psi$ by $G(\psi(x))=K_0x$ on $[0,1/2]$ and $G(\psi(x))=K_0(1-x)$ on $[1/2,1]$, and put $\varphi=\psi/\|\psi\|_{L^p(0,1)}$. By active fact F002, $\lambda_1=(p-1)K_0^p$; direct differentiation of the defining identities gives $-(\Phi(\psi'))'=\lambda_1\psi^{p-1}$, hence $-(\Phi(\varphi'))'=\lambda_1\varphi^{p-1}$. Also $\varphi>0$ on $(0,1)$, $\varphi'(0)>0$, $\varphi'(1)<0$, and $\varphi'(1/2)=0$.

Let $A=\int_0^1f\varphi\,dx$ and $c=A^{1/(p-1)}>0$. For $\varepsilon>0$ put $\lambda=\lambda_1+\varepsilon$. Active fact F053 gives $\varepsilon_{53}>0$ such that for $0<\varepsilon<\varepsilon_{53}$ the original problem has exactly one weak solution $u_\varepsilon$, and after shrinking $\varepsilon_{53}$ it is strictly negative. By the transformation $z=-\varepsilon^{1/(p-1)}u$, $z=z_\varepsilon\in C^1([0,1])$ is positive, $z(0)=z(1)=0$, and, with $R=\Phi(z')$,

$$
z'=\Theta(R),\qquad R'=-\lambda z^{p-1}+\varepsilon f(x)
\quad\text{a.e.}
\tag{1}
$$

Active fact F020 gives

$$
z_\varepsilon\to c\varphi\quad\text{in }C^1([0,1])\qquad(\varepsilon\downarrow0).
\tag{2}
$$

Choose $a_0,b_0>0$ such that $c\varphi'\ge4a_0$ on $[0,1/4]$, $c\varphi'\le-4a_0$ on $[3/4,1]$, and $c\varphi\ge4b_0$ on $[1/4,3/4]$. By (2), after shrinking $\varepsilon$, $z'\ge2a_0$ on $[0,1/4]$, $z'\le-2a_0$ on $[3/4,1]$, and $z\ge2b_0$ on $[1/4,3/4]$. Hence $R\ge\sigma:=\Phi(a_0)$ on $[0,1/4]$, $R\le-\sigma$ on $[3/4,1]$, and any zero of $R$ lies in $(1/4,3/4)$. On $[1/4,3/4]$,

$$
R'=-\lambda z^{p-1}+\varepsilon f(x)
\le-\lambda_1(2b_0)^{p-1}+\varepsilon\|f\|_\infty .
$$

After shrinking $\varepsilon$, $R'\le-m_0:=-\lambda_1(2b_0)^{p-1}/2$ a.e. on $[1/4,3/4]$. Thus $R$ is strictly decreasing there. Since $R(1/4)>0>R(3/4)$, it has exactly one zero $\xi=\xi_\varepsilon\in(1/4,3/4)$, with the sign and transversality conclusions. Moreover (2) implies $\xi_\varepsilon\to1/2$: for every $\eta>0$, $z_\varepsilon'>0$ on $[0,1/2-\eta]$ and $z_\varepsilon'<0$ on $[1/2+\eta,1]$ once $\varepsilon$ is small.

For $x\in[1/4,3/4]$, the derivative bound gives

$$
|R_\varepsilon(x)|\ge m_0|x-\xi_\varepsilon|.
\tag{3}
$$

On the complement of $[1/4,3/4]$, $|R_\varepsilon|\ge\sigma$.

We next study $Y_\varepsilon,K_\varepsilon$. Let

$$
S:=\frac{\varphi}{\varphi'(0)},\qquad
T:=\frac{(p-1)c^{p-2}\Phi(\varphi')}{\varphi'(0)}.
\tag{4}
$$

The pair $(S,T)$ solves the limiting Volterra system

$$
S'=\frac1{p-1}|\Phi(c\varphi')|^{-\nu}T,\qquad
T'=-\lambda_1(p-1)(c\varphi)^{p-2}S,
\tag{5}
$$

with $S(0)=0$, $T(0)=(p-1)(c\varphi'(0))^{p-2}$. Indeed this follows from $-(\Phi(\varphi'))'=\lambda_1\varphi^{p-1}$ and the identities $|\Phi(c\varphi')|^{-\nu}=c^{-(p-2)}|\varphi'|^{-(p-2)}$.

The actual pair $(Y_\varepsilon,K_\varepsilon)$ solves

$$
Y_\varepsilon'=A_\varepsilon K_\varepsilon,\quad
K_\varepsilon'=-B_\varepsilon Y_\varepsilon,\quad
A_\varepsilon=\frac1{p-1}|R_\varepsilon|^{-\nu},\quad
B_\varepsilon=\lambda(p-1)z_\varepsilon^{p-2},
$$

with $Y_\varepsilon(0)=0$, $K_\varepsilon(0)=(p-1)z_\varepsilon'(0)^{p-2}$. By (2), $K_\varepsilon(0)\to T(0)$ and $B_\varepsilon\to\lambda_1(p-1)(c\varphi)^{p-2}$ uniformly. Also $A_\varepsilon\to A_0:=\frac1{p-1}|\Phi(c\varphi')|^{-\nu}$ in $L^1(0,1)$. To see this, fix $\eta>0$. On $[0,1]\setminus(1/2-\eta,1/2+\eta)$, $R_\varepsilon\to\Phi(c\varphi')$ uniformly away from the zero. On the small central interval, use (3), $\xi_\varepsilon\to1/2$, and the analogous bound $|R_0(x)|\ge\lambda_1(2b_0)^{p-1}|x-1/2|/2$ to bound both $L^1$-contributions by $C\eta^{1-\nu}$. Since $\nu<1$, the split proves the $L^1$ convergence.

The coefficients $A_\varepsilon$ are uniformly integrable: outside $[1/4,3/4]$ they are bounded, and inside (3) gives $A_\varepsilon\le C|x-\xi_\varepsilon|^{-\nu}$, whose integral over $[0,1]$ is bounded uniformly in $\xi_\varepsilon$. A Gronwall estimate therefore gives a uniform bound for $Y_\varepsilon,K_\varepsilon$. Comparing the integral equations for $(Y_\varepsilon,K_\varepsilon)$ and $(S,T)$, using the $L^1$-convergences above and another Gronwall estimate with the same uniformly integrable coefficient, yields

$$
Y_\varepsilon\to S,\qquad K_\varepsilon\to T
\quad\text{uniformly on }[0,1].
\tag{6}
$$

Let $W_1=Z K-(p-1)R Y$. Differentiating and using (1) and the linearized equations gives

$$
W_1'=-(p-1)\varepsilon fY_\varepsilon .
\tag{7}
$$

At $x=1$, $z_\varepsilon(1)=0$, so

$$
R_\varepsilon(1)Y_\varepsilon(1)=\varepsilon\int_0^1fY_\varepsilon\,dx.
\tag{8}
$$

By (6), $\int_0^1fY_\varepsilon\to\int_0^1fS\,dx>0$, since $f\ge0$, $f\not\equiv0$, and $S>0$ in $(0,1)$. Also $R_\varepsilon(1)\to\Phi(c\varphi'(1))<0$. Hence, for small $\varepsilon$,

$$
Y_\varepsilon(1)<0.
\tag{9}
$$

At $x=\xi_\varepsilon$, $R_\varepsilon(\xi_\varepsilon)=0$, so (7) gives

$$
z_\varepsilon(\xi_\varepsilon)K_\varepsilon(\xi_\varepsilon)
=-(p-1)\varepsilon\int_0^{\xi_\varepsilon}fY_\varepsilon\,dx.
\tag{10}
$$

Because $Y_\varepsilon\to S$ uniformly and $\xi_\varepsilon\to1/2$,

$$
\int_0^{\xi_\varepsilon}fY_\varepsilon\,dx\to\int_0^{1/2}fS\,dx>0
\tag{11}
$$

by the left-half hypothesis. Since $z_\varepsilon(\xi_\varepsilon)>0$, (10) gives

$$
K_\varepsilon(\xi_\varepsilon)<0\quad\text{for small }\varepsilon.
\tag{12}
$$

Finally, $\xi_\varepsilon\to1/2$, $S(1/2)>0$, and (6) give

$$
Y_\varepsilon(\xi_\varepsilon)>0\quad\text{for small }\varepsilon.
\tag{13}
$$

It remains to show $W_\varepsilon(1)\ne0$. Define

$$
S_+:=\frac{\varphi}{\varphi(1/2)},\qquad
T_+:=\frac{(p-1)c^{p-2}\Phi(\varphi')}{\varphi(1/2)}.
\tag{14}
$$

As for $(S,T)$, $(S_+,T_+)$ solves the limiting system on $[1/2,1]$, with $S_+(1/2)=1$, $T_+(1/2)=0$.

The actual pair $(W_\varepsilon,L_\varepsilon)$ solves the analogous system on $[\xi_\varepsilon,1]$, with $W_\varepsilon(\xi_\varepsilon)=1$, $L_\varepsilon(\xi_\varepsilon)=0$. We first record uniform control near $\xi_\varepsilon$. On $[\xi_\varepsilon,3/4]$, (3) gives $A_\varepsilon\le C(x-\xi_\varepsilon)^{-\nu}$, and $B_\varepsilon$ is bounded. Gronwall gives $|W_\varepsilon|+|L_\varepsilon|\le C$. Then

$$
|L_\varepsilon(x)|\le C(x-\xi_\varepsilon),\qquad
|W_\varepsilon(x)-1|\le C(x-\xi_\varepsilon)^{2-\nu}
\quad(\xi_\varepsilon\le x\le3/4).
\tag{15}
$$

To compare with the limiting problem from $1/2$, extend $(W_\varepsilon,L_\varepsilon)$ to $\widehat W_\varepsilon,\widehat L_\varepsilon$ on $[1/2,1]$. If $\xi_\varepsilon\ge1/2$, set $(\widehat W_\varepsilon,\widehat L_\varepsilon)=(1,0)$ on $[1/2,\xi_\varepsilon]$ and equal to $(W_\varepsilon,L_\varepsilon)$ afterwards. If $\xi_\varepsilon<1/2$, restrict $(W_\varepsilon,L_\varepsilon)$ to $[1/2,1]$. Let $\widehat A_\varepsilon,\widehat B_\varepsilon$ be the corresponding coefficients, namely $0$ on the artificially inserted interval when $\xi_\varepsilon>1/2$ and the original $A_\varepsilon,B_\varepsilon$ otherwise. By (15),

$$
\widehat W_\varepsilon(1/2)\to1,\qquad \widehat L_\varepsilon(1/2)\to0.
\tag{16}
$$

The same split used for $A_\varepsilon\to A_0$ shows

$$
\widehat A_\varepsilon\to A_0\quad\text{in }L^1(1/2,1),\qquad
\widehat B_\varepsilon\to\lambda_1(p-1)(c\varphi)^{p-2}\quad\text{in }L^1(1/2,1).
\tag{17}
$$

Indeed, if $\xi_\varepsilon>1/2$, the omitted interval $[1/2,\xi_\varepsilon]$ contributes at most $C|\xi_\varepsilon-1/2|^{1-\nu}$ to $\int A_0$; if $\xi_\varepsilon<1/2$, the small interval $[1/2,1/2+\eta]$ still has uniformly small $A_\varepsilon$-mass by (3). Away from $1/2$, the convergence is uniform. The $L^1$-coefficient stability and (16) therefore imply

$$
\widehat W_\varepsilon\to S_+,\qquad \widehat L_\varepsilon\to T_+
\quad\text{uniformly on }[1/2,1].
\tag{18}
$$

The difference between $\int_{\xi_\varepsilon}^1fW_\varepsilon$ and $\int_{1/2}^1f\widehat W_\varepsilon$ is bounded by $\|f\|_\infty\sup|W_\varepsilon|\,|\xi_\varepsilon-1/2|$, hence tends to $0$. Therefore, using the right-half hypothesis and $S_+>0$ on $(1/2,1)$,

$$
\int_{\xi_\varepsilon}^1fW_\varepsilon\,dx\to\int_{1/2}^1fS_+\,dx>0.
\tag{19}
$$

Now define $W_2=ZL-(p-1)RW$. As before,

$$
W_2'=-(p-1)\varepsilon fW_\varepsilon
\quad\text{on }[\xi_\varepsilon,1].
$$

Since $R_\varepsilon(\xi_\varepsilon)=0$, $L_\varepsilon(\xi_\varepsilon)=0$, and $W_\varepsilon(\xi_\varepsilon)=1$, $W_2(\xi_\varepsilon)=0$. At $x=1$, $z_\varepsilon(1)=0$, so

$$
R_\varepsilon(1)W_\varepsilon(1)
=\varepsilon\int_{\xi_\varepsilon}^1fW_\varepsilon\,dx.
\tag{20}
$$

The right-hand side is positive for small $\varepsilon$ by (19), while $R_\varepsilon(1)<0$. Hence

$$
W_\varepsilon(1)<0\quad\text{for small }\varepsilon.
\tag{21}
$$

Equations (9), (12), (13), and (21), together with the transversality of $R_\varepsilon$, prove all asserted conclusions after one final shrink of $\varepsilon_0$.
<!-- hyra:end-body -->
