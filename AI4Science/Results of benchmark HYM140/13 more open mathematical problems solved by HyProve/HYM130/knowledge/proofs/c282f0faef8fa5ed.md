# Verified proof

[Back to knowledge](../../KNOWLEDGE.md#fact-c282f0faef8fa5ed)

<!-- hyra:body -->
Proof. We use the following smooth wall. Let $\rho(t)=e^{-1/t}$ for $t>0$ and $\rho(t)=0$ for $t\le0$, let

$$
\theta(t)=\frac{\rho(t)}{\rho(t)+\rho(1-t)},\qquad
J(r)=\int_0^r\theta(t)\,dt ,
$$

and, for $s>0$, set $\psi_s(q):=2J(sq/2)$ for $q\ge0$ and $\psi_s(q):=0$ for $q<0$. Then $\theta\in C^\infty$, $\theta(t)=0$ for $t\le0$, $\theta(t)=1$ for $t\ge1$, $\theta$ is nondecreasing, $\theta(t)+\theta(1-t)=1$, $\int_0^1\theta=1/2$, and $\theta(1/2)=1/2$. Hence $\psi_s\in C^\infty$, $\psi_s(q)=0$ for $q\le0$, $\psi_s$ is convex and nondecreasing on $[0,\infty)$, $0\le\psi_s'(q)\le s$, and

$$
\psi_s(q)\ge a_0:=2J(1/2)>0,\qquad \psi_s'(q)\ge s/2\qquad(q\ge1/s),
$$

while $\psi_s(q)=1+s(q-2/s)$ for $q\ge2/s$. Also $\psi_s(q)\le sq$ for $q\ge0$.

Fix $c\in(0,1)$. Choose an integer $r\ge1$ with $q:=2^{-r}<c$, and put

$$
\rho_c:=\frac{1-c}{1-q}\in(0,1),\qquad
\varepsilon:=1-\rho_c=\frac{c-q}{1-q}\in(0,1).
$$

Let $\log$ denote the natural logarithm and define

$$
\lambda:=\log\frac{12r}{\varepsilon},\qquad
\beta:=24r\lambda\log\frac{36e^2r\lambda}{\varepsilon},\qquad
\sigma_c^2:=\frac29e^{-36r\lambda}.
$$

Since $12r/\varepsilon>12$, $\lambda>0$. Also $\lambda>\log 12>2$, so $36e^2r\lambda/\varepsilon>e^2$ and therefore $\beta>48r\lambda$. Finally set

$$
a_c:=\frac{\sigma_c}{64\beta(r+1)}>0.
$$

Choose an integer

$$
N_c\ge
\max\left\{
4r,\ 2r(36\lambda+1),\ 4\beta,\ 16r+10,\ 48/\varepsilon,\ 2\beta(2r+1)/\lambda
\right\}.
$$

Fix $n\ge N_c$. Put

$$
M_b:=\left\lfloor\frac n{2r}\right\rfloor,\qquad
M:=rM_b,\qquad
m:=n-M.
$$

Thus the $M$ active coordinates split into $r$ equal blocks of size $M_b$, and $m$ coordinates are passive. The choice of $N_c$ gives $M_b\ge36\lambda$, $n\ge4r$, $M\le n/2$, $m\ge n/2$, $M\ge n/4$ (hence $M\ge\beta$), $m\ge24/\varepsilon$, $m>8r+4$, and $m\ge\beta(2r+1)/\lambda$. In particular $Mm\ge n^2/8$.

Define

$$
S_n:=\frac{M_b}{6\lambda},\qquad
s_n:=\frac{Mm}{\beta},\qquad
C_n:=\frac{\beta}{2Mm},\qquad
u_n:=\frac1{s_n},
$$

so $2C_ns_n=1$ and $S_n\ge6$. Set

$$
R_n:=\frac12 C_nm=\frac{\beta}{4M},\qquad
L_n:=C_nr(1+R_n)^2+u_n .
$$

Because $\beta>48r\lambda$,

$$
R_n=\frac{\beta}{4M}>\frac{12r\lambda}{M}=\frac2{S_n}.
$$

Since $M\ge\beta$, $R_n\le1$. Therefore

$$
\frac{L_n}{R_n}
=\frac{2\bigl(r(1+R_n)^2+2\bigr)}m
\le\frac{8r+4}{m}<1,
$$

so $L_n<R_n$. Also

$$
M L_n
=\frac{\beta}{m}\left(\frac r2(1+R_n)^2+1\right)
\le\frac{\beta(2r+1)}m\le\lambda ,
$$

hence $M_bL_n\le ML_n\le\lambda$. Finally,

$$
s_n=\frac{Mm}{\beta}\ge 36r(2r+1)>8(r+1).
$$

Let $h_n(t):=\psi_{S_n}(|t|-1)$, and let $F$ be the one-dimensional probability measure with density $Z_h^{-1}e^{-h_n(t)}dt$, where $Z_h=\int_{\mathbb R}e^{-h_n}$. For $a\ge0$, write

$$
T_a:=2\int_a^\infty e^{-\psi_{S_n}(q)}\,dq,\qquad
\theta_a:=\overline F(1+a)=\frac{T_a}{Z_h},\qquad Z_h=2+T_0.
$$

For every $S>0$, the wall properties give

$$
T_0\ge2\int_0^{1/S}e^{-Sq}\,dq\ge\frac1S,\qquad
T_0\le\frac4S+\frac{2e^{-1}}S<\frac6S.
$$

Since $S_n\ge6$, $2\le Z_h\le3$. For the lower threshold $L_n$,

$$
T_{L_n}\ge T_0-2L_n,
$$

and therefore

$$
M_b\theta_{L_n}
\ge\frac{M_b(T_0-2L_n)}{Z_h}
\ge\frac{M_b}{3S_n}-\frac{2M_bL_n}{3}
=2\lambda-\frac{2M_bL_n}{3}
\ge\frac{4\lambda}{3}>\lambda.
\tag{1}
$$

For the upper threshold $R_n>2/S_n$,

$$
T_{R_n}=2\int_{R_n}^\infty e^{1-S_nq}\,dq=\frac{2e^{1-S_nR_n}}{S_n},
$$

and $S_nR_n=\beta/(24r\lambda)$. Hence, by the choice of $\beta$,

$$
M\theta_{R_n}
\le\frac{M T_{R_n}}2
=\frac{M}{S_n}e^{1-S_nR_n}
=6r\lambda e\exp\!\left(-\frac{\beta}{24r\lambda}\right)
=\frac{\varepsilon}{6e}<\frac{\varepsilon}{6}.
\tag{2}
$$

For $\theta_0$,

$$
M\theta_0\le\frac{M T_0}{Z_h}\le\frac{M(6/S_n)}2=\frac{3M}{S_n}=18r\lambda.
\tag{3}
$$

Since $M\ge36r\lambda$, (3) gives $\theta_0\le1/2$.

Let $\gamma_n>0$ be chosen so that $e^{\gamma_n a_0}\ge Mr$. For $x=(x_1,\dots,x_M)\in\mathbb R^M$ and $p\in\mathbb R^m$, define

$$
U_n(x,p):=\sum_{j=1}^M h_n(x_j)+\frac{|p|^2}{2},
$$


$$
Y_{n,i}(x,p):=\psi_{s_n}\!\left(|x_i|-1-C_n|p|^2\right)\quad(1\le i\le M),
$$


$$
F_{n,i}:=U_n+Y_{n,i},
\qquad
W_n:=\frac1{\gamma_n}\log\left(\frac1M\sum_{i=1}^M e^{\gamma_n F_{n,i}}\right).
$$

Equivalently,

$$
W_n=U_n+\frac1{\gamma_n}\log\left(\frac1M\sum_{i=1}^M e^{\gamma_nY_{n,i}}\right).
\tag{4}
$$

Each $F_{n,i}$ is smooth and convex. Smoothness follows because $h_n$ is flat at $\pm1$, and near $x_i=0$ the argument of $Y_{n,i}$ is $<-1/2$. For convexity, when $x_i\ne0$, writing $\varsigma=\operatorname{sgn}(x_i)$, $A=\psi_{s_n}'(q)$, $B=\psi_{s_n}''(q)$ with $q=|x_i|-1-C_n|p|^2$, direct differentiation gives

$$
D^2F_{n,i}[(v,w),(v,w)]
=
\sum_{j=1}^M h_n''(x_j)v_j^2
+(1-2C_nA)\sum_{\ell=1}^m w_\ell^2
+B\left(\varsigma v_i-2C_n\langle p,w\rangle\right)^2\ge0,
$$

because $h_n'',B\ge0$, $0\le A\le s_n$, and $2C_ns_n=1$. At $x_i=0$, $F_{n,i}=U_n$ locally in the $x_i$-variable and is convex. Therefore $W_n$ is smooth and convex as a log-sum-exp of the smooth convex functions $F_{n,i}$; it is also even. Moreover $W_n\ge U_n$.

Let $Z_W:=\int e^{-W_n}$ and let $\nu_n$ have density $Z_W^{-1}e^{-W_n}$. Since $W_n\ge U_n$, $Z_W\le Z_U:=\int e^{-U_n}$. Let $\eta_n$ be the product probability measure with density $Z_U^{-1}e^{-U_n}$; under $\eta_n$, the active coordinates are i.i.d. with law $F$, the passive coordinates are standard Gaussian, and the two groups are independent. For $X\sim\eta_n$, set

$$
Z_p:=\sum_{\ell=1}^m p_\ell^2.
$$

For each block $B_b=\{(b-1)M_b+1,\dots,bM_b\}$, let

$$
N_b^R:=\#\{j\in B_b:|X_j|>1+R_n\},\qquad
N_b^L:=\#\{j\in B_b:|X_j|>1+L_n\}.
$$

Define

$$
E_p:=\{Z_p\ge m/2\},\qquad
E_b:=\{N_b^R=0,\ N_b^L\ge1\},\qquad
E_n:=E_p\cap\bigcap_{b=1}^rE_b.
$$

By Chebyshev, $\operatorname{Var}Z_p=2m$, so

$$
\eta_n(E_p^c)\le\frac{2m}{(m/2)^2}=\frac8m\le\frac{\varepsilon}{3}.
\tag{5}
$$

For one block,

$$
\eta_n(E_b^c)
\le M_b\theta_{R_n}+(1-\theta_{L_n})^{M_b}
\le M_b\theta_{R_n}+e^{-M_b\theta_{L_n}}
\le M_b\theta_{R_n}+e^{-\lambda},
$$

using (1). Since $r e^{-\lambda}=\varepsilon/12$ and, by (2), $M\theta_{R_n}<\varepsilon/6$,

$$
\eta_n\left(\bigcap_{b=1}^rE_b\right)
\ge1-M\theta_{R_n}-r e^{-\lambda}
>1-\frac{\varepsilon}{3}.
\tag{6}
$$

The active and passive events are independent, so (5) and (6) give

$$
\eta_n(E_n)>\left(1-\frac{\varepsilon}{3}\right)^2>1-\varepsilon=\rho_c.
\tag{7}
$$

On $E_n$, $Z_p\ge m/2$ and $|x_j|\le1+R_n=1+C_nm/2\le1+C_nZ_p$ for every active $j$; hence every $Y_{n,i}$ vanishes and $W_n=U_n$ on $E_n$. Consequently

$$
\nu_n(E_n)=\frac{\int_{E_n}e^{-U_n}}{Z_W}
=\frac{Z_U}{Z_W}\eta_n(E_n)
\ge\eta_n(E_n)>\rho_c.
\tag{8}
$$

By active sign/permutation symmetry and passive rotational symmetry,

$$
\operatorname{Cov}(\nu_n)=\operatorname{diag}(\sigma_n^2I_M,\tau_n^2I_m)
$$

with $\sigma_n,\tau_n>0$. On

$$
C_0:=\{|x_j|\le1\text{ for all }j\le M\},
$$

all $Y_{n,i}$ vanish and $W_n=U_n$. Since $Z_W\le Z_U$,

$$
\sigma_n^2
\ge\mathbb E_{\eta_n}\!\left[x_1^2\mathbf1_{C_0}\right]
=
\frac{\int_{-1}^1t^2\,dt}{Z_h}\,F([-1,1])^{M-1}.
$$

Here $\int_{-1}^1t^2dt=2/3$, $Z_h\le3$, and $F([-1,1])=1-\theta_0$. For $0\le z\le1/2$, $\log(1-z)\ge-2z$. Using $\theta_0\le1/2$ and (3),

$$
F([-1,1])^{M-1}
\ge e^{-2(M-1)\theta_0}
\ge e^{-36r\lambda}.
$$

Thus

$$
\sigma_n^2\ge\frac29e^{-36r\lambda}=\sigma_c^2.
\tag{9}
$$

Let

$$
D_n:=\operatorname{diag}(\sigma_n^{-1}I_M,\tau_n^{-1}I_m),\qquad
\mu_n:=(D_n)_\#\nu_n .
$$

Then $\mu_n\in\mathcal P_n^\infty$. The normalized potential satisfies, for every $z\in\mathbb R^n$,

$$
V_{\mu_n}(D_nz)=W_n(z)+\log Z_W+\log\det D_n,
$$

hence

$$
\nabla V_{\mu_n}(D_nz)=D_n^{-T}\nabla W_n(z)
=\operatorname{diag}(\sigma_nI_M,\tau_nI_m)\nabla W_n(z).
\tag{10}
$$

We next bound the gradient at the subset-sum points forced by the sign-orbit argument. Let $z$ have passive coordinates zero and active coordinates zero except on a nonempty set $I\subseteq\{1,\dots,M\}$ with $|I|\le r$, where $1+L_n<|z_i|\le1+R_n$ for $i\in I$. Since the passive coordinates vanish, the actual argument of $Y_{n,i}$ at $z$ is

$$
q_i:=|z_i|-1 .
$$

For $i\notin I$, $q_i=-1$, hence $Y_{n,i}(z)=0$. For $i\in I$,

$$
q_i>L_n=C_nr(1+R_n)^2+u_n>u_n,
$$

so

$$
Y_{n,i}(z)\ge a_0,\qquad a_i:=\psi_{s_n}'(q_i)\ge s_n/2 .
$$

Let

$$
p_i:=\frac{e^{\gamma_nY_{n,i}(z)}}{\sum_{j=1}^M e^{\gamma_nY_{n,j}(z)}} .
$$

Choose $i_0\in I$ maximizing $Y_{n,i}$. Since $e^{\gamma_na_0}\ge Mr$,

$$
p_{i_0}^{-1}
=1+\sum_{j\in I,j\ne i_0}e^{\gamma_n(Y_{n,j}-Y_{n,i_0})}
+\sum_{j\notin I}e^{-\gamma_nY_{n,i_0}}
\le 1+(|I|-1)+\frac{M-|I|}{Mr}
\le r+1 .
$$

Hence $p_{i_0}\ge1/(r+1)$. Write $\epsilon_0=\operatorname{sgn}(z_{i_0})$. For $j\ne i_0$, $Y_{n,j}$ is independent of the active coordinate $x_{i_0}$ when the passive variables are fixed; at $z$ all passive variables are zero. Also $\epsilon_0h_n'(z_{i_0})\ge0$. Differentiating (4) therefore gives

$$
\epsilon_0\,\partial_{x_{i_0}}W_n(z)
=
\epsilon_0 h_n'(z_{i_0})+p_{i_0}a_{i_0}
\ge \frac{s_n}{2(r+1)}
\ge \frac{s_n}{4(r+1)} .
$$

Therefore, by (9) and (10),

$$
\|\nabla V_{\mu_n}(D_nz)\|_2
\ge\sigma_n|\partial_{x_{i_0}}W_n(z)|
\ge\frac{\sigma_cs_n}{4(r+1)} .
\tag{11}
$$

Set

$$
\Lambda_n:=\frac{\sigma_cs_n}{8(r+1)}.
$$

Then the left side of (11) is $> \Lambda_n$. Since $Mm\ge n^2/8$,

$$
\Lambda_n=\frac{\sigma_cMm}{8\beta(r+1)}
\ge\frac{\sigma_c}{64\beta(r+1)}n^2=a_cn^2.
\tag{12}
$$

Now suppose $A=-A$ is a convex Borel set with $\mu_n(A)\ge c$ and

$$
\sup_{y\in A}\|\nabla V_{\mu_n}(y)\|_2\le a_cn^2.
$$

Let $\widetilde A:=D_n^{-1}A$. Then $\widetilde A$ is symmetric convex Borel, $\nu_n(\widetilde A)=\mu_n(A)$, and by (12),

$$
\widetilde A\subseteq\{z:\|\nabla V_{\mu_n}(D_nz)\|_2\le\Lambda_n\}.
\tag{13}
$$

For $x\in E_n$, choose in each block $B_b$ the first index $i_b(x)$ with $1+L_n<|x_{i_b}|\le1+R_n$; this exists by $E_b$ and $N_b^R=0$. Conditional on all absolute values, on the chosen index set, and on all nonchosen coordinates (including the passive vector), the $2^r$ possible signs of $x_{i_b}$ give $2^r$ points of $E_n$ with equal $\nu_n$-density on $E_n$, because $W_n=U_n$ there and $U_n$ depends only on the active absolute values and the passive vector.

We claim $\widetilde A\cap E_n$ contains at most one point of each such fiber. Indeed, suppose two sign patterns $\epsilon\ne\epsilon'$ occur at points $x^\epsilon,x^{\epsilon'}\in\widetilde A\cap E_n$. Since $\widetilde A$ is symmetric, $-x^{\epsilon'}\in\widetilde A$; by convexity,

$$
z:=\frac12(x^\epsilon-x^{\epsilon'})\in\widetilde A.
$$

All passive and nonchosen coordinates of $z$ vanish, and for each selected block $b$,

$$
z_{i_b}=
\begin{cases}
0,&\epsilon_b=\epsilon'_b,\\
\pm|x_{i_b}|,&\epsilon_b\ne\epsilon'_b.
\end{cases}
$$

The set $I=\{b:\epsilon_b\ne\epsilon'_b\}$ is nonempty and has size at most $r$, and for $b\in I$, $1+L_n<|z_{i_b}|\le1+R_n$. Hence $z$ is one of the points covered by (11), so $\|\nabla V_{\mu_n}(D_nz)\|_2>\Lambda_n$, contradicting (13). Thus at most one of the $2^r$ sign patterns can lie in $\widetilde A\cap E_n$.

By disintegration of $\nu_n(\cdot\cap E_n)$ over the Borel data just fixed, or equivalently by Fubini over these finite sign fibers,

$$
\nu_n(\widetilde A\cap E_n)\le2^{-r}\nu_n(E_n).
$$

Combining this with (8),

$$
\mu_n(A)=\nu_n(\widetilde A)
\le\nu_n(\widetilde A\cap E_n)+\nu_n(E_n^c)
\le2^{-r}\nu_n(E_n)+1-\nu_n(E_n)
=1-(1-2^{-r})\nu_n(E_n).
$$

Since $\nu_n(E_n)>\rho_c=(1-c)/(1-2^{-r})$,

$$
\mu_n(A)<1-(1-2^{-r})\rho_c=c,
$$

contradicting $\mu_n(A)\ge c$. Therefore every symmetric convex Borel $A$ with $\mu_n(A)\ge c$ has

$$
\sup_{A}\|\nabla V_{\mu_n}\|_2>a_cn^2.
$$

For this fixed $n$, every admissible selector in the definition of $d_n(c)$ has value $>a_cn^2$, so $d_n(c)\ge a_cn^2$. As $n\ge N_c$ was arbitrary, the theorem follows.
<!-- hyra:end-body -->
