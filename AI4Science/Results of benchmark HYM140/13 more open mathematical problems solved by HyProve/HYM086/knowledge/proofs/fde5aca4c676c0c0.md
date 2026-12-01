# Verified proof

[Back to knowledge](../../KNOWLEDGE.md#fact-fde5aca4c676c0c0)

<!-- hyra:body -->
Let $G,K_0,\psi,\varphi,\lambda_1$ be as in F123/F020; as in F002, $\lambda_1=(p-1)K_0^p$, $\varphi$ is symmetric about $1/2$, $\|\varphi\|_{L^p}=1$, and $-(\Phi(\varphi'))'=\lambda_1\varphi^{p-1}$. Put

$$
C_\varphi:=\|\varphi\|_{L^\infty(0,1)},\qquad \varphi_0:=\varphi(1/2)>0.
$$

Choose

$$
f_0(x):=\mathbf 1_{(0,1/2)}(x)+3\mathbf 1_{(1/2,1)}(x)
$$

(with any value at $1/2$). Then $f_0\in L^\infty$, $f_0\ge0$, and, by symmetry,

$$
I_L^0:=\int_0^{1/2}f_0\varphi\,dx>0,\qquad
I_R^0:=\int_{1/2}^1f_0\varphi\,dx=3I_L^0.
$$

Set

$$
\Delta:=I_R^0-I_L^0>0,\qquad
q_0:=(I_R^0)^{1/(p-1)},\qquad
q:=\frac{q_0\varphi_0}{4}>0.
\tag{1}
$$

Every later forcing will have $I_R=I_R^0$, because all future supports will lie in $(0,1/2)$; hence its total pairing with $\varphi$ is at least $I_R^0$, so the limiting profile amplitude is at least $q_0$.

We construct $f_n$, $\varepsilon_n$, windows $[a_n,b_n]$, cutoffs $x_n$, intervals $J_{n,1},J_{n,2}$, and thresholds $\theta_n$ recursively. Put $\varepsilon_0:=1$ and $B_0:=1/4$. Suppose $n\ge1$ and the construction is complete up to $n-1$, with $f_{n-1}\in L^\infty$, $f_{n-1}\ge0$, $I_L(f_{n-1})<I_R(f_{n-1})$, and

$$
B_{n-1}:=\max\bigl(\{1/4\}\cup\{x_j:j<n\}\bigr)<\frac12.
\tag{2}
$$

Also suppose $\theta_j>0$ has been fixed for every $j<n$. Define a positive $L^2$-budget

$$
\nu_n:=2^{-n}\min\left(\left\{1,\frac{\Delta}{2C_\varphi}\right\}
\cup\left\{\frac{\theta_j}{\varepsilon_j}:j<n\right\}\right).
\tag{3}
$$

The minimum is over a nonempty finite set (it contains $1$ and $\Delta/(2C_\varphi)$), so $\nu_n>0$.

Choose $\varepsilon_n>0$ so small that all following conditions hold:

$$
\varepsilon_n<\min\left\{2^{-n},\varepsilon_{n-1}/2,\frac{\lambda_1(q/2)^{p-1}}{2\|f_{n-1}\|_\infty}\right\};
\tag{4}
$$

active facts F123 and F131 apply to $f_{n-1}$; if $z_{\varepsilon}^{(n-1)}$ denotes the corresponding transformed F123 solution and $c_{n-1}:=(\int f_{n-1}\varphi)^{1/(p-1)}$, then

$$
\|z_{\varepsilon_n}^{(n-1)}-c_{n-1}\varphi\|_{C^1(0,1)}<\frac{q_0\varphi_0}{4}=q;
\tag{5}
$$

and, writing $\xi_n$ for its unique critical point,

$$
\xi_n>B_{n-1},\qquad \xi_n<\frac12,\qquad \varphi(\xi_n)\ge\frac{\varphi_0}{2}.
\tag{6}
$$

Such a choice is possible. Indeed $c_{n-1}\ge q_0$ because $I_R(f_{n-1})=I_R^0$, and F020 gives $z_\varepsilon^{(n-1)}\to c_{n-1}\varphi$ in $C^1$. To obtain (6), take $\delta>0$ with $\varphi\ge\varphi_0/2$ on $[1/2-\delta,1/2]$; set $B':=\max\{B_{n-1},1/2-\delta\}<1/2$. Since $c_{n-1}\varphi'>0$ on $[0,B']$, $C^1$-convergence gives $(z_\varepsilon^{(n-1)})'>0$ there for small $\varepsilon$, hence the unique critical point lies to the right of $B'$. F131 gives $\xi_n<1/2$ once $\varepsilon$ is small enough. F123 supplies the required transverse root. Set $\lambda_n:=\lambda_1+\varepsilon_n$, and write $z_*:=z_{\varepsilon_n}^{(n-1)}$, $\xi:=\xi_n$.

By (6) and (5),

$$
z_*(\xi)\ge c_{n-1}\varphi(\xi)-q
\ge \frac{q_0\varphi_0}{2}-q=q.
\tag{7}
$$

Choose $\delta_z>0$ such that

$$
|z_*(x)-z_*(\xi)|<\frac q4
\quad\text{whenever }|x-\xi|<\delta_z .
\tag{8}
$$

Choose a tolerance $\eta_n>0$ so small that active fact F110 applies with this tolerance and

$$
\eta_n<
\min\left\{
\nu_n,\ \xi-B_{n-1},\ \frac12-\xi,\ \delta_z
\right\}.
\tag{9}
$$

F110 then gives $\ell_{\eta_n}>0$ such that for every $0<\ell<\ell_{\eta_n}$ there are $a_\ell,b_\ell,z_\ell,f_\ell$ with $b_\ell-a_\ell=\ell$, $|a_\ell-\xi|<\eta_n$, $b_\ell<\xi+\eta_n$, $\|f_\ell-f_{n-1}\|_{L^2}<\eta_n$, and $z_\ell\to z_*$ in $C^1$ as $\ell\downarrow0$. Choose $0<\ell_n<\ell_{\eta_n}$ so small that

$$
\|z_{\ell_n}-z_*\|_{C^1(0,1)}<\frac q4.
\tag{10}
$$

Set $a_n:=a_{\ell_n}$, $b_n:=b_{\ell_n}$, $z_n:=z_{\ell_n}$, $f_n:=f_{\ell_n}$, and $c_n:=z_n(a_n)$. By (9),

$$
a_n>B_{n-1},\qquad b_n<\frac12 .
\tag{11}
$$

By $a_n\in(\xi-\delta_z,\xi+\delta_z)$, (8), (10), and (7),

$$
c_n=z_n(a_n)\ge z_*(a_n)-\frac q4
\ge z_*(\xi)-\frac q2\ge\frac q2 .
\tag{12}
$$

Inside $[a_n,b_n]$, $f_n=\lambda_n c_n^{p-1}/\varepsilon_n$; outside, $f_n=f_{n-1}$. Hence, by (4) and (12),

$$
f_n\ge f_{n-1}\quad\text{a.e. on }(0,1).
\tag{13}
$$

Define

$$
g_n:=f_n-f_{n-1}.
$$

Then $g_n\ge0$, $g_n\in L^\infty$, $g_n$ is supported in $[a_n,b_n]$, and

$$
\|g_n\|_{L^2}<\eta_n<\nu_n.
\tag{14}
$$

Moreover $b_n<1/2$, so $I_R(f_n)=I_R(f_{n-1})=I_R^0$, and

$$
\int g_n\varphi\le C_\varphi\|g_n\|_{L^1}\le C_\varphi\|g_n\|_{L^2}
< C_\varphi\nu_n.
\tag{15}
$$

From the definition of $\nu_n$,

$$
\sum_{k=1}^\infty\nu_k\le\sum_{k=1}^\infty2^{-k}\frac{\Delta}{2C_\varphi}
=\frac{\Delta}{2C_\varphi},
\tag{16}
$$

because $\nu_k\le2^{-k}\Delta/(2C_\varphi)$. Therefore, for every $m$,

$$
I_L(f_m)\le I_L^0+C_\varphi\sum_{k=1}^m\nu_k
<I_L^0+\frac{\Delta}{2},
\qquad I_R(f_m)=I_R^0=I_L^0+\Delta,
\tag{17}
$$

so

$$
I_R(f_m)-I_L(f_m)>\frac{\Delta}{2}>0.
\tag{18}
$$

Thus the induction hypothesis on the strict half-gap persists.

Now choose

$$
x_n:=\frac{b_n+1/2}{2}.
\tag{19}
$$

Then $b_n<x_n<1/2$. By F110, $z_n$ is a positive solution with a flat segment on $[a_n,b_n]$, and F110's final assertion says the hypotheses of F100 hold. Active fact F142, applied with $x_\diamond=x_n$ and $\rho=1$, gives two disjoint compact intervals $J_{n,1},J_{n,2}\subset(z_n'(0),z_n'(0)+1)$, constants $\kappa_n,\eta_{0,n},\mu_n>0$, and opposite terminal signs, all satisfying the baseline hypotheses of F137 for the datum $f_n$, the parameter $\varepsilon_n$, and $x_0=x_n$. Apply F137 with $\gamma=2$ to these data and fix one admissible threshold; denote it by $\theta_n>0$. This completes the recursive construction. Since $\varepsilon_n<\varepsilon_{n-1}/2$, $\varepsilon_n\downarrow0$. Also $B_n=\max(B_{n-1},x_n)=x_n<1/2$, so (2) holds at the next step.

By (14) and the part $\nu_n\le2^{-n}$ in (3),

$$
\sum_{n=1}^\infty\|g_n\|_{L^2}<\infty.
\tag{20}
$$

Since $f_n=f_0+\sum_{k=1}^n g_k$, the series converges in $L^2(0,1)$. Let

$$
f:=f_0+\sum_{k=1}^\infty g_k\in L^2(0,1).
\tag{21}
$$

The cone of nonnegative $L^2$-functions is closed, and every partial sum $f_n$ is nonnegative, so $f\ge0$. Also $f\ge f_0$ in $L^2$-order, hence $f\not\equiv0$.

Fix $j\ge1$. For $k>j$, the construction gives

$$
a_k>B_{k-1}\ge x_j,
\tag{22}
$$

so $g_k=0$ on $[0,x_j]$. Put

$$
G_j:=\sum_{k=j+1}^\infty g_k=f-f_j\in L^2(0,1).
\tag{23}
$$

Then $G_j\ge0$ and $G_j=0$ a.e. on $[0,x_j]$. Moreover, for every $k>j$, the definition of $\nu_k$ gives $\nu_k\le2^{-k}\theta_j/\varepsilon_j$; hence, using (14),

$$
\varepsilon_j\|G_j\|_{L^2}
\le\varepsilon_j\sum_{k=j+1}^\infty\|g_k\|_{L^2}
\le\varepsilon_j\sum_{k=j+1}^\infty2^{-k}\frac{\theta_j}{\varepsilon_j}
=\theta_j\sum_{k=j+1}^\infty2^{-k}
<\theta_j.
\tag{24}
$$

Thus active fact F137 may be applied with $f_0=f_j$, $g=G_j$, $\varepsilon=\varepsilon_j$, $\lambda=\lambda_j$, $x_0=x_j$, and the two intervals $J_{j,1},J_{j,2}$. It gives two distinct positive $C^1$ shooting solutions $Z_{j,i}^{\infty}$ with $R=\Phi(Z')\in AC([0,1])$,

$$
(Z_{j,i}^{\infty})'=\Theta(R),\qquad
R'=-\lambda_j\Phi(Z_{j,i}^{\infty})+\varepsilon_j f(x),
$$

and

$$
Z_{j,i}^{\infty}(0)=Z_{j,i}^{\infty}(1)=0,\qquad
Z_{j,i}^{\infty}>0\text{ on }(0,1).
\tag{25}
$$

Since the solution is positive, $\Phi(Z)=Z^{p-1}$. Thus for every $j\ge1$, the scaled transformed Dirichlet problem with final datum $f$ at $\lambda_j=\lambda_1+\varepsilon_j$ has at least two distinct positive solutions. The sequence $\varepsilon_j\downarrow0$ by construction.
<!-- hyra:end-body -->
