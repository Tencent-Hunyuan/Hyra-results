# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-a07c3e2b30bfca99)

<!-- hyra:body -->
# Interface preflight details — not a fact

Notation. In the U2 lane take $p=3$, $\Omega=(0,1)$, $\gamma=2$, $\Phi(s)=|s|s$, $\Theta=\Phi^{-1}$, $\varepsilon_n\downarrow0$, $\lambda_n=\lambda_1+\varepsilon_n$. P176 already specifies the later F154-to-H bridge; this note stops at the construction of the fixed $G_\star$ family from F137.

## 1. Final shooting root to weak transformed solution

Use the following conversion after every final application of F137. Fix $\varepsilon>0$, $\lambda>0$ (in G, $\lambda=\lambda_1+\varepsilon$), and $f_\infty\in L^2(0,1)$. Suppose F137 supplies a Caratheodory solution $(Z,R)$ of

$$
Z'=\Theta(R),\qquad R'=-\lambda\Phi(Z)+\varepsilon f_\infty(x)\quad\text{a.e.},\qquad Z(0)=0,\quad Z(1)=0,
$$

and suppose F137's conclusion gives $Z>0$ on $(0,1)$. Since $Z,R$ are absolutely continuous, $Z$ is bounded on $[0,1]$; hence $\Phi(Z)=\Phi\circ Z$ is bounded and continuous. As $f_\infty\in L^2$, the second equation gives $R'\in L^2(0,1)$, so $R\in W^{1,2}(0,1)$ and, in one dimension, has a continuous representative. Fix that representative. Then $x\mapsto\Theta(R(x))$ is continuous. The absolutely continuous function

$$
\widetilde Z(x):=\int_0^x\Theta(R(s))\,ds
$$

has derivative $\Theta(R(x))$ everywhere. Since $Z'\equiv\widetilde Z'$ a.e. and $Z(0)=\widetilde Z(0)=0$, $Z=\widetilde Z$ everywhere. Thus $Z\in C^1([0,1])$ and $\Phi(Z')=R$ everywhere. In particular $Z'$ is bounded, so $Z\in W^{1,3}(0,1)$.

The endpoint values imply $Z\in W^{1,3}_0(0,1)$. One concrete justification is to multiply by smooth cutoffs $\chi_\delta$ that vanish at distance $\le\delta$ from $\{0,1\}$, equal $1$ on $[2\delta,1-2\delta]$, and satisfy $|\chi_\delta'|\le C/\delta$. Since $Z(0)=Z(1)=0$, $|Z(x)|\le\|Z'\|_\infty\operatorname{dist}(x,\{0,1\})$; consequently $\|(1-\chi_\delta)Z\|_{L^3}=O(\delta^{4/3})$, $\|Z\chi_\delta'\|_{L^3}=O(\delta^{1/3})$, and $\|(1-\chi_\delta)Z'\|_{L^3}=O(\delta^{1/3})$. Hence $\chi_\delta Z\to Z$ in $W^{1,3}$, after standard mollification of compactly supported $C^1$ functions if $C_c^\infty$ approximants are desired.

Let $\eta\in W^{1,3}_0(0,1)$, represented by its absolutely continuous version with $\eta(0)=\eta(1)=0$. In one dimension $\eta$ is bounded, so $R'\eta\in L^1$; also $R\in C([0,1])$ and $\eta'\in L^3$, so $R\eta'\in L^1$. The product $R\eta$ is absolutely continuous with derivative $R'\eta+R\eta'$ a.e., and has zero boundary values. The fundamental theorem of calculus therefore gives

$$
0=\int_0^1(R\eta)'\,dx=\int_0^1R'\eta\,dx+\int_0^1R\eta'\,dx .
$$

Using $\Phi(Z')=R$, $Z>0$, and $R'=-\lambda Z^2+\varepsilon f_\infty$ a.e.,

$$
\int_0^1\Phi(Z')\eta'\,dx
=\int_0^1R\eta'\,dx
=-\int_0^1R'\eta\,dx
=\int_0^1(\lambda Z^2-\varepsilon f_\infty)\eta\,dx .
$$

In G, insert $\lambda=\lambda_n$ and the same fixed $f_\infty$. This is exactly the $p=3$ scaled transformed identity in $G_\star$. F137's roots from the two disjoint F178 intervals have different initial slopes, hence yield distinct $Z$'s. This argument never assumes $R\in C^1$, so it is valid for the final possibly unbounded $L^2$ forcing; it repairs the same root-to-weak gap that V313/E045 identified in a different theorem.

## 2. F177 supplement: make each increment nonnegative

At a finite insertion stage, write the E-admissible base as $(z_*,R_*)$ with parameter $(\varepsilon,\lambda=\lambda_1+\varepsilon)$, bounded datum $f_0\ge0$, and F177 constants $x_-<\xi<x_+$, $m>0$ satisfying $R_*'\le-m$ a.e. on $[x_-,\xi]\cup[\xi,x_+]$. Fix $\eta<\eta_*$ and apply active F177. Keep the indexed family $(z_\ell,a_\ell,b_\ell,f_\ell)$ supplied for $0<\ell<\ell_\eta$. F177 asserts $z_\ell\to z_*$ in $C^1$ as $\ell\downarrow0$, $x_-<a_\ell<b_\ell<x_+$, $f_\ell=f_0$ off $[a_\ell,b_\ell]$, $z_\ell=c_\ell>0$ on $[a_\ell,b_\ell]$, $f_\ell=\lambda c_\ell^2/\varepsilon$ there, and $\|f_\ell-f_0\|_2<\eta$.

Choose $M:=\|z_*\|_\infty+1$. Since $\Phi$ is uniformly continuous on $[-M,M]$ and $\lambda>0$, choose $\delta\in(0,1)$ such that $\lambda|\Phi(s)-\Phi(t)|<m/2$ whenever $|s|,|t|\le M$ and $|s-t|<\delta$. By $C^1$ convergence, shrink $\ell_\eta$ to a positive $\ell_\eta'$ so that $\|z_\ell-z_*\|_\infty<\delta$ for every $0<\ell<\ell_\eta'$. Then $z_\ell$ and $z_*$ have sup norm at most $M$, and

$$
\lambda\Phi(z_\ell(x))\ge\lambda\Phi(z_*(x))-\frac m2
\quad\text{for all }x\in[0,1].
$$

For any $0<\ell<\ell_\eta'$, F177 still gives all its displayed conclusions, including $x_-<a_\ell<b_\ell<x_+$. Since $[a_\ell,b_\ell]\subset(x_-,x_+)=[x_-,\xi]\cup[\xi,x_+]$, at a.e. $x\in[a_\ell,b_\ell]$ (ignoring at most the singleton $\xi$ and any null set where the derivative inequality or equation is not yet represented) we have $R_*'(x)\le-m$. The base equation gives

$$
\varepsilon f_0(x)=\lambda\Phi(z_*(x))+R_*'(x)
\le\lambda\Phi(z_*(x))-m.
$$

On the same set,

$$
\varepsilon f_\ell(x)=\lambda c_\ell^2=\lambda\Phi(z_\ell(x))
\ge\lambda\Phi(z_*(x))-\frac m2.
$$

Therefore

$$
\varepsilon(f_\ell(x)-f_0(x))
\ge -\frac m2-R_*'(x)\ge \frac m2>0.
$$

Outside $[a_\ell,b_\ell]$, $f_\ell-f_0=0$. Thus $h_\ell:=f_\ell-f_0\ge0$ a.e. and $\operatorname{supp}h_\ell\subset[a_\ell,b_\ell]$; the bound $\|h_\ell\|_2<\eta$ is unchanged because it was already part of F177 for this $\eta$. High4 should choose $0<\ell_m<\ell_{\eta_m}'$ at stage $m$, not merely $0<\ell_m<\ell_{\eta_m}$.

## 3. Verification of the online left-of-centre schedule

Start with

$$
f_0(x):=1\quad(0<x<1/2),\qquad f_0(x):=2\quad(1/2<x<1).
$$

For the normalized profile $\varphi$ of F183/F184, symmetry gives

$$
\Delta:=I_R(f_0)-I_L(f_0)>0,\qquad I_L(f_0),I_R(f_0)>0.
$$

Set $\Sigma:=\min\{1,\Delta/(4\|\varphi\|_2)\}$. At stage $n$, after F178/F137 have produced $\theta_n>0$, set $r_n:=\theta_n/\varepsilon_n$. At stage $m$, before choosing $\eta_m$, all $r_n$ with $n<m$ are known, so define

$$
B_m:=\min\left\{\Sigma2^{-m},\ \min_{n<m}2^{-(m-n)}r_n/4\right\},
$$

with the empty minimum treated as $+\infty$. Let $c_0:=0$ and, for $m>1$, $c_{m-1}:=x_{0,m-1}$.

Choose stage parameters in this order. After $f_{m-1}\in L^\infty_+$ is fixed, choose $\varepsilon_m>0$ smaller than $\varepsilon_{m-1}/2$ (with $\varepsilon_0=1$), $2^{-m}$, the F183 admissibility threshold $\varepsilon_E(f_{m-1})$, and the F184 side threshold $\sigma(f_{m-1})$ furnished by the active statements and their shrinkable $\varepsilon_0$'s. If $m>1$, also impose the following F179 threshold $\tau(f_{m-1},c_{m-1})$. Let $z_\varepsilon=-\sqrt\varepsilon\,u_\varepsilon$ be the F183 profile. F179 gives $z_\varepsilon\to\sqrt A\,\varphi$ in $C^1$, where $A=\int f_{m-1}\varphi>0$. Since $c_{m-1}<1/2$, $\varphi'(c_{m-1})>0$; choose $\tau$ so that $z_\varepsilon'(c_{m-1})>0$. F183 says $R_\varepsilon=\Phi(z_\varepsilon')$ has exactly one zero $\xi_m$, is positive before it, and negative after it; hence $R_\varepsilon(c_{m-1})>0$ forces $c_{m-1}<\xi_m$. F184 and the maintained inequality $I_L(f_{m-1})<I_R(f_{m-1})$ then give $\xi_m<1/2$. For $m=1$, F183 gives $\xi_1>1/4$ and F184 gives $\xi_1<1/2$. Thus in all cases $c_{m-1}<\xi_m<1/2$, with $c_0=0$.

Now choose

$$
0<\eta_m<\min\left\{B_m,\ \eta_*,\ \frac{\xi_m-c_{m-1}}2,\ \frac{1/2-\xi_m}2\right\},
$$

where $\eta_*$ is F177's admissibility radius at $z_{\varepsilon_m}(f_{m-1})$. Apply F177 and then the supplement of Section 2; choose $0<\ell_m<\ell_{\eta_m}'$ and set $h_m:=f_m-f_{m-1}$. Then $h_m\ge0$, $\|h_m\|_2<\eta_m$, $\operatorname{supp}h_m\subset[a_m,b_m]$, and

$$
c_{m-1}<a_m<b_m<1/2.
$$

Set $x_{0,m}:=(b_m+1/2)/2$. Then $b_m<x_{0,m}<1/2$. Since $b_m>c_{m-1}$ and $1/2>c_{m-1}$, also $x_{0,m}>c_{m-1}$; therefore $(x_{0,m})$ is strictly increasing. For $m>k$,

$$
a_m>c_{m-1}=x_{0,m-1}\ge x_{0,k}>b_k,
$$

so $b_k<x_{0,k}<a_m$. This is the support-containment requirement.

The weighted side invariant is stable. Since every $h_j$ is nonnegative and supported below $1/2$,

$$
I_R(f_m)=I_R(f_0),\qquad
I_L(f_m)=I_L(f_0)+\sum_{j\le m}\int_0^{1/2}h_j\varphi.
$$

Also $\eta_j<\Sigma2^{-j}$, so

$$
\sum_{j\le m}\int_0^{1/2}h_j\varphi
\le\|\varphi\|_2\sum_{j\le m}\|h_j\|_2
<\|\varphi\|_2\sum_{j\le m}\eta_j
<\|\varphi\|_2\Sigma
\le\Delta/4.
$$

Hence $I_R(f_m)-I_L(f_m)>3\Delta/4$. Thus both half projections stay positive and the F184 hypothesis $I_L<I_R$ is available at the next finite stage. Each $f_m$ remains bounded because only finitely many bounded increments have been added.

Apply F178 to the inserted profile at stage $m$ with $x_\diamond=x_{0,m}$; F177's additional conclusions are exactly F178 hypotheses 1--4. F178 returns two disjoint intervals $J_{m,1},J_{m,2}$, sign brackets, and constants $\kappa,\eta_0,\mu$ satisfying F137's uniform hypotheses with $x_0=x_{0,m}$. Then apply F137 with $p=3$, $\gamma=2$, $\lambda=\lambda_m$, $\varepsilon=\varepsilon_m$, bounded $f_0=f_m$, these intervals and constants; it returns the stage threshold $\theta_m>0$. This is the only point at which $\theta_m$ is used, and it is then used only to restrict later $\eta$'s through $B_{m+1},B_{m+2},\ldots$; hence the schedule is online, not circular.

Because $\eta_m<\Sigma2^{-m}$, $\sum_m\|h_m\|_2<\sum_m\eta_m<\Sigma<\infty$. Define $f_\infty(x):=\lim_{m\to\infty}f_m(x)$ after discarding a null set; the sequence is nondecreasing a.e. because $h_m\ge0$. The $L^2$-norms are bounded, so monotone convergence of $f_m^2$ gives $f_\infty\in L^2$; dominated convergence of $(f_\infty-f_m)^2\le f_\infty^2$ gives $f_m\to f_\infty$ in $L^2$. Thus $f_\infty\ge0$, $f_\infty\not\equiv0$, and $f_\infty\in L^\gamma$ with $\gamma=2>N=1$. For fixed $n$ and $m>n$, $\operatorname{supp}h_m\subset[a_m,b_m]\subset(x_{0,n},1)$. Hence $g_n:=f_\infty-f_n=\sum_{m>n}h_m$ is nonnegative and vanishes a.e. on $[0,x_{0,n}]$. Moreover

$$
\|g_n\|_2\le\sum_{m>n}\|h_m\|_2<\sum_{m>n}\eta_m.
$$

For each $m>n$, the definition of $B_m$ gives $\eta_m<2^{-(m-n)}r_n/4$, so

$$
\sum_{m>n}\eta_m<\sum_{j\ge1}2^{-j}r_n/4=r_n/4.
$$

Therefore

$$
\varepsilon_n\|g_n\|_2<\varepsilon_n r_n/4=\theta_n/4<\theta_n.
$$

Thus F137 applies at the final $L^2$ datum with $f_0=f_n$ and $g=g_n$. It preserves one root in each of the two F178 intervals and gives positivity. Section 1 converts those two roots to the two positive $W^{1,3}_0$ weak solutions required by $G_\star$ at $\varepsilon_n$.

Conclusion. The P177 induction has no further interface defect once the F177 $\ell$-shrink is added and F179 is explicitly combined with F183 (and F184 for the left side). The F137-to-weak passage is the other mandatory addition; it is valid for unbounded $L^2$ final data by integrating by parts with $R\in W^{1,2}$, not $C^1$. This report is interface preflight only, not certification or a self-audit of F137.
<!-- hyra:end-body -->
