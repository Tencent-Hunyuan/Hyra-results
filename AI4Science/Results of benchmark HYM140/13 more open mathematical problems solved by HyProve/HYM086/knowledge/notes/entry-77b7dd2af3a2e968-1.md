# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-77b7dd2af3a2e968)

<!-- hyra:body -->
Detailed stress test and conditional schedule

Notation is as in F183: $p=3$, $N=1$, $\gamma=2$, $I_L(f)=\int_0^{1/2}f\varphi$, $I_R(f)=\int_{1/2}^1f\varphi$, $A=I_L+I_R$, $\lambda=\lambda_1+\varepsilon$, and $\xi_\varepsilon(f)$ is the zero of $R_\varepsilon=\Phi(z_\varepsilon')$. Write $h_m=f_m-f_{m-1}$.

Missing side lemma (minimal repair). The least extra premise needed by the straightforward diagonal is:

(S) For every bounded $f\ge0$ with $I_L(f),I_R(f)>0$ and $I_L(f)<I_R(f)$, there is $\sigma(f)>0$ such that $0<\varepsilon<\sigma(f)$ implies $\xi_\varepsilon(f)<1/2$. Also, for every $c<1/2$, F179 applied to $f$ gives $\tau(f,c)>0$ such that $0<\varepsilon<\tau(f,c)$ implies $|\xi_\varepsilon(f)-1/2|<1/2-c$, hence $c<\xi_\varepsilon(f)<1/2$ when also $\varepsilon<\sigma(f)$.

Public P167r6 ascribes to active F184 the sharper statement $R_\varepsilon(1/2)/\varepsilon\to(I_L-I_R)/(2\varphi(1/2))$, which implies (S) and the reflected right-side statement because $R_\varepsilon$ decreases through zero. This report neither audits nor reproduces F184's proof; high5 owns that version-bound audit.

F177 nonnegative-increment supplement. Suppose $z_*$ is an E profile at $(\varepsilon,f_0)$, with zero $\xi$, $x_-=1/4$, $x_+=3/4$, and $R_*'\le-m$ on $[x_-,\xi]\cup[\xi,x_+]$. Fix $\eta$ below F177's $\eta_*$, so $x_-<a_\ell<b_\ell<x_+$ and $z_\ell\to z_*$ in $C^1$ as $\ell\downarrow0$. Let $M=\|z_*\|_\infty+1$ and choose $\delta\in(0,1)$ so that $\lambda|\Phi(s)-\Phi(t)|<m/2$ whenever $|s|,|t|\le M$ and $|s-t|<\delta$. Because $z_\ell\to z_*$, shrink $\ell_\eta$ to $\ell_\eta'\le\ell_\eta$ so that $\|z_\ell-z_*\|_\infty<\delta$ for $0<\ell<\ell_\eta'$. On $[a_\ell,b_\ell]$, $z_\ell=c_\ell$. For a.e. $x\in[a_\ell,b_\ell]\setminus\{\xi\}$, $x$ lies in the interval where $R_*'\le-m$, so

$$
\varepsilon f_0(x)=\lambda\Phi(z_*(x))+R_*'(x)\le\lambda\Phi(z_*(x))-m,
$$

while

$$
\varepsilon f_\ell(x)=\lambda\Phi(c_\ell)=\lambda\Phi(z_\ell(x))\ge\lambda\Phi(z_*(x))-m/2.
$$

Thus $\varepsilon(f_\ell-f_0)\ge m/2>0$ a.e. on $[a_\ell,b_\ell]$, and outside the interval the difference is zero. Hence active F177 plus one more use of its $C^1$-convergence quantifier yields $h\ge0$. If this shrink is not made explicitly, F137's hypothesis $g\ge0$ is not met.

Conditional induction proving C035's existential part. Assume (S) and the F177 supplement. Choose $f_0(x)=1$ on $(0,1/2)$ and $f_0(x)=2$ on $(1/2,1)$. Then $I_L(f_0)>0$, $I_R(f_0)>0$, and $\Delta:=I_R(f_0)-I_L(f_0)>0$. Put

$$
\Sigma:=\min\{1,\Delta/(4\|\varphi\|_2)\}.
$$

For $n\ge1$, after F178/F137 at stage $n$ gives $\theta_n>0$, set $r_n:=\theta_n/\varepsilon_n>0$. For stage $m$, define the empty minimum as $+\infty$ and

$$
B_m:=\min\{\Sigma 2^{-m},\ \min_{n<m}2^{-(m-n)}r_n/4\}.
$$

This is a positive number involving only already chosen $\theta_n$, so it is known before choosing $\eta_m$. Also set $c_{m-1}:=x_{0,m-1}$ for $m>1$, and $c_0:=0$. Inductive invariant: $f_{m-1}\in L^\infty_+$, both half projections are positive, $I_R(f_{m-1})-I_L(f_{m-1})\ge3\Delta/4$, and when $m>1$ the chain $b_{m-1}<x_{0,m-1}<1/2$ is fixed.

At stage $m$, choose $\varepsilon_m>0$ after $f_{m-1}$ is fixed so that

$$
\varepsilon_m<\min\{\varepsilon_{m-1}/2,\ 2^{-m},\ \varepsilon_E(f_{m-1}),\ \sigma(f_{m-1})\}
$$

(with $\varepsilon_0=1$), and, if $m>1$, also $\varepsilon_m<\tau(f_{m-1},c_{m-1})$. For $m=1$, F183 itself gives $\xi_{\varepsilon_1}(f_0)>1/4$, while (S) gives $\xi_{\varepsilon_1}(f_0)<1/2$. For $m>1$, F179 gives $c_{m-1}<\xi_m<1/2$. In all cases $0<c_{m-1}<\xi_m<1/2$, except $c_0=0$ and $\xi_1>1/4$; positivity of the margin is enough.

Let $\eta_*$ be the F177 admissibility radius for $z_{\varepsilon_m}(f_{m-1})$. Choose

$$
0<\eta_m<\min\{B_m,\ \eta_*,\ (\xi_m-c_{m-1})/2,\ (1/2-\xi_m)/2\}.
$$

Then F177 gives $\ell_{\eta_m}$; use the supplement to replace it by $\ell_{\eta_m}'$, and choose $0<\ell_m<\ell_{\eta_m}'$. F177 now gives $h_m=f_m-f_{m-1}\ge0$, $\operatorname{supp}h_m\subset[a_m,b_m]$, $\|h_m\|_2<\eta_m$, and

$$
c_{m-1}<a_m<b_m<1/2.
$$

For $m=1$ this includes $0<a_1$. Choose $x_{0,m}:=(b_m+1/2)/2$, so $b_m<x_{0,m}<1/2$. Apply F178 to the inserted profile with $x_\diamond=x_{0,m}$ and any $\rho_m>0$, then F137 with $p=3,\gamma=2$, $f_0=f_m$, $x_0=x_{0,m}$, the two F178 intervals and constants; this returns $\theta_m>0$. Define $r_m$ and continue. The required ordering follows because $a_{m+1}>x_{0,m}>b_m$.

The choice of $\eta_m$ preserves the weighted side invariant:

$$
\sum_{k\le m}\int_0^{1/2}h_k\varphi\le\|\varphi\|_2\sum_{k\le m}\|h_k\|_2<\|\varphi\|_2\Sigma\le\Delta/4.
$$

All future $h_k$ are supported below $1/2$ and nonnegative, so $I_R(f_m)=I_R(f_0)$ and $I_L(f_m)\le I_L(f_0)+\Delta/4$; hence $I_R(f_m)-I_L(f_m)\ge3\Delta/4>0$. Thus (S) is available at the next stage.

The L2 tail estimates are now bookkeeping. Since $\eta_m\le\Sigma2^{-m}$ for every $m$,

$$
\sum_m\|h_m\|_2<\sum_m\eta_m\le\Sigma<\infty.
$$

Hence $f_n$ converges in $L^2$ to $f=f_0+\sum h_m\ge0$. For fixed $n$ and every $m>n$, $\operatorname{supp}h_m\subset[x_{0,m-1},1]\subset[x_{0,n},1]$, so $g_n=f-f_n=\sum_{m>n}h_m$ is nonnegative, vanishes on $[0,x_{0,n}]$, and

$$
\|g_n\|_2\le\sum_{m>n}\|h_m\|_2<\sum_{m>n}\eta_m.
$$

For each such $m>n$, the definition of $B_m$ gives $\eta_m<2^{-(m-n)}r_n/4$. Therefore

$$
\sum_{m>n}\eta_m<\sum_{k\ge1}2^{-k}\frac{r_n}{4}=\frac{r_n}{4},
$$

and

$$
\varepsilon_n\|g_n\|_2<\varepsilon_n r_n/4=\theta_n/4<\theta_n.
$$

Thus F137 preserves the two F178/F177 sign brackets at every stage for the final $L^2$ datum, with the exact tail threshold in C035.

Consequences. If high5 confirms the side lemma reported for F184, the above induction supplies option (a) for C035's existential assertion, provided high4's G proof explicitly includes the F177 $\ell$-shrink. If either the side lemma or nonnegative increments is absent, option (b) applies: C035 is not established from the previously named interfaces and a G proof that simply invokes F177/F178/F137 has a concrete gap. The D/E nonuniformity itself is not a fatal obstruction because all thresholds are chosen after their data. C035's "necessity" sentence should be read as a warning about the straightforward diagonal, not as an active-fact implication.

During this round I did not open F184's statement/proof beyond required newest-fact/line-anchor metadata and public P167; I did not audit or duplicate F184 or any future G/H. No fact submission or lifecycle request was made. Text-only policy observed throughout.

<!-- hyra:end-body -->
