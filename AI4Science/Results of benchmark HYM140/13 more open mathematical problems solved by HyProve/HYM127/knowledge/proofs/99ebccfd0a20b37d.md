# Verified proof

[Back to knowledge](../../KNOWLEDGE.md#fact-99ebccfd0a20b37d)

<!-- hyra:body -->
Write the instance as a finite multiset of constraint indices $E$. For a constraint $C=(f,C_1,\ldots,C_k)$, where $C_\ell$ is its $\ell$-th variable, and marginal vectors $x_1,\ldots,x_k\in\Delta_q$, define

$$
F_C(x_1,\ldots,x_k):=\max\{\mathbb E_{Y\sim \mu} f(Y):\mu\in\Delta([q]^k),\ \operatorname{marg}_\ell\mu=x_\ell\text{ for all }\ell\}.
$$

Once the one-variable marginals $x_v$ are fixed, the basic LP is independent across constraints, so

$$
\operatorname{BLP}(I)=\max_{(x_v)}\frac1m\sum_{C\in E}F_C(x_{C_1},\ldots,x_{C_k}). \tag{1}
$$

For $F_C$, we need two elementary facts. First, it is concave: if $\mu^x,\mu^y$ optimize the left-hand side at tuples $x,y$, then $t\mu^x+(1-t)\mu^y$ is feasible for the convex combination of marginals and has objective $tF_C(x)+(1-t)F_C(y)$. Second, it is $1/2$-Lipschitz for total variation in each coordinate separately. Indeed, given tuples $x,y$, take an optimal coupling $\mu$ for $x$, and for each coordinate independently sample $Y_\ell$ from a maximal-agreement coupling of $x_\ell$ and $y_\ell$, conditioned on $X_\ell$. Then the $Y_\ell$'s have marginals $y_\ell$, and the predicates differ only when some coordinate changes, with probability at most $\sum_\ell\operatorname{TV}(x_\ell,y_\ell)$. Hence

$$
F_C(y)\ge F_C(x)-\sum_\ell\operatorname{TV}(x_\ell,y_\ell),
$$

and symmetry gives

$$
|F_C(x)-F_C(y)|\le \frac12\sum_\ell\|x_\ell-y_\ell\|_1. \tag{2}
$$

Now define the $D$-regularization. Let $E(v):=\{C:v\text{ occurs in }C\}$, counted with multiplicity, and $d(v):=|E(v)|$. The variable copies are $(v,C)$ with $C\in E(v)$; the constraints are $(C,b)$ with $C\in E$, $b\in[D]$, and $(C,b)$ has the same predicate $f_C$ as $C$. For every $v$ and $b$ choose an independent uniform permutation $\pi_{v,b}\in\operatorname{Bij}(E(v))$, and put the $\ell$-th variable of $(C,b)$, where $C_\ell=v$, equal to $(v,\pi_{v,b}(C))$. Denote the resulting random instance by $\Phi_\Pi$. For fixed copy marginals $r=(r_{v,C})$, write

$$
X_r(\Pi):=\frac1{mD}\sum_{C\in E}\sum_{b=1}^D
F_C(r_{C_1,\pi_{C_1,b}(C)},\ldots,r_{C_k,\pi_{C_k,b}(C)}).
$$

Lower bound. For every realization $\Pi$, a feasible basic-LP solution of $I$ with marginals $x_v$ and local distributions $\mu_C$ can be lifted by giving every copy $(v,C)$ marginal $x_v$ and every copy $(C,b)$ local distribution $\mu_C$. Thus $\operatorname{BLP}(\Phi_\Pi)\ge\operatorname{BLP}(I)$ pointwise.

Upper bound. Fix the desired error $\eta\in(0,1)$. Let $\mathcal G$ be a finite $\rho$-net of $\Delta_q$ in $\ell_1$, with $\rho:=\eta/(4k)$; for instance, grid vectors with denominator a sufficiently large integer have size $G:=|\mathcal G|\le (1+4qk/\eta)^q$. The number of incidence copies is $\sum_v d(v)=km$. By (2), rounding every copy marginal to a nearest grid point changes each constraint term by at most $k\rho/2$, so for every $\Pi$,

$$
\operatorname{BLP}(\Phi_\Pi)\le \max_{r\in\mathcal G^{km}}X_r(\Pi)+\frac{k\rho}{2}
=\max_r X_r(\Pi)+\frac{\eta}{8}. \tag{3}
$$

For one fixed $r$, its mean is at most $B:=\operatorname{BLP}(I)$. Indeed, define $p_v:=d(v)^{-1}\sum_{C\in E(v)}r_{v,C}$ for $d(v)>0$. For a fixed original constraint $C$ and layer $b$, the variables $C_1,\ldots,C_k$ are distinct, so the random copy labels $\pi_{C_\ell,b}(C)$ are independent and uniform on $E(C_\ell)$. Iterated concavity of $F_C$ gives

$$
\mathbb E_\Pi F_C(r_{C_1,\pi_{C_1,b}(C)},\ldots,r_{C_k,\pi_{C_k,b}(C)})
\le F_C(p_{C_1},\ldots,p_{C_k}).
$$

Averaging over $C,b$ and applying (1),

$$
\mathbb E_\Pi X_r(\Pi)\le \frac1m\sum_C F_C(p_{C_1},\ldots,p_{C_k})\le B. \tag{4}
$$

We next prove a tail bound for fixed $r$:

$$
\mathbb P_\Pi\bigl[X_r(\Pi)-\mathbb E X_r(\Pi)>t\bigr]\le
\exp\!\left(-\frac{t^2mD}{2k}\right). \tag{5}
$$

Expose all inverse permutations $\pi_{v,b}^{-1}$ value by value: for each pair $(v,b)$, reveal $\pi_{v,b}^{-1}(1),\pi_{v,b}^{-1}(2),\ldots$ in order. This yields a Doob martingale $Z_s$ for $X_r$. At a step belonging to a fixed $(v,b)$, conditioned on the previous reveals, two possible next revealed constraints $C,C'$ can be coupled by taking any completion with $\pi^{-1}(j)=C$ and swapping the domain values $C,C'$ to get a completion with $\pi^{-1}(j)=C'$. The two resulting permutations differ only on $C,C'$, hence only the two constraint copies $(C,b)$ and $(C',b)$ can change. Each term lies in $[0,1]$ and is normalized by $1/(mD)$, so the change in $X_r$ is at most $2/(mD)$. Therefore the conditional expectations attached to different next choices differ by at most $2/(mD)$, and hence every martingale difference satisfies $|Z_s-Z_{s-1}|\le 2/(mD)$. There are $D\sum_v d(v)=Dkm$ reveal steps, so Azuma-Hoeffding gives

$$
\mathbb P[X_r-\mathbb E X_r>t]
\le\exp\!\left(-\frac{2t^2}{Dkm(2/(mD))^2}\right)
=\exp\!\left(-\frac{t^2mD}{2k}\right).
$$

Let $Y:=\max_{r\in\mathcal G^{km}}X_r(\Pi)$. By (4), (5) and a union bound,

$$
\mathbb P[Y>B+t]\le \exp\!\left(km\log G-\frac{t^2mD}{2k}\right). \tag{6}
$$

Set $u:=\eta/8$. Choose an integer $D=D_0(q,k,\eta)$ large enough that

$$
\frac{D u^2}{2k}\ge k\log G+\log\frac{8}{\eta}.
$$

This choice depends only on $q,k,\eta$, not on the instance. Then, since $m\ge1$, (6) with $t=u$ gives $\mathbb P[Y>B+u]\le\eta/8$. Since $0\le Y\le1$,

$$
\mathbb E Y-B\le u+\mathbb P[Y>B+u]\le \frac{\eta}{8}+\frac{\eta}{8}=\frac{\eta}{4}.
$$

Taking expectations in (3) therefore gives

$$
\mathbb E_\Pi\operatorname{BLP}(\Phi_\Pi)\le B+\frac{\eta}{4}+\frac{\eta}{8}
\le B+\eta.
$$

Together with the pointwise lower bound this proves the statement for this $D_0$.
<!-- hyra:end-body -->
