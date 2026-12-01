# Verified proof

[Back to knowledge](../../KNOWLEDGE.md#fact-c9ac151e688ddbfb)

<!-- hyra:body -->
Let $D=\{|z|<1\}$ and $\mathbb T=\{|z|=1\}$. Fix the positive integers $N,m$, the data $c,s_k,a_k$, and choices $d,\ell_k$ as in the statement. Since $m\ge1$, such a $d$ exists; since $a_k\ne0$, such an $\ell_k$ exists.

For fixed $k$, the formula

$$
L_k(z)=\ell_k+\int_0^1\frac{z}{tz-a_k}\,dt
$$

defines a holomorphic function on $D$: on each compact disk $|z|\le r<1$, the integrand is continuous in $(t,z)$ and holomorphic in $z$, with a uniform bound because $|tz|\le r<1\le |a_k|$. Differentiation under the integral sign gives

$$
L_k'(z)=\int_0^1\frac{\partial}{\partial z}\frac{z}{tz-a_k}\,dt
=\int_0^1\frac{-a_k}{(tz-a_k)^2}\,dt.
$$

For each fixed $z\in D$,

$$
\frac{d}{dt}\frac{t}{tz-a_k}
=\frac{tz-a_k-tz}{(tz-a_k)^2}
=-\frac{a_k}{(tz-a_k)^2},
$$

so

$$
L_k'(z)=\left[\frac{t}{tz-a_k}\right]_{t=0}^{t=1}
=\frac1{z-a_k}.
$$

Thus $e^{-L_k(z)}(z-a_k)$ has derivative $0$ on the connected set $D$, and at $z=0$ its value is $e^{-\ell_k}(-a_k)=1$. Hence

$$
e^{L_k(z)}=z-a_k\qquad(z\in D).
$$

Therefore

$$
g(z)=d\exp\!\left(\sum_{k=1}^Ns_kL_k(z)\right)
$$

is holomorphic and zero-free on $D$, and

$$
g(z)^m=d^m\prod_{k=1}^N e^{ms_kL_k(z)}
=c\prod_{k=1}^N(z-a_k)^{ms_k}=P(z),
$$

because $d^m=c$, $e^{L_k}=z-a_k$, and $ms_k$ is a positive integer.

If $f$ is holomorphic on $D$ and $f^m=P$, then $g$ is zero-free on $D$, so $h=f/g$ is holomorphic. Also $h^m=f^m/g^m=1$. The image of the connected set $D$ under $h$ lies in the finite set of $m$-th roots of unity, hence is one point; so $h\equiv\omega$ for a unique $\omega$ with $\omega^m=1$. This proves the asserted classification.

Now fix such an $f=\omega g$. For $0<r<1$,

$$
|f(r\zeta)|
=|d|\prod_{k=1}^N|r\zeta-a_k|^{s_k}
\tag{1}
$$

for every $\zeta\in\mathbb T$, because $|\omega|=1$ and $|e^{sL_k}|=|e^{L_k}|^s=|z-a_k|^s$.

Suppose first that $I(\zeta)=\{k:a_k=\zeta\}=\varnothing$. Then the compact segment $[0,\zeta]$ does not meet any $a_k$: if $|a_k|>1$ this is immediate, and if $|a_k|=1$, the segment has modulus $<1$ except at $\zeta$, while $a_k\ne\zeta$. Hence there is $\delta>0$ such that $|t\zeta-a_k|\ge\delta$ for all $t\in[0,1]$ and all $k$. Dominated convergence gives

$$
L_k(r\zeta)\longrightarrow
\Lambda_k(\zeta)=\ell_k+\int_0^1\frac{\zeta}{t\zeta-a_k}\,dt
$$

as $r\uparrow1$. Exponentiating gives the displayed formula for $F(\zeta)$ in the non-root case. Multiplying (1) by the limit process also gives

$$
|F(\zeta)|=|d|\prod_{k=1}^N|\zeta-a_k|^{s_k}
=|c|^{1/m}\prod_{k=1}^N|\zeta-a_k|^{s_k}.
\tag{2}
$$

Suppose next that $I(\zeta)\ne\varnothing$. For $k\in I(\zeta)$, $|r\zeta-a_k|=1-r$, while for $k\notin I(\zeta)$ the factors $|r\zeta-a_k|^{s_k}$ remain bounded as $r\uparrow1$. Since at least one $s_k\ge1$ belongs to $I(\zeta)$, (1) gives $|f(r\zeta)|\to0$. Thus $F(\zeta)=0$. The same limiting calculation in (1) gives (2); both sides are $0$ because at least one factor $|\zeta-a_k|$ is zero.

Continuity of $F$ follows from the two descriptions. On an arc containing no boundary root, every $\Lambda_k$ depends continuously on $\zeta$: a small arc avoiding all $a_k$ has a positive lower bound for $|t\eta-a_k|$, uniformly in $t$, so dominated convergence gives continuity of the integral, and the exponential formula is continuous. At a boundary root $b$, formula (2) shows $|F(\eta)|\to0=|F(b)|$ as $\eta\to b$ on $\mathbb T$; convergence in modulus to zero implies $F(\eta)\to0$. Hence $F$ is continuous on the compact set $\mathbb T$, so $\max_{\mathbb T}|F|$ exists. Define the radial norm by that maximum.

It remains to check independence. If another analytic solution is used, the classification multiplies both $f$ and its radial boundary function by the same number $\omega_0$ with $|\omega_0|=1$, so all moduli are unchanged. If $d$ is replaced by another $m$-th root of $c$, the multiplier has modulus $1$. If one $\ell_k$ is replaced by another logarithm of $-a_k$, it differs by $2\pi i n_k$ with $n_k\in\mathbb Z$, multiplying $g$ by the constant $\exp(2\pi i n_ks_k)$ of modulus $1$. Any combined change of these choices therefore multiplies $f$ by one constant of modulus $1$. Radial limits and maxima of moduli are unchanged. This proves all conclusions.
<!-- hyra:end-body -->
