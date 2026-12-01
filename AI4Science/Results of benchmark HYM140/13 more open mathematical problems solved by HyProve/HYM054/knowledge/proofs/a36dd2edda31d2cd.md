# Verified proof

[Back to knowledge](../../KNOWLEDGE.md#fact-a36dd2edda31d2cd)

<!-- hyra:body -->
All powers of nonnegative real numbers below are interpreted with the convention $u^\alpha=\exp(\alpha\log u)$ for $u>0$ and $0^\alpha=0$ for $\alpha>0$. Fix admissible data and an analytic branch $f$ as in the statement.

The active fact `27e55a11f8532ea3` applies to this positive-integer datum. It supplies the radial boundary function $F$, the modulus formula

$$
|F(\eta)|=|c|^{1/m}\prod_{k=1}^N|\eta-a_k|^{s_k}\qquad(\eta\in\mathbb T),
$$

continuity of $F$, attainment of $\|f\|_{\mathbb T}$, and independence of that norm from the branch and from the auxiliary logarithms in its statement. The active fact `66a4f567e7bd327b` applies to the same datum and branch; identifying its $D_f$ with the present $D$, it supplies the radial derivative boundary function $D$ and the formula

$$
D(\zeta)=F(\zeta)\sum_{k=1}^N\frac{s_k}{\zeta-a_k}
$$

whenever $\zeta$ is not one of the roots, as well as the boundary-root derivative formulas. The active fact `27193bbd3a86dadf` applies to the same datum and branch, again identifying its $G$ with the present $D$; it supplies continuity of $D$, $f'\in H^\infty(\mathbb D)$, attainment and finiteness of $\|f'\|_{\mathbb T}$, and branch independence of both radial boundary norms.

We first note that $\|f\|_{\mathbb T}>0$. There are only finitely many roots on $\mathbb T$, while $\mathbb T$ is infinite; choose $\eta_0\in\mathbb T$ different from every $a_k$. Then every factor $|\eta_0-a_k|$ is positive, and $|c|^{1/m}>0$, so the displayed modulus formula from `27e55a11f8532ea3` gives $|F(\eta_0)|>0$. Hence $\|f\|_{\mathbb T}\ge |F(\eta_0)|>0$, and since $S>0$, also $S\|f\|_{\mathbb T}>0$.

If $|a_k|=1$ for every $k$, the active fact `8e98b037ea77834d` applies to the same positive-integer datum and branch; it includes all-boundary coincidences, endpoint and noninteger weights, and every analytic branch. It gives

$$
\|f'\|_{\mathbb T}=\frac S2\|f\|_{\mathbb T}.
$$

This proves the equality conclusion in the all-boundary case.

It remains to treat the case in which at least one root lies outside $\mathbb T$. We shall prove the pointwise strict estimate

$$
\tag{*}
2|D(\zeta)|<S\|f\|_{\mathbb T}
\qquad\text{for every }\zeta\in\mathbb T.
$$

Set

$$
\Lambda=\min_{1\le k\le N}s_k,\qquad r_k=\frac{s_k}{\Lambda}.
$$

Choose $k_0$ with $s_{k_0}=\Lambda$, and put $Q=m\Lambda$. Since $ms_{k_0}\in\mathbb Z_{>0}$, this $Q$ is a positive integer. Since $s_k\ge1$, also $\Lambda\ge1$, $r_k\ge1$, and $\min_kr_k=1$. Moreover $Qr_k=ms_k\in\mathbb Z_{>0}$ for every $k$. Finally

$$
\frac{\sum_kr_kx_k}{\sum_kr_k}=\frac{\sum_ks_kx_k}{S}
$$

for any complex $x_1,\dots,x_N$.

### A non-root boundary point

Fix $\zeta\in\mathbb T$ such that $a_k\ne\zeta$ for every $k$. By the modulus formula from `27e55a11f8532ea3`, $F(\zeta)\ne0$. Define

$$
b_k=\frac{a_k}{\zeta},\qquad
x_k=\frac{b_k+1}{b_k-1}.
$$

The denominators are nonzero by the choice of $\zeta$. A direct calculation gives

$$
\operatorname{Re}x_k
=\operatorname{Re}\frac{(b_k+1)(\overline{b_k}-1)}{|b_k-1|^2}
=\frac{|b_k|^2-1}{|b_k-1|^2}
=\frac{|a_k|^2-1}{|a_k-\zeta|^2}\ge0,
$$

with strict inequality whenever $|a_k|>1$. Write

$$
\bar x=\frac1{\sum_kr_k}\sum_{k=1}^Nr_kx_k=\frac1S\sum_{k=1}^Ns_kx_k.
$$

Because at least one $|a_k|>1$ and every $s_k$ is positive, $\operatorname{Re}\bar x>0$.

Instantiate the active fact `fb519f72f0d4376d` with $K=N$, $Q=m\Lambda$, and $r_k=s_k/\Lambda$. The preceding paragraph verifies every hypothesis of that fact: $K,Q\in\mathbb Z_{>0}$, $r_k\ge1$, $\min_kr_k=1$, $Qr_k\in\mathbb Z_{>0}$, and $\operatorname{Re}x_k\ge0$. With its notation

$$
\mathcal M_r=\sup_{X\in\mathbb R}\prod_{k=1}^N
\left(\frac{|1-ix_kX|}{\sqrt{1+X^2}}\right)^{r_k},
\qquad
H(y)=\frac{|1-y|+|1+y|}{2},
$$

that fact therefore yields

$$
\tag{1}
\mathcal M_r\ge H(\bar x).
$$

For each real $X$, let

$$
\phi(X)=\prod_{k=1}^N
\left(\frac{|1-ix_kX|}{\sqrt{1+X^2}}\right)^{r_k}.
$$

Each factor is continuous on $\mathbb R$ and has the finite limit $|x_k|$ as $|X|\to\infty$; hence $\phi$ is bounded and nonnegative. Since $s_k=\Lambda r_k$ and $\Lambda>0$,

$$
\prod_{k=1}^N
\left(\frac{|1-ix_kX|}{\sqrt{1+X^2}}\right)^{s_k}
=\phi(X)^\Lambda.
$$

Because $u\mapsto u^\Lambda$ is increasing and continuous on $[0,\infty)$,

$$
\tag{2}
\sup_{X\in\mathbb R}\phi(X)^\Lambda=\left(\sup_{X\in\mathbb R}\phi(X)\right)^\Lambda=\mathcal M_r^\Lambda.
$$

We now identify the left supremum in (2) with a ratio of boundary values. For $X\in\mathbb R$, set

$$
w=\frac{1+iX}{1-iX}.
$$

Then $w\in\mathbb T\setminus\{-1\}$, and $X\mapsto w$ maps $\mathbb R$ onto $\mathbb T\setminus\{-1\}$; as $|X|\to\infty$, $w\to-1$. Also

$$
\frac{b_k-w}{b_k-1}
=\frac{b_k-\frac{1+iX}{1-iX}}{b_k-1}
=\frac{1-iX\,\frac{b_k+1}{b_k-1}}{1-iX}
=\frac{1-ix_kX}{1-iX}.
$$

This identity is valid also when $w=b_k$: then $w\zeta=a_k$ with positive exponent, and both sides have a zero factor, interpreted by $0^{s_k}=0$. Taking absolute values and using $|1-iX|=\sqrt{1+X^2}$, we obtain

$$
\phi(X)^\Lambda
=\prod_{k=1}^N\left|\frac{b_k-w}{b_k-1}\right|^{s_k}
=\prod_{k=1}^N\frac{|w\zeta-a_k|^{s_k}}{|\zeta-a_k|^{s_k}}
=\frac{|F(w\zeta)|}{|F(\zeta)|},
$$

where the last equality uses the modulus formula from `27e55a11f8532ea3` and the fact that $F(\zeta)\ne0$. Continuity of $F$, again from `27e55a11f8532ea3`, and the limit $w\to-1$ as $|X|\to\infty$ show that the supremum over finite $X$ of the right-hand side is the same as its supremum over all $w\in\mathbb T$, including the omitted value $w=-1$. Since $\eta=w\zeta$ then ranges over all of $\mathbb T$, and the same fact identifies $\max_{\eta\in\mathbb T}|F(\eta)|$ with $\|f\|_{\mathbb T}$, we have

$$
\tag{3}
\sup_{X\in\mathbb R}\phi(X)^\Lambda=\frac{\|f\|_{\mathbb T}}{|F(\zeta)|}.
$$

Combining (1), (2) and (3),

$$
\frac{\|f\|_{\mathbb T}}{|F(\zeta)|}
\ge H(\bar x)^\Lambda.
$$

The triangle inequality gives $H(\bar x)\ge1$, because

$$
2=|(1-\bar x)+(1+\bar x)|\le |1-\bar x|+|1+\bar x|.
$$

As $\Lambda\ge1$, this implies $H(\bar x)^\Lambda\ge H(\bar x)$. Also

$$
|1+\bar x|^2-|1-\bar x|^2=4\operatorname{Re}\bar x>0,
$$

so $H(\bar x)>|1-\bar x|$. Thus

$$
\tag{4}
\frac{\|f\|_{\mathbb T}}{|F(\zeta)|}>|1-\bar x|.
$$

The derivative formula in the active fact `66a4f567e7bd327b` gives

$$
\frac{\zeta D(\zeta)}{F(\zeta)}
=\sum_{k=1}^N\frac{s_k\zeta}{\zeta-a_k}.
$$

At the same time

$$
1-x_k
=1-\frac{a_k/\zeta+1}{a_k/\zeta-1}
=\frac{2\zeta}{\zeta-a_k}.
$$

Therefore

$$
1-\bar x
=\frac1S\sum_{k=1}^Ns_k(1-x_k)
=\frac{2\zeta D(\zeta)}{S F(\zeta)}.
$$

Since $|\zeta|=1$, $S>0$, and $F(\zeta)\ne0$, inequality (4) becomes

$$
2|D(\zeta)|<S\|f\|_{\mathbb T}.
$$

This proves $(*)$ at every non-root $\zeta$.

### A boundary root

Fix $\zeta\in\mathbb T$ with $I=\{k:a_k=\zeta\}\ne\varnothing$, and put $B=\sum_{k\in I}s_k$. We are still in the case with at least one exterior root. Define the same companion function used by the active fact `c408e707bbb25039`,

$$
\Gamma_{\mathbb T}(\eta)=SF(\eta)-\eta D(\eta)\qquad(\eta\in\mathbb T).
$$

The active fact `c408e707bbb25039` applies to the present positive-integer datum, the present branch, and this boundary root. Since each $s_k\ge1$ and $I\ne\varnothing$, either $B>1$ or $B=1$.

If $B>1$, the cited fact `c408e707bbb25039` gives $D(\zeta)=0$. Since $S\|f\|_{\mathbb T}>0$ was proved above, $2|D(\zeta)|=0<S\|f\|_{\mathbb T}$.

If $B=1$, the cited fact `c408e707bbb25039` gives $\Gamma_{\mathbb T}(\zeta)=-\zeta D(\zeta)$, so $|D(\zeta)|+|\Gamma_{\mathbb T}(\zeta)|=2|D(\zeta)|$. The same fact also gives strictness of

$$
|D(\zeta)|+|\Gamma_{\mathbb T}(\zeta)|<S\|f\|_{\mathbb T}
$$

because at least one original root lies outside $\mathbb T$. Hence again $2|D(\zeta)|<S\|f\|_{\mathbb T}$.

Thus $(*)$ holds at boundary roots as well.

### From pointwise strictness to the norm statement

We have now proved $2|D(\zeta)|<S\|f\|_{\mathbb T}$ for every $\zeta\in\mathbb T$. The active fact `27193bbd3a86dadf` supplies continuity of $D$ and attainment of the derivative norm. Choose $\zeta_0\in\mathbb T$ with $|D(\zeta_0)|=\|f'\|_{\mathbb T}$. Applying $(*)$ at $\zeta_0$ gives

$$
2\|f'\|_{\mathbb T}=2|D(\zeta_0)|<S\|f\|_{\mathbb T},
$$

so

$$
\|f'\|_{\mathbb T}<\frac S2\|f\|_{\mathbb T}
$$

whenever at least one root is exterior.

The two cases are exhaustive because every root satisfies $|a_k|\ge1$: if all roots lie on $\mathbb T$, the active fact `8e98b037ea77834d` gives equality; if at least one root is exterior, the preceding paragraph gives strict inequality. Hence

$$
\|f'\|_{\mathbb T}\le\frac S2\|f\|_{\mathbb T}
$$

always holds, and equality holds exactly when $|a_k|=1$ for every $k$. Existence of the radial limits, continuity, finiteness, attainment, and branch independence of the two norms were supplied at the start by `27e55a11f8532ea3`, `66a4f567e7bd327b`, and `27193bbd3a86dadf`. This proves the theorem for every analytic branch and for the full scope stated above.
<!-- hyra:end-body -->
