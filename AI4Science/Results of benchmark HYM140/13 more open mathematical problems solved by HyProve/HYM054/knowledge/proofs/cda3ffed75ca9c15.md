# Verified proof

[Back to knowledge](../../KNOWLEDGE.md#fact-cda3ffed75ca9c15)

<!-- hyra:body -->
Let $F(\eta)$ and $D(\eta)$ denote the radial boundary values of $f$ and $f'$, whose existence and formulas are given by $F002$ and $F003$. Put $M=\|F\|_{\mathbb T}$, so $M>0$.

Fix first $\zeta\in\mathbb T$ with $a_j\ne\zeta$ for all $j$. Since no zero lies at $\zeta$, $F(\zeta)\ne0$, and $f$ extends analytically through a small neighborhood of $\zeta$. Set $b_j=a_j/\zeta$ and

$$
\mu_j=\frac{1+b_j}{1-b_j}.
$$

Then

$$
\operatorname{Re}\mu_j=\frac{1-|b_j|^2}{|1-b_j|^2}\le0.
$$

Parametrize $\eta=\zeta(1+ix)/(1-ix)$, $x\in\mathbb R$. This covers $\mathbb T\setminus\{-\zeta\}$; by the continuity of $|F|$ from $F002$, the supremum over these $x$ together with the limit $x\to\pm\infty$ is $M$. For such $x$,

$$
\left|\frac{F(\eta)}{F(\zeta)}\right|
=
\prod_{j=1}^N\left|\frac{\zeta(1+ix)/(1-ix)-a_j}{\zeta-a_j}\right|^{s_j}
=
\prod_{j=1}^N\left|\frac{1+i\mu_jx}{1-ix}\right|^{s_j}.
\tag{1}
$$

Also, using the local analytic extension at $\zeta$ and $d/dx$ of $\zeta(1+ix)/(1-ix)$ at $0$, which equals $2i\zeta$,

$$
\frac{d}{dx}\left(\frac{f(\zeta(1+ix)/(1-ix))}{f(\zeta)}\right)_{x=0}
=
\frac{2i\zeta f'(\zeta)}{f(\zeta)}
=
i\sum_{j=1}^Ns_j(1+\mu_j).
\tag{2}
$$

Indeed $1+\mu_j=2/(1-b_j)=2\zeta/(\zeta-a_j)$. Dividing (2) by $iS$ gives

$$
\frac{2\zeta f'(\zeta)}{S f(\zeta)}=1+S^{-1}\sum_j s_j\mu_j.
\tag{3}
$$

Assume (H). Applying it to the parameters $\mu_j$ and weights $s_j$, and using (1), yields

$$
\frac{M}{|F(\zeta)|}
\ge
\left|1+S^{-1}\sum_js_j\mu_j\right|.
$$

Together with (3) this gives

$$
|D(\zeta)|=\left|\zeta f'(\zeta)\right|
\le \frac S2 M.
\tag{4}
$$

This proves the desired pointwise estimate at every non-root boundary point.

It remains to pass to a circle root $b\in\mathbb T$. Write $I_b=\{j:a_j=b\}$, $S_b=\sum_{j\in I_b}s_j$. If $S_b>1$, $F003$ gives $D(b)=0$, so (4) is immediate. If $S_b=1$, then $I_b$ has one index, say $I_b=\{j_0\}$, and $s_{j_0}=1$. For $\eta\in\mathbb T$ near $b$ and different from all roots, $F002$ gives $e^{L_{j_0}(\eta)}=\eta-b$, because $s_{j_0}=1$. Define

$$
H(\eta)=\omega d\prod_{k\notin I_b}\exp(s_k\Lambda_k(\eta)),
$$

where the notation is that of $F002$; $H$ is continuous at $b$, since all remaining roots differ from $b$. For $\eta\ne b$,

$$
F(\eta)=(\eta-b)H(\eta),\qquad
D(\eta)=H(\eta)+F(\eta)\sum_{k\notin I_b}\frac{s_k}{\eta-a_k},
$$

using the non-root derivative formula from $F003$. The second summand tends to $0$, while $H(\eta)\to H(b)$. By $F003$, $D(b)=\omega dH_b^*=H(b)$. Thus $D$ is continuous at $b$. If $S_b>1$, the same formulas give

$$
\left|F(\eta)\sum_{j\in I_b}\frac{s_j}{\eta-b}\right|
=O(|\eta-b|^{S_b-1}),\qquad
\left|F(\eta)\sum_{j\notin I_b}\frac{s_j}{\eta-a_j}\right|
=O(|\eta-b|^{S_b}),
$$

so $D(\eta)\to0=D(b)$. Hence $D$ is continuous at every circle root. Taking a sequence of non-root points on $\mathbb T$ tending to $b$ in (4) proves $|D(b)|\le S M/2$. Therefore $\|f'\|_{\mathbb T}=\sup_{\mathbb T}|D|\le SM/2$.

Finally, if all roots lie on $\mathbb T$, $F001$ gives $\|D\|_{\mathbb T}\ge SM/2$. Combining this with the upper bound just obtained gives $\|f'\|_{\mathbb T}=SM/2$, independently of the branch.
<!-- hyra:end-body -->
