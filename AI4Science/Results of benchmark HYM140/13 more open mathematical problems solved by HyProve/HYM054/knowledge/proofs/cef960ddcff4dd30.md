# Verified proof

[Back to knowledge](../../KNOWLEDGE.md#fact-cef960ddcff4dd30)

<!-- hyra:body -->
Proof. The present data satisfy the hypotheses of predecessor $27e55a11f8532ea3$: $N,m\in\mathbb Z_{>0}$, $c\ne0$, $s_k\ge1$, $ms_k\in\mathbb Z_{>0}$, and $|a_k|\ge1$. Hence the radial boundary function $F$ exists on $\mathbb T$, the modulus formula

$$
|F(\eta)|=|c|^{1/m}\prod_{k=1}^N|\eta-a_k|^{s_k}
$$

holds for every $\eta\in\mathbb T$, and $\|f\|_{\mathbb T}=\max_{\eta\in\mathbb T}|F(\eta)|$ is finite and attained. The same data satisfy the hypotheses of predecessor $66a4f567e7bd327b$, so the radial derivative boundary function $D$ exists on $\mathbb T$. Define $\Gamma_{\mathbb T}$ as in the statement.

Fix $\zeta\in\mathbb T$ with $I=\{k:a_k=\zeta\}\ne\varnothing$, and put $B=\sum_{k\in I}s_k$. Since every $s_k\ge1$, $B\ge1$.

First, $\|f\|_{\mathbb T}>0$. Let $A_0=\{a_k:|a_k|=1\}$, a finite subset of $\mathbb T$, and choose $\eta\in\mathbb T\setminus A_0$. Then $\eta\ne a_k$ for every $k$: this is immediate for unit-circle roots by the choice of $\eta$, and an exterior root cannot equal a point of $\mathbb T$. Applying the modulus formula from predecessor $27e55a11f8532ea3$ at this $\eta$ gives $|F(\eta)|>0$. Since the norm is attained by predecessor $27e55a11f8532ea3$, $\|f\|_{\mathbb T}>0$, and therefore $S\|f\|_{\mathbb T}>0$.

If $B>1$, predecessor $b56645a12a2072d1$, applied at the boundary root $\zeta$, gives

$$
F(\zeta)=D(\zeta)=\Gamma_{\mathbb T}(\zeta)=0.
$$

Thus

$$
|D(\zeta)|+|\Gamma_{\mathbb T}(\zeta)|=0\le S\|f\|_{\mathbb T}.
$$

The inequality is strict, because $S>0$ and $\|f\|_{\mathbb T}>0$.

Now suppose $B=1$. Since every term in $I$ has weight at least $1$, $I$ consists of a single index $j$ and $s_j=1$. Predecessor $66a4f567e7bd327b$, applied at $\zeta$, gives $D(\zeta)=\omega d\,H_\zeta^*\ne0$ in its notation: $\omega d\ne0$ and $H_\zeta^*$ is a product of exponentials. Predecessor $b56645a12a2072d1$, applied at $\zeta$, gives

$$
F(\zeta)=0,\qquad \Gamma_{\mathbb T}(\zeta)=-\zeta D(\zeta).
$$

Since $|\zeta|=1$,

$$
|D(\zeta)|+|\Gamma_{\mathbb T}(\zeta)|=2|D(\zeta)|. \tag{1}
$$

The datum satisfies all hypotheses of predecessor $3f2caa6ca6c3e7d1$ at this $\zeta$: the positive-scope assumptions listed above hold and the grouped boundary weight is $B=1$. Moreover that predecessor's quantity $A=-\zeta D(\zeta)$ is nonzero by the preceding paragraph. Hence predecessor $3f2caa6ca6c3e7d1$ supplies an analytic branch $u$ of an admissible all-unit-circle datum with the same positive integers $N,m$ and the same weights $s_k$, with root $\zeta$ in position $j$, and with all other roots on $\mathbb T$. Let $U$ and $E$ denote the radial boundary functions of $u$ and $u'$. The same predecessor $3f2caa6ca6c3e7d1$ gives

$$
E(\zeta)=D(\zeta),\qquad \|u\|_{\mathbb T}\le\|f\|_{\mathbb T},
$$

and, if at least one original root satisfies $|a_k|>1$,

$$
\|u\|_{\mathbb T}<\|f\|_{\mathbb T}. \tag{2}
$$

Because $s_j=1$ and every other $s_k\ge1$, the weights of $u$ satisfy $\min_k s_k=1$; they also satisfy $s_k\ge1$ and $ms_k\in\mathbb Z_{>0}$. All roots of $u$ lie on $\mathbb T$. Thus predecessor $e4a32bea2487260c$ applies directly to $u$, with the same total weight $S$, and yields

$$
\|u'\|_{\mathbb T}:=\max_{\eta\in\mathbb T}|E(\eta)|
\le \frac S2\|u\|_{\mathbb T}.
$$

Consequently,

$$
|D(\zeta)|=|E(\zeta)|
\le \|u'\|_{\mathbb T}
\le \frac S2\|u\|_{\mathbb T}
\le \frac S2\|f\|_{\mathbb T}.
$$

Together with (1), this gives

$$
|D(\zeta)|+|\Gamma_{\mathbb T}(\zeta)|\le S\|f\|_{\mathbb T}.
$$

If some original root is exterior, (2) strengthens the same chain to

$$
|D(\zeta)|+|\Gamma_{\mathbb T}(\zeta)|
=2|D(\zeta)|
\le S\|u\|_{\mathbb T}
< S\|f\|_{\mathbb T}.
$$

Thus the asserted strictness under an exterior root holds in both cases $B>1$ and $B=1$. The proof has covered positive $N,m$, real $s_k\ge1$ with $ms_k\in\mathbb Z_{>0}$, coincident roots, boundary roots, exterior roots, endpoint and noninteger weights, and every analytic branch.
<!-- hyra:end-body -->
