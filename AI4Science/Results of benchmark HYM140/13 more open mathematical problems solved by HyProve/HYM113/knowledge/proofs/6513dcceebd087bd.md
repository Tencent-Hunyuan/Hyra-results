# Verified proof

[Back to knowledge](../../KNOWLEDGE.md#fact-6513dcceebd087bd)

<!-- hyra:body -->
Let $y=x-u$, $\rho=\|y\|_2$, $\sigma=\sigma_k(x)_2$, and $t=\sigma_s(y)_2$. Since $u$ is $k$-sparse, $\sigma\le\rho$. Also $E>0$ and $E\le16\rho$ imply $\rho>0$; if $\sigma=0$, then $\rho\le A\sigma=0$, a contradiction. Hence $\sigma>0$.

From $E\le16\rho$ and $\rho\le A\sigma$,

$$
L=\frac{E}{16A}\le \frac{\rho}{A}\le \sigma .
$$

From $\frac{\sqrt\psi}{64}\rho\le E$,

$$
U=\frac{64E}{\sqrt\psi}\ge \rho\ge \sigma .
$$

Also $K\le s$ gives

$$
t=\sigma_s(y)_2\le \sigma_K(y)_2\le \sigma,
$$

by the hypothesis $\sigma_K(y)_2\le\sigma$.

Let $J=\lceil\log_2(U/L)\rceil$, so $J\ge0$ and $2^JL\ge U$. Consider first the case $t<L$. Then $B:=L$ belongs to the displayed grid and satisfies $t\le B=L\le\sigma\le2\sigma$.

Now suppose $t\ge L$. Since $t\le\sigma\le U\le2^JL$, there is a least integer $j\in\{0,\dots,J\}$ with $2^jL\ge t$. Set $B:=2^jL$. If $j=0$, then $L=B\ge t\ge L$, so $B=t$. If $j>0$, minimality gives $2^{j-1}L<t$, hence $B<2t$. Thus in all cases

$$
t\le B\le2t\le2\sigma.
$$

This proves the claim.
<!-- hyra:end-body -->
