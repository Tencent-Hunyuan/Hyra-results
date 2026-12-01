# Verified proof

[Back to knowledge](../../KNOWLEDGE.md#fact-bb98ba3bf3c1dd7b)

<!-- hyra:body -->
Let

$$
S=\sum_{k=1}^N s_k,\qquad \bar x=\frac1S\sum_{k=1}^Ns_kx_k,\qquad \bar p=\operatorname{Re}\bar x,
$$

and put $r_k=|x_k|$. Since $N\ge2$ and $s_k\ge1$, we have $S\ge2$, so $S-1>0$.

Because the nonzero $q_k$'s have one common sign, there is $\varepsilon\in\{-1,1\}$ such that $\varepsilon q_k\ge0$ for every $k$: take $\varepsilon=1$ if every $q_k\ge0$, and $\varepsilon=-1$ if every $q_k\le0$. Set

$$
X_0=\frac{\varepsilon}{\sqrt{S-1}}.
$$

Then $X_0\in\mathbb R$, $X_0^2=1/(S-1)$, and $q_kX_0\ge0$ for every $k$. For each $k$,

$$
|1-i x_kX_0|^2
=
|1-i(p_k+iq_k)X_0|^2
=
(1+q_kX_0)^2+p_k^2X_0^2
=
1+r_k^2X_0^2+2q_kX_0
\ge
1+r_k^2X_0^2.
$$

Dividing by $1+X_0^2>0$ and using $X_0^2=1/(S-1)$ gives

$$
\frac{|1-i x_kX_0|^2}{1+X_0^2}
\ge
\frac{1+r_k^2/(S-1)}{1+1/(S-1)}
=
\frac{r_k^2+S-1}{S}.
$$

Therefore

$$
B_s(X_0)^2
=
\prod_{k=1}^N
\left(\frac{|1-i x_kX_0|^2}{1+X_0^2}\right)^{s_k}
\ge
\prod_{k=1}^N
\left(\frac{r_k^2+S-1}{S}\right)^{s_k}.
$$

The active predecessor F009, applied to the same weights $s_k$ and to the nonnegative numbers $r_1,\dots,r_N$, gives

$$
\prod_{k=1}^N
\left(\frac{r_k^2+S-1}{S}\right)^{s_k}
\ge
\left(\frac1S\sum_{k=1}^Ns_kr_k\right)^2.
$$

Thus, with $\bar r=S^{-1}\sum_{k=1}^Ns_kr_k\ge0$,

$$
B_s(X_0)^2\ge\bar r^2.
$$

Both sides are nonnegative square roots of the displayed quantities, and $B_s(X_0)\ge0$, so

$$
B_s(X_0)\ge\bar r.
$$

By the triangle inequality for the complex numbers $x_k$ with positive weights $s_k$,

$$
|\bar x|
=
\left|\frac1S\sum_{k=1}^Ns_kx_k\right|
\le
\frac1S\sum_{k=1}^Ns_k|x_k|
=
\bar r.
$$

Write $\bar x=\bar p+i\bar q$ with $\bar p,\bar q\in\mathbb R$. Then

$$
|\bar x|^2-|1-\bar x|^2
=
(\bar p^2+\bar q^2)-\bigl((1-\bar p)^2+\bar q^2\bigr)
=
2\bar p-1.
$$

Since $\bar p>2$, this number is positive, hence $|\bar x|>|1-\bar x|$. Combining the inequalities gives

$$
B_s(X_0)\ge\bar r\ge|\bar x|>|1-\bar x|.
$$

In particular the selected admissible real value already exceeds the target, so

$$
\sup_{X\in\mathbb R}B_s(X)>|1-\bar x|.
$$

The assumptions that some $q_k\ne0$ and that the $x_k$ are not all equal were not needed in the argument.
<!-- hyra:end-body -->
