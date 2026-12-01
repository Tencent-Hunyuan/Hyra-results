# Verified proof

[Back to knowledge](../../KNOWLEDGE.md#fact-3cbcfeb6adbd3c7f)

<!-- hyra:body -->
Let $E$ be finite and let $\|u\|_2^2=\sum_{e\in E}|u(e)|^2$, $\|u\|_\infty=\max_{e\in E}|u(e)|$. Fix $x,r\in\mathbb C^E$ and put $\Delta=\|x-r\|_\infty$. Let $S=S_k(r)$ be the first $k$ indices in the deterministic ordering induced by $r$. Choose $T\subseteq E$ with $|T|=k$ and

$$
\sum_{e\notin T}|x(e)|^2=\sigma_k(x)_2^2.
$$

Such a $T$ exists by ordering the magnitudes of $x$, with arbitrary tie breaking, and taking the first $k$ indices; zero coordinates may be included. Denote $\tau=\sigma_k(x)_2$.

Set

$$
A=S\setminus T,\qquad B=T\setminus S,\qquad C=E\setminus(S\cup T).
$$

Because $|S|=|T|=k$, we have $|A|=|B|=q$ for some $q$. If $q=0$, all terms involving $A,B$ below vanish. In general choose any bijection between $A$ and $B$, and call its pairs $(a,b)$. Since $a\in S$ and $b\notin S$, the ordering defining $S$ gives $|r(a)|\ge |r(b)|$, including the tie case. Hence, using $\Delta=\|x-r\|_\infty$,

$$
|x(b)|\le |r(b)|+\Delta\le |r(a)|+\Delta\le |x(a)|+2\Delta .
$$

Therefore

$$
|x(b)|^2-|x(a)|^2
\le (|x(a)|+2\Delta)^2-|x(a)|^2
=4\Delta |x(a)|+4\Delta^2.
$$

Summing over the $q$ pairs gives

$$
\sum_{b\in B}|x(b)|^2-\sum_{a\in A}|x(a)|^2
\le 4\Delta\sum_{a\in A}|x(a)|+4q\Delta^2.
$$

Since $A\subseteq E\setminus T$,

$$
\sum_{a\in A}|x(a)|\le \sqrt{q}\left(\sum_{a\in A}|x(a)|^2\right)^{1/2}
\le \sqrt{k}\,\tau,
$$

and $q\le k$. Thus

$$
\sum_{b\in B}|x(b)|^2-\sum_{a\in A}|x(a)|^2
\le 4\sqrt{k}\,\tau\Delta+4k\Delta^2. \tag{1}
$$

Now decompose the output error. Because $H_k(r)(e)=r(e)$ for $e\in S$ and $0$ otherwise,

$$
\|x-H_k(r)\|_2^2
=
\sum_{e\notin S}|x(e)|^2+\sum_{e\in S}|x(e)-r(e)|^2.
$$

Also $E\setminus S=B\cup C$ and $E\setminus T=A\cup C$, both unions disjoint, so

$$
\sum_{e\notin S}|x(e)|^2
=
\sum_{e\notin T}|x(e)|^2-\sum_{a\in A}|x(a)|^2+\sum_{b\in B}|x(b)|^2
=
\tau^2+\sum_{b\in B}|x(b)|^2-\sum_{a\in A}|x(a)|^2.
$$

The final selected-coordinate term satisfies

$$
\sum_{e\in S}|x(e)-r(e)|^2\le |S|\Delta^2=k\Delta^2.
$$

Combining this with (1) yields

$$
\|x-H_k(r)\|_2^2
\le
\tau^2+4\sqrt{k}\,\tau\Delta+4k\Delta^2+k\Delta^2
=
\sigma_k(x)_2^2+4\sqrt{k}\sigma_k(x)_2\Delta+5k\Delta^2.
$$

The proof used only the complex triangle inequality for moduli, so it applies to complex coefficients, and the fixed tie order makes the comparison $|r(a)|\ge|r(b)|$ valid even when equal magnitudes occur.
<!-- hyra:end-body -->
