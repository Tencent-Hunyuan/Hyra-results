# Verified proof

[Back to knowledge](../../KNOWLEDGE.md#fact-eebabb207dfb3e33)

<!-- hyra:body -->
Write $\log$ for the natural logarithm. The choice of base only changes the fixed constant $B$. Let

$$
L=\log_2N=ad,\qquad p_0=\lceil p\rceil,\qquad C_0=\lceil C\rceil,\qquad
A=B\,k\varepsilon^{-p}\bigl[\log(2k/\varepsilon)\bigr]^C .
$$

From $N\le Q$ and the assumed upper bound on $Q$,

$$
2^L=N\le A\bigl[\log(2N)\bigr]^C
=A\bigl[(L+1)\log 2\bigr]^C
\le A(L+1)^C. \tag{1}
$$

We first resolve this inequality uniformly. Since $C_0\ge C\ge1$, if $L\ge32C_0^2$ then $y=L/(2C_0)$ satisfies $y\ge16C_0\ge16$. For real $y\ge16$, one has $2^y\ge y^3$: indeed $g(y)=y\log2-3\log y$ has $g'(y)=\log2-3/y\ge\log2-3/16>0$, using $\log2\ge1/2$, and $g(16)=4\log2>0$. Also $y^2\ge(16C_0)^2\ge4C_0$, so $2^y\ge y^3\ge4C_0y=2L$. Hence $L+1\le2L\le2^y=2^{L/(2C_0)}$. Therefore

$$
(L+1)^C\le(L+1)^{C_0}\le2^{L/2}
\qquad\text{whenever }L\ge32C_0^2.
$$

In this case (1) gives $2^L\le A2^{L/2}$, so $N=2^L\le A^2$. If instead $L<32C_0^2$, then $N<2^{32C_0^2}$. The quantity $A$ is at least $1$, because $B\ge1$, $k\ge2$, $0<\varepsilon\le1/2$, and $\log(2k/\varepsilon)\ge\log8>1$. Thus in all cases

$$
N\le2^{32C_0^2}A^2.
$$

Moreover, with $u=2k/\varepsilon\ge8$, we have $\log u\ge1$, $\varepsilon^{-2p}\le\varepsilon^{-2p_0}$, $(\log u)^{2C}\le(\log u)^{2C_0}$, and $\log u\le u$. Hence

$$
A^2
\le B^2k^2\varepsilon^{-2p_0}(\log u)^{2C_0}
\le B^2k^2\varepsilon^{-2p_0}u^{2C_0}
=
B^2 2^{2C_0}k^{2+2C_0}\varepsilon^{-2p_0-2C_0}.
$$

Consequently

$$
N\le K_N\,k^{2+2C_0}\varepsilon^{-2p_0-2C_0},
\qquad
K_N=2^{32C_0^2}B^2 2^{2C_0}. \tag{2}
$$

It remains to describe and count the deterministic branch. Let $n=2^a$. The plan checks $Q\ge N$ before seeing any answer; since $Q$ is deterministic, the branch condition is fixed. On this branch the algorithm writes down every $t=(t_1,\dots,t_d)\in G$, queries $X(t)$ once for each such $t$, and stores the answers in an array indexed by $G$. This query list has exactly $N$ distinct elements. Because $N\le Q$, the number of queries is $N=\min\{N,Q\}$; and because $Q\le Bk\varepsilon^{-p}[\log(2N)\log(2k/\varepsilon)]^C$, the same $N$ query budget is also at most that displayed sublinear expression. Thus both required query bounds hold on every execution of the branch.

For the transform cost, use the standard radix-2 recurrence. A length-$n$ one-dimensional transform is computed from even and odd subsequences of length $n/2$; for $0\le r<n/2$,

$$
F(r)=E(r)+\omega^{-r}O(r),\qquad
F(r+n/2)=E(r)-\omega^{-r}O(r),
$$

where $\omega$ is the supplied primitive $n$-th root and the sign is chosen for the forward transform (using $\overline\omega$ gives the inverse convention). Forming the two subsequences and combining them costs $O(n)$ arithmetic operations at that recursion level. Therefore an absolute constant $K_{\mathrm{rad}}$ exists such that a length-$n=2^a$ transform uses at most $K_{\mathrm{rad}}na$ complex arithmetic operations and at most $K_{\mathrm{rad}}na$ references to coordinate-indexed entries. The primitive root supplies $\omega^{-r}$ by repeated multiplication by $\omega^{-1}$, so no transcendental computation is needed.

In $d$ dimensions, for each coordinate $j$ there are $N/n$ lines obtained by fixing the other $d-1$ coordinates. Applying the one-dimensional transform on every line for a fixed $j$, and then doing this for all $j=1,\dots,d$, computes the product character transform because the character factors as $\prod_{j=1}^d\exp(-2\pi i\xi_jt_j/2^a)$. The arithmetic count is

$$
d\cdot\frac Nn\cdot K_{\mathrm{rad}}na
=
K_{\mathrm{rad}}\,N\,da
=
K_{\mathrm{rad}}\,N\,L.
$$

The same number of coordinate-indexed references occurs. Charging $O(d)$ for each such reference, as required by the model, gives $O(dNL)$. Enumerating and querying all $G$, normalizing all $N$ coefficients by $1/N$, and writing only the nonzero selected frequencies cost $O(dN)$, hence $O(dNL)$ because $L\ge1$.

After the transform, sort the $N$ computed coefficients by squared modulus $|\widehat X(\xi)|^2=\Re(\widehat X(\xi))^2+\Im(\widehat X(\xi))^2$, breaking ties by the fixed deterministic order on $G$. A merge sort uses $O(N\log_2N)=O(NL)$ comparisons and moves; each comparison or move involves $O(1)$ coordinate-indexed entries, hence costs $O(d)$ under the group-element convention. Thus sorting also costs $O(dNL)$. Overall there is an absolute $K_{\mathrm{br}}$ such that the whole branch uses at most

$$
K_{\mathrm{br}}\,dNL
\le
K_{\mathrm{br}}\,NL^2
\le
4K_{\mathrm{br}}\,N[\log(2N)]^2
$$

exact operations; the inequalities use $a\ge1$, hence $d\le ad=L$, and $\log(2N)=(L+1)\log2\ge L/2$, again using $\log2\ge1/2$. Combining this with (2),

$$
T\le
4K_{\mathrm{br}}K_N\,
k^{2+2C_0}\varepsilon^{-2p_0-2C_0}[\log(2N)]^2,
$$

which is bounded by a fixed polynomial in $k$, $1/\varepsilon$, and $\log N$ for fixed $B,p,C$. The sharper arithmetic-only transform count is $O(N\log N)$; the displayed bound $O(N(\log N)^2)$ also includes the model's $d$-coordinate charge for every group-indexed access.

Finally, the output is correct deterministically. Let $S$ be the first $k$ frequencies in a nonincreasing ordering of $|x(\xi)|=|\widehat X(\xi)|$, with zeros allowed among these $k$ positions if necessary. For any $U\subseteq G$ with $|U|\le k$, put $A=S\setminus U$ and $B=U\setminus S$. Then $|A|\ge|B|$, and every element of $A$ precedes every element of $B$ in the ordering of $|x|$, so $|x(\alpha)|\ge|x(\beta)|$ for all $\alpha\in A,\beta\in B$. Pairing $B$ into a subset of $A$ gives $\sum_{A}|x|^2\ge\sum_B|x|^2$, and therefore

$$
\sum_{\xi\in S}|x(\xi)|^2
=
\sum_{S\cap U}|x|^2+\sum_A|x|^2
\ge
\sum_{S\cap U}|x|^2+\sum_B|x|^2
=
\sum_{\xi\in U}|x(\xi)|^2.
$$

Thus $S$ maximizes the retained squared mass among supports of size at most $k$. The branch outputs $z(\xi)=x(\xi)$ for $\xi\in S$ and $0$ otherwise, suppressing selected zero values if a sparse list is used. Hence $z$ has at most $k$ nonzero entries and $\|\widehat X-z\|_2^2=\sigma_k(\widehat X)_2^2$. This completes the proof of the query, runtime, and approximation claims for the full-query branch.
<!-- hyra:end-body -->
