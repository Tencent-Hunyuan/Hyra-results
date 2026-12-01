# Verified proof

[Back to knowledge](../../KNOWLEDGE.md#fact-abbb0edbc8ff18a9)

<!-- hyra:body -->
Let $U_j(y):=W_j(y)-W_j(0)$ and $H_j(y):=1+U_j(y)$. Convexity and evenness of $W_j$ give $U_j\ge0$, so $H_j\ge1$.

We first prove a moment lemma. Let $U:\mathbb R^d\to[0,\infty)$ be finite convex with $U(0)=0$ and such that $\nu(dx)=e^{-W(x)}dx$ with $W=U+W(0)$ is a probability measure. Put $Z(\beta):=\int_{\mathbb R^d}e^{-\beta U(x)}dx$ for $\beta>0$. This is finite for every $\beta>0$: for $\beta\ge1$, $Z(\beta)\le Z(1)$; for $0<\beta\le1$, write $a=\beta^{-1}\ge1$ and use $x=ay$ and convexity,

$$
Z(\beta)=a^d\int e^{-\beta U(ay)}dy\le a^d\int e^{-\beta aU(y)}dy=a^dZ(1),
$$

because $U(ay)\ge aU(y)$. Hence $Z$ is differentiable near $1$ by dominated convergence: for $\beta\in[1/2,3/2]$, $U(x)e^{-\beta U(x)}\le C e^{-U(x)/4}$, and $Z(1/4)<\infty$.

For $\beta\ge1$, convexity gives $U(\beta y)\ge\beta U(y)$. Using $x=\beta y$,

$$
Z(1)=\beta^d\int e^{-U(\beta y)}dy\le \beta^d\int e^{-\beta U(y)}dy=\beta^dZ(\beta).
$$

Thus $h(\beta):=\beta^dZ(\beta)$ satisfies $h(\beta)\ge h(1)$ for all $\beta\ge1$. Differentiating from the right at $\beta=1$ gives

$$
0\le h'(1)=dZ(1)+Z'(1)=dZ(1)-\int U(x)e^{-U(x)}dx.
$$

Therefore

$$
\int U\,d\nu=\frac{\int Ue^{-U}}{Z(1)}\le d.
$$

Applying this with $U=U_j$ yields

$$
\mathbb E_{\nu_j}H_j(Y_j)=1+\mathbb E_{\nu_j}U_j(Y_j)\le d_j+1.
$$

Let $X_j\sim\nu_j$ be independent and $S:=\sum_{j=1}^mH_j(X_j)$. Since $d_j\ge1$ and $m\le n$,

$$
\mathbb E S\le \sum_{j=1}^m(d_j+1)=n+m\le2n.
$$

Set

$$
L:=\frac{2n}{1-c}.
$$

By Markov's inequality,

$$
\mathbb P(S>L)\le \frac{\mathbb ES}{L}\le1-c.
$$

For nonnegative $H_j$, $\bigl(\sum_jH_j^2\bigr)^{1/2}\le\sum_jH_j$. Hence

$$
\{S\le L\}\subseteq A_n,
\qquad
A_n:=\left\{\sum_{j=1}^mH_j(x_j)^2\le L^2\right\},
$$

and consequently $\mu(A_n)\ge c$.

Convexity and symmetry are immediate: $H_j$ is convex and even, $t\mapsto t^2$ is convex and nondecreasing on $[0,\infty)$, so $H_j^2$ is convex and even; a weighted sum and its sublevel are convex and symmetric. Compactness uses integrability of $e^{-W_j}$. Indeed, if a sublevel of $U_j$ were unbounded, closedness and convexity would give a ray $\{t\theta:t\ge0\}$ inside that sublevel; convexity with the origin would force $U_j(t\theta)=0$ for every $t\ge0$, hence by evenness for the whole line $L=\mathbb R\theta$. For any $z$ and any nonzero $\ell\in L$, the convex combinations

$$
z+\ell=\left(1-\frac1T\right)\frac{T}{T-1}z+\frac1T(T\ell),\qquad T>1,
$$

show $U_j(z+\ell)\le U_j(z)$ after letting $T\to\infty$; applying the same inequality with $-\ell$ gives the reverse inequality, so $U_j$ is invariant along $L$. Integrating $e^{-U_j}$ over a compact transverse ball and over $L$ would then give infinite Lebesgue integral, contradicting $\int e^{-W_j}<\infty$. Thus every sublevel of $U_j$ is bounded and closed, hence compact, and $A_n$ is compact. Finiteness and continuity give the Borel property.

Finally, use the hypothesis blockwise. For $x=(x_1,\dots,x_m)$,

$$
\|\nabla V_\mu(x)\|_2^2=\sum_{j=1}^m\|\nabla W_j(x_j)\|_2^2
\le \Gamma^2\sum_{j=1}^mH_j(x_j)^2.
$$

On $A_n$,

$$
\|\nabla V_\mu(x)\|_2\le \Gamma L=\frac{2\Gamma}{1-c}\,n.
$$

This proves all assertions.
<!-- hyra:end-body -->
