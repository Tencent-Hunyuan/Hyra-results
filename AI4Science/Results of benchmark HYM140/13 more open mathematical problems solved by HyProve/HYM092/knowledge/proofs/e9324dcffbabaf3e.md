# Verified proof

[Back to knowledge](../../KNOWLEDGE.md#fact-e9324dcffbabaf3e)

<!-- hyra:body -->
Write $F=ub$. By F001, after replacing $u$ on a set of times of measure zero, $u$ is weakly continuous into $L^2(\mathbb T^2)$; in particular the initial trace $u_0:=u(0)$ belongs to $L^2(\mathbb T^2)$. We keep this representative.

Let $\widehat f(k)=\int_{\mathbb T^2}f(x)e^{-2\pi i k\cdot x}\,dx$ (constant normalisation is immaterial; below $k$ denotes $2\pi$ times the integer vector, and all constants are absorbed in $C$). To avoid normalisation clutter, write $\lambda_k=|2\pi k|^2$ and define the heat coefficient $\lambda_0=0$. For $k\in\mathbb Z^2$ set

$$
G_k(t)=-2\pi i k\cdot \widehat F(k,t),
$$

with $G_0=0$. Define $v_k$ by

$$
v_k(t)=e^{-\lambda_k t}\widehat{u_0}(k)+\int_0^t e^{-\lambda_k(t-s)}G_k(s)\,ds .
$$

Then $v_k$ solves $v_k'+\lambda_kv_k=G_k$ with $v_k(0)=\widehat{u_0}(k)$.

We show that these coefficients define a function $v\in L^2(0,T;H^1(\mathbb T^2))$ with strongly continuous $L^2$ trace. For the initial term,

$$
\int_0^T \lambda_k e^{-2\lambda_k t}|\widehat{u_0}(k)|^2\,dt
=\frac{1-e^{-2\lambda_kT}}{2}|\widehat{u_0}(k)|^2
\le \frac12|\widehat{u_0}(k)|^2
$$

for $k\ne0$, so the initial term belongs to $L^2_tH^1_x$. For the source term $w_k(t)=\int_0^t e^{-\lambda_k(t-s)}G_k(s)\,ds$, when $k\ne0$,

$$
\sqrt{\lambda_k}\,w_k(t)=\int_0^t \lambda_k e^{-\lambda_k(t-s)}\frac{G_k(s)}{\sqrt{\lambda_k}}\,ds .
$$

The kernel $h_k(t)=\lambda_ke^{-\lambda_kt}\mathbf1_{t>0}$ has $\|h_k\|_{L^1(\mathbb R)}=1$, and $|G_k(s)|/\sqrt{\lambda_k}\le |\widehat F(k,s)|$. Young's convolution inequality gives

$$
\|\sqrt{\lambda_k}\,w_k\|_{L^2(0,T)}\le \|\widehat F(k,\cdot)\|_{L^2(0,T)} .
$$

Summing in $k\ne0$ proves $\nabla w\in L^2(0,T;L^2)$, hence $w\in L^2(0,T;H^1)$ because $\lambda_k\ge \lambda_{\min}>0$ for $k\ne0$. Also, for $k\ne0$,

$$
\|w_k\|_{L^\infty(0,T)}
\le \|e^{-\lambda_k\cdot}\|_{L^2(0,T)}\|G_k\|_{L^2(0,T)}
\le \frac{1}{\sqrt{2}}\|\widehat F(k,\cdot)\|_{L^2(0,T)}.
$$

Thus $\sum_k\|w_k\|_{L^\infty(0,T)}^2\le C\|F\|_{L^2(0,T;L^2)}^2$. Finite frequency partial sums of $w_k$ are continuous in time, and the displayed uniform-square-summable bound passes the continuity to $w$ in $L^2$; moreover $w(0)=0$. The heat semigroup term $e^{t\Delta}u_0$ is strongly continuous in $L^2$ and has initial value $u_0$. Hence $v\in L^2_tH^1_x\cap C_tL^2_x$ and $v(0)=u_0$.

To check that $v$ solves the linear forced equation distributionally, let $F^N$ and $u_0^N$ be spatial Fourier truncations to $|k|\le N$, and let $v^N$ be defined by the same formula. Each $v^N$ has finitely many modes and therefore satisfies

$$
\partial_tv^N+\operatorname{div}F^N=\Delta v^N
$$

classically with $v^N(0)=u_0^N$. The estimates above show $F^N\to F$ in $L^2_tL^2_x$, $u_0^N\to u_0$ in $L^2$, and hence $v^N\to v$ in $L^2_tH^1_x$ and in $C_tL^2_x$. Passing to the limit in the distributional identities gives

$$
\partial_tv+\operatorname{div}F=\Delta v,\qquad v(0)=u_0.
$$

Now set $w=u-v$. Both $u$ and $v$ have weakly/strongly continuous $L^2$ representatives and the same value $u_0$ at $t=0$, so $w(0)=0$. Moreover $w\in L^\infty(0,T;L^2)$ and

$$
\partial_tw=\Delta w
$$

distributionally. For each $k\in\mathbb Z^2$, $w_k(t)=\widehat{w(t)}(k)\in L^2(0,T)$ satisfies the scalar distribution equation

$$
w_k'(t)+\lambda_k w_k(t)=0\quad\text{on }(0,T).
$$

Therefore $w_k(t)=A_ke^{-\lambda_kt}$ almost everywhere for some constant $A_k$. Since $w$ is weakly continuous in $L^2$, the scalar function $t\mapsto w_k(t)$ is continuous up to $t=0$, and $w_k(0)=0$. Hence $A_k=0$ for every $k$, so $w=0$. Thus $u=v\in L^2(0,T;H^1(\mathbb T^2))$.

The final sufficient cases follow from Hölder: if $b\in L^2_tL^p_x$ and $u\in L^\infty_tL^q_x$ with $1/p+1/q\le1/2$, then $ub\in L^2_tL^2_x$; the special choices $p=\infty,q=2$ and $p=2,q=\infty$ are included.
<!-- hyra:end-body -->
