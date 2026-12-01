# Verified proof

[Back to knowledge](../../KNOWLEDGE.md#fact-f0af7ed25cdd3a81)

<!-- hyra:body -->
The proof is first given on $B_1=B_1(0)$; the general statement follows by scaling $w_R(y):=w(x_0+Ry)$. Indeed,
$\|w_R\|_{L^s(B_1)}=R^{-N/s}\|w\|_{L^s(B_R)}$ and
$\|\nabla w_R\|_{L^p(B_1)}=R^{1-N/p}\|\nabla w\|_{L^p(B_R)}$, which gives exactly the powers $R^b$, $R$, and $R$ above.

1. The endpoint Sobolev inequality for $W^{1,1}_0(B_1)$. Let $z\in C_c^1(B_1)$, extended by zero to $\mathbb R^N$. For each $i$ put

$$
I_i(x):=\int_{\mathbb R}|\partial_i z(x_1,\ldots,x_{i-1},t,x_{i+1},\ldots,x_N)|\,dt .
$$

Then $I_i$ is independent of $x_i$, and $|z(x)|\le I_i(x)$ for every $i$. Hence

$$
|z(x)|^{N/(N-1)}\le \prod_{i=1}^N I_i(x)^{1/(N-1)} .
$$

Integrate in $x_1$. Since $I_1$ is independent of $x_1$, Hölder's inequality with $N-1$ factors of exponent $N-1$ gives

$$
\int_{\mathbb R}|z|^{N/(N-1)}\,dx_1
\le I_1^{1/(N-1)}
\prod_{i=2}^N\left(\int_{\mathbb R} I_i\,dx_1\right)^{1/(N-1)} .
$$

Each $\int I_i dx_1$ is independent of $x_1$ and of $x_i$. Integrating successively in $x_2,\ldots,x_N$ and applying the same Hölder step yields

$$
\int_{\mathbb R^N}|z|^{N/(N-1)}\,dx
\le \prod_{i=1}^N\left(\int_{\mathbb R^N}|\partial_i z|\,dx\right)^{1/(N-1)} .
$$

Raising this to $(N-1)/N$ and using $\|\partial_i z\|_{L^1}\le\|\nabla z\|_{L^1}$ gives

$$
\|z\|_{L^{N/(N-1)}(B_1)}\le \|\nabla z\|_{L^1(B_1)}.
\tag{1}
$$

For $z\in W^{1,1}_0(B_1)$, take $z_n\in C_c^\infty(B_1)$ with $z_n\to z$ in $W^{1,1}$. Applying (1) to $z_n-z_m$ shows that $(z_n)$ is Cauchy in $L^{N/(N-1)}$; its limit agrees a.e. with $z$, and (1) passes to the limit.

2. The case $p<N$. Let $\theta:=p(N-1)/(N-p)$. Then $\theta>1$ and $(\theta-1)p'=p^*:=Np/(N-p)$. For $w\in C_c^1(B_1)$, apply (1) to $z=|w|^\theta$. Since
$\nabla z=\theta |w|^{\theta-2}w\nabla w$ a.e. (with the value $0$ assigned on $\{w=0\}$), Hölder gives

$$
\|w\|_{L^{p^*}}^\theta
=\|z\|_{L^{N/(N-1)}}
\le \theta \||w|^{\theta-1}\|_{L^{p'}}\|\nabla w\|_{L^p}
= \theta \|w\|_{L^{p^*}}^{\theta-1}\|\nabla w\|_{L^p}.
$$

If $\|w\|_{L^{p^*}}>0$, divide by $\|w\|_{L^{p^*}}^{\theta-1}$; the zero case is trivial. Thus $\|w\|_{L^{p^*}}\le \theta\|\nabla w\|_{L^p}$. For general $w\in W^{1,p}_0(B_1)$, apply this estimate to a smooth approximating sequence and its differences; the differences converge in both $W^{1,p}$ and $L^{p^*}$, so the inequality passes to the limit.

3. The case $p=N$. Choose $s:=2N/3$, so $1<s<N$ and $s^*=2N$. By the already proved case, for $w\in C_c^1(B_1)$,

$$
\|w\|_{L^{2N}(B_1)}\le C\|\nabla w\|_{L^s(B_1)}
\le C |B_1|^{1/s-1/N}\|\nabla w\|_{L^N(B_1)}.
$$

Approximation as above extends this to $w\in W^{1,N}_0(B_1)$. This is the displayed $q=2N$ inequality with $b=N/(2N)-N/N+1=1/2$.

The $L^p$-Poincaré inequality for $W^{1,p}_0(B_1)$ follows from Hölder and the $L^q$ inequality:

$$
\|w\|_{L^p(B_1)}\le |B_1|^{1/p-1/q}\|w\|_{L^q(B_1)}
\le C\|\nabla w\|_{L^p(B_1)} .
$$

4. Mean Poincaré. We first prove it on $B_1$. By the one-dimensional Sobolev ACL argument (if $f\in W^{1,p}(I)$ and $g=f'$, then $f(t)-\int_{a}^{t}g$ is a.e. constant by testing against primitives of smooth functions), after an orthogonal change of variables and Fubini, for every fixed $h\in\mathbb R^N$ and for a.e. $x$ with both $x,x+h\in B_1$,

$$
w(x+h)-w(x)=\int_0^1 \nabla w(x+th)\cdot h\,dt .
$$

Because $B_1$ is convex, the segment belongs to $B_1$. Jensen and the change of variables $y=x+th$ on the subset $\{x:x,x+h\in B_1\}$ give

$$
\int_{B_1\cap(B_1-h)}|w(x+h)-w(x)|^p\,dx
\le |h|^p\int_{B_1}|\nabla w(y)|^p\,dy .
\tag{2}
$$

Jensen's inequality for the average $w_{B_1}$ yields

$$
\int_{B_1}|w-w_{B_1}|^p\,dx
\le \frac1{|B_1|}\int_{B_1}\int_{B_1}|w(x)-w(y)|^p\,dx\,dy .
$$

With $h=y-x$, the double integral equals

$$
\int_{|h|<2}\int_{B_1\cap(B_1-h)}|w(x+h)-w(x)|^p\,dx\,dh ,
$$

so (2) gives $\|w-w_{B_1}\|_{L^p(B_1)}\le C\|\nabla w\|_{L^p(B_1)}$. Scaling gives the stated mean Poincaré inequality with the factor $R$.

5. Poincaré with a vanishing set of positive measure. Suppose $E\subset B_R$, $|E|\ge a|B_R|$, and $w=0$ a.e. on $E$. Let $\bar w=w_{B_R}$. Since $w-\bar w=-\bar w$ on $E$,

$$
|\bar w|\,|E|
\le |E|^{1/p'}\|w-\bar w\|_{L^p(E)}
\le |E|^{1/p'}\|w-\bar w\|_{L^p(B_R)} .
$$

Therefore

$$
|\bar w|^p|B_R|
\le \frac{|B_R|}{|E|}\|w-\bar w\|_{L^p(B_R)}^p
\le a^{-1}\|w-\bar w\|_{L^p(B_R)}^p .
$$

Using $|w|^p\le 2^{p-1}(|w-\bar w|^p+|\bar w|^p)$ and the mean Poincaré inequality gives

$$
\|w\|_{L^p(B_R)}^p\le C_a R^p\|\nabla w\|_{L^p(B_R)}^p ,
$$

as required.
<!-- hyra:end-body -->
