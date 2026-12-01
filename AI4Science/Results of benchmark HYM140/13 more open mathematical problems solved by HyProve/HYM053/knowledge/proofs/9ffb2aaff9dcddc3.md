# Verified proof

[Back to knowledge](../../KNOWLEDGE.md#fact-9ffb2aaff9dcddc3)

<!-- hyra:body -->
Proof. We use the reverse-variable formulation. By active predecessor `3d86745efd11ec93`, $G_n(w):=w^nT_n(1/w)$ is the exact minimizer for

$$
M_n:=\min\{\|\phi G\|_{\mathbb T}:G\in\mathbb C[w],\ G(0)=1,\ \deg G\le n\},\qquad
\phi(w)=\exp(s\operatorname{Log}(1-w)),
$$

with $\phi(1)=0$, and $T_n(0)=[w^n]G_n$. Predecessor `50246e4698f7dd24` gives $M_n\to1$. Predecessors `fd079979041d7a43` and `2da73c87fc8e84ba` give that $G_n$ has real coefficients and degree $n$, that its reverse active set has exactly $n+1$ points, and that

$$
A_n(w):=\prod_{\eta\in E_n}(w-\eta)=G_n(w)+wG_n^{\mathrm r}(w),\qquad
G_n^{\mathrm r}(w):=w^nG_n(1/w).
$$

In particular $A_n(0)=1$, $A_n(1)=2G_n(1)$, and every zero $\zeta$ of $T_n$ satisfies $0<|\zeta|<1$.

Fix $n$, suppress it from most notation, write $G(w)=\sum_{k=0}^n a_kw^k$ with $a_0=1$, and put $a:=a_n=T_n(0)$. Let $M:=M_n$. For $x=\cos\theta$ put

$$
R(x):=G(e^{i\theta})G(e^{-i\theta}),\qquad
\mathcal R(t):=R(1-t)\quad(t\in\mathbb R).
$$

Then $\mathcal R$ is a real polynomial of degree $n$. The coefficient of $w^n+w^{-n}$ in $G(w)G(w^{-1})$ is $a_na_0=a$, and $w^n+w^{-n}=2T_n(x)$, where the Chebyshev polynomial $T_n$ has leading coefficient $2^{n-1}$. Hence $R$, and therefore $\mathcal R$, have top coefficients

$$
[x^n]R(x)=2^na,\qquad [t^n]\mathcal R(t)=(-1)^n2^na. \tag{1}
$$

On the circle, with $t=1-x$,

$$
|\phi(e^{i\theta})G(e^{i\theta})|^2=(2t)^s\mathcal R(t).
$$

Set

$$
C:=\frac{M^2}{2^s},\qquad q(t):=\mathcal R(t)-Ct^{-s}\quad(0<t\le2).
$$

Then $q(t)\le0$. Let $L:=n+1$. Since $G$ has real coefficients, the active set is conjugation invariant. Let $r$ be the number of active $x$-values in $(-1,1)$, and let $\epsilon\in\{0,1\}$ indicate whether $x=-1$ is active. Then $2r+\epsilon=L$. As in predecessor `890f625365f9ba03`, each interior active $x$-value contributes multiplicity at least $2$ to

$$
Q(x):=R(x)-C(1-x)^{-s},
$$

and $x=-1$, if active, contributes multiplicity at least $1$. Thus the total multiplicity $N$ of zeros of $Q$ on $[-1,1)$ satisfies $N\ge2r+\epsilon=L$. But

$$
Q^{(L)}(x)=-C(s)_L(1-x)^{-s-L}<0\qquad(-1<x<1),
$$

because $\deg R=n=L-1$, and the same formula gives $Q^{(L)}(-1)<0$. We now prove the needed upper multiplicity bound without citation. Let $g$ be real analytic on a neighbourhood of a compact interval $[a,b]$, and let $Z(g)$ denote its total zero multiplicity on $[a,b]$. If $Z(g)>0$, list its distinct zeros $y_1<\cdots<y_m$ with multiplicities $\mu_1,\ldots,\mu_m$. At each $y_i$, $g'$ has a zero of multiplicity $\mu_i-1$, and by ordinary Rolle's theorem $g'$ has at least one zero in each interval $(y_i,y_{i+1})$. Hence

$$
Z(g')\ge \sum_{i=1}^m(\mu_i-1)+(m-1)=Z(g)-1.
$$

Iterating gives $Z(g^{(j)})\ge Z(g)-j$ whenever $Z(g)>j$. Since all zeros of $Q$ lie in $[-1,1)$, choose $b<1$ with every such zero in $[-1,b]$; $Q$ is analytic on a neighbourhood of $[-1,b]$. If $N>L$, the iteration would give a zero of $Q^{(L)}$ on $[-1,b]$, contradicting the strict negativity displayed above, including at $-1$. Therefore $N\le L$. Since also $N\ge L$, we have $N=L$, every interior active $x$-value has multiplicity exactly $2$, and $x=-1$, if present, has multiplicity exactly $1$.

List the corresponding $t=1-x$ values, repeating an interior value twice and including $2$ once if $x=-1$ is active, as

$$
d_1,\ldots,d_L\in(0,2].
$$

Set

$$
B(t):=\prod_{\nu=1}^L(d_\nu-t),\qquad D_0:=B(0)=\prod_{\nu=1}^Ld_\nu>0.
$$

The preceding multiplicities show that $Ct^{-s}-\mathcal R(t)$ is divisible by $B(t)$ in the analytic sense on $(0,\infty)$. Since $\mathcal R/C$ has degree $n=L-1$ and $\mathcal R(d_\nu)=Cd_\nu^{-s}$ with the required derivative agreement at repeated $d_\nu$, $\mathcal R/C$ is the Hermite interpolation polynomial for $f(t):=t^{-s}$ at the multiset $\{d_\nu\}$.

We next record the needed Stieltjes identity. Define the positive constant

$$
\kappa:=\left(\int_0^\infty\frac{v^{-s}}{1+v}\,dv\right)^{-1}.
$$

Then, for every $t>0$, the substitution $u=tv$ gives the elementary identity

$$
\kappa\int_0^\infty\frac{u^{-s}}{t+u}\,du=t^{-s}. \tag{S}
$$

For any such $B$, if $H$ is the Hermite interpolant of $f(t)=t^{-s}$ at the multiset $\{d_\nu\}$, then for $t>0$

$$
\frac{f(t)-H(t)}{B(t)}
=\kappa\int_0^\infty\frac{u^{-s}}{B(-u)(t+u)}\,du. \tag{2}
$$

For $L=1$, say $B(t)=d-t$, identity (2) follows from (S) and

$$
\frac1{(u+t)(u+d)}=\frac1{d-t}\left(\frac1{u+t}-\frac1{u+d}\right),
$$

because the right-hand side of (2) is then

$$
\frac1{d-t}\kappa\int_0^\infty\left(\frac1{u+t}-\frac1{u+d}\right)u^{-s}\,du
=\frac{t^{-s}-d^{-s}}{d-t}
=\frac{f(t)-f(d)}{B(t)}.
$$

If (2) holds for $B$ and $H$, and one more number $d$ is adjoined, possibly equal to an earlier one, write $E_B(t):=(f(t)-H(t))/B(t)$. This function is analytic at $t=d$. The new interpolant is $H_1(t):=H(t)+E_B(d)B(t)$, and the new quotient is

$$
E_1(t)=\frac{E_B(t)-E_B(d)}{d-t}.
$$

Using the displayed resolvent identity and the integral formula for $E_B$ proves (2) for $B_1(t):=(d-t)B(t)$. Induction proves (2) in general.

Apply (2) with $H=\mathcal R/C$, and define

$$
E(t):=\frac{Ct^{-s}-\mathcal R(t)}{B(t)}=C\,\frac{f(t)-H(t)}{B(t)}.
$$

Let

$$
I_B:=\kappa\int_0^\infty\frac{u^{-s}}{B(-u)}\,du.
$$

The integrals converge: near $u=0$ the integrand is $O(u^{-s})$, and near infinity it is $O(u^{-s-L})$. Since $t/(t+u)\le1$ and tends to $1$, dominated convergence gives

$$
\lim_{t\to\infty}tE(t)=CI_B.
$$

On the other hand, by (1) and $\deg B=L=n+1$,

$$
\lim_{t\to\infty}tE(t)=2^na. \tag{3}
$$

Hence

$$
2^na=CI_B. \tag{4}
$$

Now evaluate the interpolant at $t=0$. Define

$$
K_B:=\kappa\int_0^\infty
\left(\frac1{D_0}-\frac1{B(-u)}\right)u^{-s-1}\,du.
$$

This integral also converges: the bracket is $O(u)$ at $u=0$, so the integrand is $O(u^{-s})$ there, and it is $O(u^{-s-1})$ at infinity. Identity (S) gives

$$
D_0^{-1}t^{-s}
=\kappa\int_0^\infty\frac{D_0^{-1}u^{-s}}{t+u}\,du .
$$

Therefore, from (2),

$$
\frac{f(t)-H(t)}{B(t)}
-D_0^{-1}t^{-s}
\longrightarrow -K_B
\qquad(t\downarrow0),
$$

because the difference from the integral equals

$$
\kappa\int_0^\infty
\left(B(-u)^{-1}-D_0^{-1}\right)\frac{u^{-s}}{t+u}\,du
\to
-K_B.
$$

Meanwhile $t^{-s}(B(t)^{-1}-D_0^{-1})\to0$. Therefore

$$
H(0)=D_0K_B. \tag{5}
$$

We need $H(0)=\mathcal R(0)/C$. At $x=1$, $\mathcal R(0)=R(1)=G(1)^2$. Moreover $A_n(1)=2G(1)$ by predecessor `2da73c87fc8e84ba`. If the active points are grouped as above, then

$$
A_n(1)^2=\prod_{\nu=1}^L(2d_\nu)=2^LD_0.
$$

Thus

$$
\mathcal R(0)=G(1)^2=\frac{A_n(1)^2}{4}=2^{L-2}D_0. \tag{6}
$$

Equations (5), $H(0)=\mathcal R(0)/C$, and (6) give

$$
C=\frac{2^{L-2}}{K_B}. \tag{7}
$$

Combining (4) and (7), and using $L=n+1$, yields

$$
a=\frac{I_B}{2K_B}. \tag{8}
$$

Introduce

$$
z_\nu:=\frac1{2d_\nu}>0,\qquad
\Pi:=\prod_{\nu=1}^Lz_\nu,\qquad
\mathcal A(v):=\prod_{\nu=1}^L(1+z_\nu v)^{-1}\quad(v\ge0).
$$

Then

$$
B(-u)=\prod_{\nu=1}^L(d_\nu+u)
=2^{-L}\Pi^{-1}\prod_{\nu=1}^L(1+2z_\nu u).
$$

With $v=2u$,

$$
I_B=\kappa\,2^{L+s-1}\Pi J,\qquad
J:=\int_0^\infty v^{-s}\mathcal A(v)\,dv,
$$

and

$$
K_B=\kappa\,2^{L+s}\Pi K,\qquad
K:=\int_0^\infty(1-\mathcal A(v))v^{-s-1}\,dv.
$$

Thus (8) becomes

$$
a=\frac{J}{4K}, \tag{9}
$$

and (7) together with $M^2=2^sC$ gives

$$
M^2=\frac1{4\kappa\Pi K}. \tag{10}
$$

Predecessor `50246e4698f7dd24` gives $M\ge1$; hence

$$
\Pi K\le C_1:=\frac1{4\kappa}. \tag{11}
$$

We also need a polynomial lower bound for $\Pi$. Since

$$
\Pi=\prod_{\nu=1}^L(2d_\nu)^{-1}=\frac1{|A_n(1)|^2}=\frac1{4G(1)^2},
$$

it suffices to bound $G(1)$ above. Write $F:=\phi G=\sum_{j\ge0}b_jw^j$. Since $\|F\|_{\mathbb T}=M$ and $G=1$ is admissible, $1\le M\le2^s$; all coefficients satisfy $|b_j|\le M$. With $c_\ell:=(s)_\ell/\ell!$, the first $n+1$ coefficients of $G=F(1-w)^{-s}$ give

$$
G(1)=\sum_{k=0}^n\sum_{j=0}^k b_jc_{k-j}
=\sum_{j=0}^n b_j\sum_{\ell=0}^{n-j}c_\ell.
$$

For $0<s<1$, $c_0=1$ and $c_{\ell+1}/c_\ell=(\ell+s)/(\ell+1)<1$, so $0<c_\ell\le1$. Therefore

$$
|G(1)|\le M\sum_{\ell=0}^n(n-\ell+1)c_\ell
\le2^s(n+1)^2.
$$

Consequently

$$
\Pi\ge\Pi_0:=2^{-2s-2}(n+1)^{-4}. \tag{12}
$$

Finally choose the unique $V>0$ such that $\mathcal A(V)=1/2$. For $0\le v\le V$, $\mathcal A(v)\ge1/2$, so

$$
J\ge\frac12\int_0^Vv^{-s}\,dv=\frac{V^{1-s}}{2(1-s)}. \tag{13}
$$

For $v\ge V$, $1-\mathcal A(v)\ge1/2$, so

$$
K\ge\frac12\int_V^\infty v^{-s-1}\,dv=\frac{V^{-s}}{2s}. \tag{14}
$$

From (11) and (14),

$$
\Pi V^{-s}\le2sC_1=\frac{s}{2\kappa},
\qquad\text{hence}\qquad
V\ge\left(\frac{2\kappa\Pi}{s}\right)^{1/s}. \tag{15}
$$

Using (9), (11), (13), and (15),

$$
a=\frac{J}{4K}
\ge\frac{\Pi J}{4C_1}
\ge \frac{\kappa}{2(1-s)}\Pi V^{1-s}
\ge
\frac{\kappa}{2(1-s)}
\left(\frac{2\kappa}{s}\right)^{(1-s)/s}
\Pi^{1/s}.
$$

With (12), there is a constant $\gamma_s>0$, depending only on $s$, such that

$$
a=T_n(0)\ge\gamma_s(n+1)^{-4/s}. \tag{16}
$$

The integral formula (9) also gives $a>0$. By predecessor `2da73c87fc8e84ba`, all zeros $\zeta$ of $T_n$ satisfy $0<|\zeta|<1$, so

$$
0<a=T_n(0)=\prod_{j=1}^n(-\zeta_{j,n}),\qquad |T_n(0)|\le1. \tag{17}
$$

Equations (16) and (17) imply

$$
\frac1n\log|T_n(0)|\longrightarrow0. \tag{18}
$$

It remains to apply the bridge `d3946efacbd62207`. Predecessor `50246e4698f7dd24` gives $M_n\to1$; predecessor `94ba8f605762a342` gives the coefficientwise convergence

$$
[w^\ell]G_n\to[w^\ell](1-w)^{-s}\qquad(\ell\ge0);
$$

predecessor `fd079979041d7a43` gives $T_n(0)\ne0$; and (18) is the remaining product hypothesis. Hence `d3946efacbd62207` yields $\nu_n\to m_{\mathbb T}$ weak-*, as required.
<!-- hyra:end-body -->
