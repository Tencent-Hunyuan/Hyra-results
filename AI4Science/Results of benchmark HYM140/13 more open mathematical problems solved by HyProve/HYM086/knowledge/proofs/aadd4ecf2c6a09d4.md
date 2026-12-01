# Verified proof

[Back to knowledge](../../KNOWLEDGE.md#fact-aadd4ecf2c6a09d4)

<!-- hyra:body -->
Write $\Phi(s)=|s|^{p-2}s$, $\Theta=\Phi^{-1}$, and $p'=p/(p-1)$.

First reduce to $(0,1)$. If $I=(a,b)$, $L=b-a$, set $v(y)=u(a+Ly)$, $g(y)=L^pf(a+Ly)$, $\widetilde\lambda=L^p\lambda$. Then

$$
-(\Phi(v'))'=\widetilde\lambda\Phi(v)+g\quad\text{on }(0,1),
\qquad \lambda_1(0,1)=L^p\lambda_1(I).
$$

The hypotheses are preserved: $g\in L^\gamma(0,1)$, $g\ge0$, $g\not\equiv0$; if $p>2$ and $f$ is bounded near the midpoint of $I$, then $g$ is bounded near $1/2$; if $p<2$ there is no extra condition. It is enough to prove the theorem on $(0,1)$; the final rescaling and F018 on $I$ give existence and transfer uniqueness.

Assume $I=(0,1)$. Let $G,K_0,\phi_0$ be as in F020, $\varphi=\phi_0/\|\phi_0\|_p$, and

$$
S=\frac{\varphi}{\varphi'(0)}=\frac{\phi_0}{\phi_0'(0)}.
$$

F002 gives $\lambda_1=(p-1)K_0^p$, and differentiating the definition of $\phi_0$ gives

$$
-(\Phi(S'))'=\lambda_1S^{p-1},\quad S(0)=S(1)=0,\quad S>0\text{ on }(0,1),\quad S'(0)=1.
\tag{1}
$$

Let $A=\int_0^1 f\varphi>0$, $c=A^{1/(p-1)}$, and $\alpha_*=c\varphi'(0)>0$; then $c\varphi=\alpha_*S$. Fix $0<\rho<\alpha_*/2$ and put $I_0=[\alpha_*-\rho,\alpha_*+\rho]$.

For $\varepsilon>0$, $\lambda=\lambda_1+\varepsilon$, make the normalization explicit. If $u\in W^{1,p}_0(0,1)$ solves

$$
-(\Phi(u'))'=\lambda\Phi(u)+f,
\tag{P}
$$

weakly, then in one dimension $u\in C([0,1])$, so $\lambda\Phi(u)+f\in L^1$. The weak equation implies $\Phi(u')\in W^{1,1}$, hence $u'=\Theta(\Phi(u'))$ is continuous and $u\in C^1$. Define

$$
z=-\varepsilon^{1/(p-1)}u,\qquad R=\Phi(z').
$$

Since $R=-\varepsilon\Phi(u')$, differentiating gives a.e.

$$
R'=-\varepsilon(\Phi(u'))'=\varepsilon(\lambda\Phi(u)+f)
=-\lambda\Phi(z)+\varepsilon f.
$$

Also $z(0)=z(1)=0$. Conversely, if $Z,R$ solve

$$
Z'=\Theta(R),\qquad R'=-\lambda\Phi(Z)+\varepsilon f(x),\qquad Z(0)=0,
\tag{2}
$$

and $Z(1)=0$, define $u=-\varepsilon^{-1/(p-1)}Z$. Then $\Phi(u')=-\varepsilon^{-1}R$ and

$$
-(\Phi(u'))'=\varepsilon^{-1}R'
=\lambda\Phi(u)+f,
$$

weakly, with $u(0)=u(1)=0$. Thus weak solutions of (P) are exactly shooting solutions of (2) with terminal value $Z(1)=0$, once the IVP is shown unique. The shooting parameter is $\alpha=Z'(0)>0$, equivalently $R(0)=\alpha^{p-1}$:

$$
Z(0)=0,\qquad R(0)=\alpha^{p-1}.
\tag{2a}
$$

The Carath\'eodory existence theorem applies to (2)-(2a): the field is continuous in $(Z,R)$, measurable in $x$, and locally $L^1$-dominated because $f\in L^\gamma\subset L^1$. To see solutions are global, let $M(x)=\sup_{[0,x]}|Z|$. Then

$$
|R(x)|\le \alpha^{p-1}+\lambda\int_0^x|Z|^{p-1}\,dt+\varepsilon\int_0^x f\,dt
\le C+C M(x)^{p-1},
$$

so $|Z'(t)|\le C(1+M(x))$ for $t\le x$. Hence $M(x)\le C\int_0^x(1+M(t))dt$, and Gronwall gives uniform bounds for $\alpha\in I_0$, $0<\varepsilon\le1$.

Uniform convergence to the unforced shooting family follows: for $\alpha\in I_0$,

$$
Z_{\alpha,\varepsilon}\to\alpha S\quad\text{in }C^1,\qquad
R_{\alpha,\varepsilon}\to\alpha^{p-1}\Phi(S')
\quad\text{uniformly}.
\tag{3}
$$

Indeed, any sequence $\varepsilon_n\to0$, $\alpha_n\to\alpha\in I_0$, with chosen solutions, is precompact by the bounds and equicontinuity; passing to the integral equations and using $\varepsilon_n\int_0^x f\to0$ gives an unforced solution with initial slope $\alpha$. The unforced IVP is unique: before the first zero of $R$, the energy

$$
\frac{p-1}{p}|Z'|^p+\frac{\lambda_1}{p}Z^p=\frac{p-1}{p}\alpha^p
$$

identifies $Z=\alpha S$; after the maximum the same energy identifies the reflected branch, and (1) makes the next zero $x=1$. Thus all subsequential limits coincide.

Choose $0<a_0<1/2<b_0<1$. If $1<p<2$, take $a_0=1/4$, $b_0=3/4$. If $p>2$, choose $a_0,b_0$ inside an interval where $f$ is essentially bounded. By (3), after shrinking $\varepsilon$, every solution with $\alpha\in I_0$ satisfies

$$
R\ge m\ \text{on }[0,a_0],\qquad R\le -m\ \text{on }[b_0,1],\qquad Z\ge m\ \text{on }[a_0,b_0].
\tag{4}
$$

If $p>2$, shrink further so that on $[a_0,b_0]$,

$$
R'=-\lambda Z^{p-1}+\varepsilon f\le -m\quad\text{a.e.}
\tag{5}
$$

Then $R$ has one zero $\xi\in(a_0,b_0)$ and

$$
|R(x)|\ge m|x-\xi|\quad(x\in[a_0,b_0]).
\tag{6}
$$

We now prove uniqueness of the IVP for every $\alpha\in I_0$ and small $\varepsilon$; this is needed also for non-root trajectories with $T<0$. Let $(Z,R)$ and $(\widetilde Z,\widetilde R)$ be two solutions with the same data, and set $D=Z-\widetilde Z$, $E=R-\widetilde R$.

On $[0,a_0]$, $R,\widetilde R\ge m$ and $Z,\widetilde Z\ge c x$. Secant bounds give

$$
|D'|\le C|E|,\qquad |E'|\le Cg(x)|D|,
$$

with $g(x)=1$ if $p\ge2$ and $g(x)=x^{p-2}$ if $1<p<2$. Since $g\in L^1(0,a_0)$, Gronwall yields $D=E=0$ on $[0,a_0]$.

On $[a_0,b_0]$, if $p<2$, $\Theta$ is locally Lipschitz and $Z,\widetilde Z\ge m$, so $\Phi$ is locally Lipschitz; ordinary Gronwall gives equality. If $p>2$, use (5)-(6). Each $R,\widetilde R$ has a single zero in $[a_0,b_0]$; denote them $\xi,\widetilde\xi$. On any interval where both signs are known, the elementary inequality

$$
|\Theta(r)-\Theta(\widetilde r)|\le C(|r|+|\widetilde r|)^{(2-p)/(p-1)}|r-\widetilde r|
$$

and the lower bounds $|R|\ge m|x-\xi|$, $|\widetilde R|\ge m|x-\widetilde\xi|$, together with $|\Phi(Z)-\Phi(\widetilde Z)|\le C|D|$ on $Z,\widetilde Z\ge m$, give an integrable coefficient. If $\xi<\widetilde\xi$, apply weighted Gronwall first on $[a_0,\xi]$, obtaining $D=E=0$ at $x=\xi$; on $[\xi,\widetilde\xi]$ the sum $|R|+|\widetilde R|$ is bounded below by a positive constant, so another Gronwall step gives equality up to $\widetilde\xi$, contradicting the sign change of the two $R$'s unless $\xi=\widetilde\xi$. Hence the zeros coincide. A final weighted Gronwall on each side of the common zero, with coefficient $C|x-\xi|^{-(p-2)/(p-1)}\in L^1$, gives $D=E=0$ on $[a_0,b_0]$.

It remains to treat $[b_0,1]$, especially when $1<p<2$. Here $R,\widetilde R\le-m$, hence

$$
Z'\le -\sigma,\qquad \widetilde Z'\le -\sigma
$$

for some $\sigma>0$. Thus each of $Z,\widetilde Z$ is strictly decreasing and has at most one zero in $[b_0,1]$. We already know $Z=\widetilde Z$ and $R=\widetilde R$ at $b_0$, with $Z(b_0)>0$.

If $1<p<2$, consider the possible right-tail zeros in $[b_0,1]$.
- If neither trajectory has a zero, then $Z,\widetilde Z$ are positive on the compact interval $[b_0,1]$; hence $\min(Z,\widetilde Z)\ge\mu>0$ for some pair-dependent $\mu$, so the $\Phi$-secant is bounded by $C\mu^{p-2}$. Since $\Theta$ is locally Lipschitz in this range ($p<2$), Gronwall gives equality on $[b_0,1]$.
- If exactly one has a zero, say $Z(\tau)=0$ and $\widetilde Z>0$ on $[b_0,1]$, then $\widetilde Z\ge\widetilde Z(\tau)>0$ on $[b_0,\tau]$; the $\Phi$-secant is again bounded there. Gronwall gives $Z=\widetilde Z$ on $[b_0,\tau]$, contradicting $0=Z(\tau)<\widetilde Z(\tau)$. The other case is symmetric.
- If both have zeros $\tau,\widetilde\tau$, the preceding argument excludes $\tau\ne\widetilde\tau$; hence $\tau=\widetilde\tau$. For $x<\tau$, monotonicity with slope $\le-\sigma$ gives $Z(x),\widetilde Z(x)\ge\sigma(\tau-x)$; for $x>\tau$, $|Z(x)|,|\widetilde Z(x)|\ge\sigma(x-\tau)$. Therefore the $\Phi$-secant is bounded by

$$
C|\!x-\tau\!|^{p-2},
$$

which is integrable because $p>1$. Since $\Theta$ is locally Lipschitz and $D(b_0)=E(b_0)=0$, weighted Gronwall on $[b_0,\tau]$ gives equality up to $\tau$. At $x=\tau$, continuity and the already established equality to the left also give $E(\tau)=0$. Applying the same weighted Gronwall on $[\tau,1]$ gives equality to $x=1$.

If $p>2$, then on $[b_0,1]$ $R,\widetilde R\le-m$, so $\Theta$ is Lipschitz, and $\Phi$ is locally Lipschitz on the bounded range of $Z,\widetilde Z$ (with no singularity at zero because $p-1>1$). Ordinary Gronwall gives equality. This completes IVP uniqueness and continuous dependence in $\alpha$ on $I_0$. Thus $T(\alpha,\varepsilon):=Z_{\alpha,\varepsilon}(1)$ is well defined and continuous.

Fix a zero $T(\alpha,\varepsilon)=0$ with $\alpha\in I_0$ and $\varepsilon$ small. By (4) and the endpoint condition, $Z>0$ on $(0,1)$, $R(1)<0$, and

$$
Z(x)\ge c\min\{x,1-x\}.
\tag{7}
$$

By the converse normalization, $u=-\varepsilon^{-1/(p-1)}Z$ is a weak solution, so F020 applies to zeros.

For small $h$, write $Z^h=Z_{\alpha+h,\varepsilon}$, $R^h=R_{\alpha+h,\varepsilon}$, and define

$$
D_h=\frac{Z^h-Z}{h},\qquad E_h=\frac{R^h-R}{h}.
$$

With secant coefficients

$$
A_h=\frac{\Theta(R^h)-\Theta(R)}{R^h-R},\qquad
B_h=\frac{\Phi(Z^h)-\Phi(Z)}{Z^h-Z},
$$

we have

$$
D_h'=A_hE_h,\qquad E_h'=-\lambda B_hD_h,\qquad
D_h(0)=0,\quad E_h(0)=\frac{(\alpha+h)^{p-1}-\alpha^{p-1}}h .
\tag{8}
$$

The elementary bounds

$$
|A_h|\le C(|R^h|+|R|)^{(2-p)/(p-1)},\qquad
|B_h|\le C(|Z^h|+|Z|)^{p-2}
\tag{9}
$$

hold. If $p<2$, $A_h$ is uniformly bounded and (7) gives $B_h\le C(x^{p-2}+(1-x)^{p-2})\in L^1$, even if $Z^h$ crosses zero before $x=1$. If $p>2$, $B_h$ is bounded, $A_h$ is bounded outside $[a_0,b_0]$, and on $[a_0,b_0]$, (6) gives $A_h\le C|x-\xi|^{-(p-2)/(p-1)}$, with exponent $<1$. Hence $A_h,B_h$ are dominated in $L^1$ uniformly in $h$. Gronwall bounds $D_h,E_h$; dominated convergence gives $A_h\to\Theta'(R)$, $B_h\to\Phi'(Z)$ in $L^1$; a second Gronwall comparison yields $D_h\to Y$, $E_h\to K$ uniformly, where

$$
Y'=\Theta'(R)K,\qquad K'=-\lambda\Phi'(Z)Y,\qquad
Y(0)=0,\quad K(0)=(p-1)\alpha^{p-2}.
\tag{10}
$$

Thus $T_\alpha(\alpha,\varepsilon)=Y(1)$ exists at every such zero. Since $Z>0$,

$$
Y'=\frac1{p-1}|R|^{(2-p)/(p-1)}K,\qquad
K'=-\lambda(p-1)Z^{p-2}Y.
\tag{11}
$$

Let $\varepsilon_n\downarrow0$ and let $\alpha_n\in I_0$ be zeros. By the normalization equivalence, $u_n=-\varepsilon_n^{-1/(p-1)}Z_n$ is a weak solution, so F020 gives

$$
Z_n=-\varepsilon_n^{1/(p-1)}u_n\to c\varphi=\alpha_*S
\quad\text{in }C^1,
\tag{12}
$$

and $\alpha_n\to\alpha_*$. Let $Y_n,K_n$ solve (11). At $\varepsilon=0,\alpha=\alpha_*$, the limiting system has the solution

$$
Y_0=S,\qquad K_0=(p-1)\alpha_*^{p-2}\Phi(S'),
\tag{13}
$$

verified from (1) by substitution.

The coefficients converge in $L^1$. For $Z_n^{p-2}$: if $p\ge2$, bounded convergence applies; if $p<2$, (12) and endpoint slopes give $Z_n(x)\ge c\min\{x,1-x\}$, hence the integrable majorant $C(x^{p-2}+(1-x)^{p-2})$. For $|R_n|^{(2-p)/(p-1)}$: if $p<2$, the exponent is positive and $R_n\to\alpha_*^{p-1}\Phi(S')$ uniformly. If $p>2$, set $\nu=(p-2)/(p-1)<1$. On $[a_0,b_0]$, (5)-(6) yields $|R_n|\ge m|x-\xi_n|$ with $\xi_n\to1/2$, so

$$
\int_{|x-1/2|<\eta}|R_n|^{-\nu}\le C\eta^{1-\nu}
$$

uniformly; outside $x=1/2$ dominated convergence applies. Thus the coefficients converge in $L^1$ in both regimes, and Gronwall gives

$$
Y_n\to S\quad\text{uniformly}.
\tag{14}
$$

Since $f\in L^1$,

$$
\int_0^1 fY_n\to\int_0^1 fS>0.
\tag{15}
$$

At a zero, set $W=ZK-(p-1)RY$. Differentiating and using (2), (11), the $Z'$, $Y'$, and $Z^{p-1}$ terms cancel:

$$
W'=-(p-1)\varepsilon fY.
$$

Since $W(0)=0$ and $Z(1)=0$,

$$
-(p-1)R(1)Y(1)=-(p-1)\varepsilon\int_0^1 fY.
$$

As $R(1)<0$,

$$
T_\alpha(\alpha,\varepsilon)=Y(1)
=
-\varepsilon\,\frac{\int_0^1 fY}{-R(1)}.
\tag{16}
$$

Along zeros with $\varepsilon\to0$, $R(1)\to\alpha_*^{p-1}\Phi(S'(1))<0$ and (15) holds. Hence, for $\varepsilon$ small, every zero with $\alpha\in I_0$ has $T_\alpha<0$.

Shrink $\varepsilon_0$ so that F020 forces every weak solution with $0<\varepsilon<\varepsilon_0$ to have normalized profile $C^1$-within $\rho/2$ of $c\varphi$. By the normalization equivalence and IVP uniqueness, every weak solution gives a zero with $\alpha\in I_0$. Conversely, every zero gives a weak solution, so F020 locates all zeros in $I_0$. Also shrink $\varepsilon_0$ below the F018 existence bound.

For fixed $0<\varepsilon<\varepsilon_0$, F018 gives at least one weak solution, hence at least one zero. All zeros lie in $I_0$, and every zero has $T_\alpha<0$, hence is isolated. The zero set is closed in compact $I_0$, so finite. If two zeros existed, consecutive zeros $\alpha_1<\alpha_2$ would satisfy $T<0$ just right of $\alpha_1$ and $T>0$ just left of $\alpha_2$, contradicting continuity and having no zero between. Thus there is exactly one weak solution; its normalized profile is positive, so $u<0$.

Finally rescale: $g(y)=L^pf(a+Ly)$ and $\widetilde\lambda=L^p\lambda$ satisfy the unit theorem; uniqueness for $\widetilde\lambda\in(\lambda_1(0,1),\lambda_1(0,1)+L^p\delta)$ gives uniqueness for $\lambda\in(\lambda_1(I),\lambda_1(I)+\delta)$. F018 on $I$ supplies existence on a possibly smaller one-sided interval. The affine map preserves strict negativity and gives exactly one solution.
<!-- hyra:end-body -->
