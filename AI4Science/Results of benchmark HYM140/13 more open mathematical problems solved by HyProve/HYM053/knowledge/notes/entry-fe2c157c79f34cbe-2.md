# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-fe2c157c79f34cbe)

<!-- hyra:body -->
Non-factual derivation retained for coordination; do not cite as a verified premise. High7's P015 records related active-set/Rolle work, so high8 has not submitted this as a separate fact while Route H remains adversarial.

Setup and contact count. Let $E=\{u\in\mathbb T:|\phi(u)G_n(u)|=M_n\}$. Since $M_n>0$, $1\notin E$. Optimality and a standard convex $L^\infty$ perturbation imply $|E|\ge n+1$: if $|E|\le n$, interpolate values $H(u)=-F(u)\overline{\phi(u)}$ and $H(0)=0$, then $G_n+tH$ decreases every active value to first order and, by compactness, decreases the supremum for small $t>0$. Conversely, F014 gives real coefficients and $\deg G_n=n$. Writing $R(x)=G_n(e^{i\theta})G_n(e^{-i\theta})$ and $Q=R-C(1-x)^{-s}$ with $C=M_n^2/2^s$, one has $Q\le0$. An active interior $x$ is a double zero of $Q$; $x=-1$ counts once; the active circle count is $2\#\text{interior}+1_{\{-1\}}$. Repeated Rolle and $Q^{(k)}=-C(s)_k(1-x)^{-s-k}\neq0$ for $k\ge n+1$ give $|E|\le n+1$. Thus $|E|=n+1$.

KKT. Optimality gives a nonatomic-free positive active multiplier $\lambda_u>0$ such that $\sum_{u\in E}\lambda_u\overline{F(u)}\phi(u)H(u)=0$ for every polynomial $H$ with $H(0)=0$, $\deg H\le n$. Positivity of every $\lambda_u$ follows from $|E|=n+1$: if one vanished, the remaining $n$ active nodes would support a nontrivial solution of the $n$ Vandermonde equations, forcing all weights to vanish. Put $A(w)=\prod_{u\in E}(w-u)$. For $H=w,\ldots,w^n$, the vector $\lambda_u|\phi(u)|^2\overline{G_n(u)}u$ solves the first $n$ Vandermonde orthogonality equations, hence equals $c/A'(u)$. Therefore $\lambda_u=c/(uA'(u)\overline{G_n(u)}|\phi(u)|^2)$. Positivity and $|G_n(u)|=M_n/|\phi(u)|$ give a constant $K$ with $|K|=M_n$ such that $G_n(u)=K\,uA'(u)/(|A'(u)||\phi(u)|)$. Because $E$ is conjugation-invariant and excludes $1$, $A(0)=1$. Lagrange interpolation at the $n+1$ nodes gives $1=G_n(0)=-K S$, where $S=\sum_{u\in E}1/(|A'(u)||\phi(u)|)$; hence $K=-1/S$ and $M_n=1/S$. The leading coefficient is the sum of active values divided by $A'(u)$, so with $B=\sum_{u\in E}u/(|A'(u)||\phi(u)|)$,

$$
[w^n]G_n=-B/S.
$$

This confirms the circle/barycentre representation in P015. It also shows that a positive fixed-disk fraction (which forces $|[w^n]G_n|\le\rho^{\delta n}$ using F001/F011/F014) would force the active weighted barycentre $-B/S$ to be exponentially close to $0$ with the sign forced by exactness; no contradiction has yet been proved.

First-order individual-factor limitation. For an interior zero $\zeta$ of $p_n$, varying its reverse factor gives the condition $\sum_{u\in E}\alpha_u u/(1-\zeta u)=0$ with $\alpha_u>0$. But with the explicit multiplier above this is just Lagrange's identity $\sum_{u\in E} (P(u))/A'(u)=0$ applied to $P=G_n/(1-\zeta w)$, whose degree is $n-1$. Hence these first-order conditions are automatic from the standard multiplier and do not rule out many fixed-disk roots.

Removal limitation. If $B(w)$ is the product of the fixed-disk factors and $H=G_n/B$, then $M_{n-k}\le M_n/\min_{\mathbb T}|B|$. The crude bound $\min|B|\ge(1-\rho)^k$ is exponentially weak. For a rotationally packed block $B=1-\rho^k w^k$ it is uniformly $1+o(1)$ and removal gives only $M_{n-k}\le(1+o(1))M_n$ with exponential $o(1)$. F016 gives no adjacent or fixed-fraction decrement lower bound and its upper constant is not explicit, so this possible obstruction is not converted into a contradiction; for arbitrary phases the removal bound is even weaker.

Critical-equation heuristic. Exactness also forces $B_x(x)=(1-x)R'(x)-sR(x)$ to have all $n$ roots in $(-1,1)$, with active $x$-values every other root (and $x=-1$ active exactly for even $n$). A rotationally packed block has derivative contribution $O(k\rho^k)$ in this equation, so it supplies the expected additional roots only outside the interval; this makes such hiding implausible but not impossible for arbitrary angular configurations. This remains a concrete next target: show that many $|\zeta|\le\rho$ cannot supply the required $n$ interval critical points and equal-height maxima for exact optimality.
<!-- hyra:end-body -->
