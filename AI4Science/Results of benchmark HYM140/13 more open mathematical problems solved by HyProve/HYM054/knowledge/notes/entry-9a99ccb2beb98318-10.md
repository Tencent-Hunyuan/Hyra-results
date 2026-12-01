# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-9a99ccb2beb98318)

<!-- hyra:body -->
Route inventory and interfaces.

R010/C003 (primary closure route): For $x_k\in\{\Re x\ge0\}$, $S=\sum s_k$, $\bar x=S^{-1}\sum s_kx_k$, C003 is

$$
\sup_{\lambda\in C}\prod_k|1+\lambda(x_k-1)|^{s_k}\ge A(\bar x):=\frac{|1-\bar x|+|1+\bar x|}{2},\quad C=\{\lambda:|\lambda-\tfrac12|=\tfrac12\}.
$$

In F011 coordinates $\lambda=t-i\sigma\sqrt{t(1-t)}$, $0\le t\le1$, this is

$$
\sup_{t,\sigma}\prod_k\bigl(1+t(|x_k|^2-1)+2\sigma\sqrt{t(1-t)}\Im x_k\bigr)^{s_k/2}\ge A(\bar x).
$$

The real sector $q_k=0$ is active by F009. The pure-imaginary sector $p_k=0$ is active for the target class by F010/F012: all roots then lie on $\mathbb T$, F012 gives $\|D\|\le S\|F\|/2$, and F006 gives $|D|=|\Gamma|$ at non-roots. The missing mixed sector is not all $p_k=0$ and not all $q_k=0$. Common-scale normalization to $\min s_k=1$ is valid inside C003 because $A\ge1$ and the left side raises to the common scale power; a submitted fact should state/include this rather than silently using F005 with the same denominator. Matched bridge: non-root C003 $\to$ C002 by the displayed identities; roots by F003/F004 continuity or F014/F012; C002 $\to$ target by F013. Missing: proof or exact bridge counterexample for mixed C003.

R001/C001: F008 yields only the upper inequality. F007 handles coincident, F009 real, and F010/F012 all-boundary pure-imaginary at non-roots; F011 gives the two-branch reduction. Missing C001 is noncoincident mixed $p/q$ data. Equality sufficiency is F012; endpoint necessity can use F014; non-root necessity would require an additional equality characterization or companion input. Keep as credible easier upper route, not primary.

R005/equality: Active all-boundary equality F012. Active endpoint comparison F014 plus F012 excludes equality at a simple circle-root maximizer when some $|a_k|>1$; grouped exponent $>1$ gives zero derivative. Remaining equality need is coupled to a global upper input: C003/C002 via F013 closes it; C001 needs non-root equality supplement.

R003/weighted Lax: P023 notes at non-roots the desired weighted $P$-power inequality is algebraically equivalent to the target for $U=P^{1/m}$; at a simple boundary zero and $m>1$ both sides vanish pointwise, so endpoint derivative control is a separate obligation. Ordinary Lax and Bergman-Rubin reflection for integer exterior roots do not cover fractional exterior roots. Frontier narrowed to endpoint multiplier inequality and reciprocal-sum refinement.

R009/R008 deformation: F015 publishes $\frac{d}{d\lambda}\log\rho(\lambda)$ under unique nondegenerate maximizers and includes the derivative-at-simple-circle-zero case. P025 warns that freezing active boundary points is insufficient for $s>1$; a proof must use global activity inequalities. Missing: no interior local maximum/endpoint-max or exact separated-peak counterexample.

R007 counterpressure: seek exact target counterexample or C003 bridge counterexample, especially mixed $p/q$ data; a C003 counterexample alone would not refute the target but would demote R010. No counterexample is active. V rejections are proof defects, not refutations. R002/R004/R006 remain parked/closed: fractional reflection, radial quotient monotonicity false, foundations now active.
<!-- hyra:end-body -->
