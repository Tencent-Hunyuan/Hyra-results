# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-fbbab7d978210abc)

<!-- hyra:body -->
Method for F057. For each flat-core factor set $Y_i=(|x_i|-b_i)_+$ and $\chi_i=1_{\{|x_i|>b_i-p_i\}}$. The high-mass event imposes $\sum Y_i/p_i^2\le m/\epsilon$ and $\sum\chi_i/p_i\le5m/\epsilon$; Markov plus $E Y_i<p_i^2$, $P(\chi_i=1)<5p_i$ loses only $2\epsilon$. For a convex-hull point with vertex resources $u_i,\beta_i$, $|x_i|\le b_i+u_i-p_i(1-\beta_i)$. Thus an active coordinate satisfies $u_i+p_i\beta_i>p_i$, giving $\sum_{Y_i(x_i)>0}1/p_i<\sum u_i/p_i^2+\sum\beta_i/p_i\le6m/\epsilon$. Since $\sigma_i<4$, $b_i\le5/2$, $p_i\le10^{-2}$, this bounds the flat-block radial score by $61m/\epsilon$. Product with a Gaussian ball of mass $\sqrt c$ gives total mass at least $c$ and the displayed constants.

F047 scope check (not separately submitted). In F047's proof, after normalization the steep factor has flat interval $[0,a]$, transition length $h/(\alpha_0 S)$ with $h=m^{-2}$, tail slope $S$, and one-sided tail $Q=e^{-h}/(2Z_+S)$. Take $p=4Q$, $\sigma=Sp=2e^{-h}/Z_+$. For large $m$, F047's estimates give $Z_+<2e^{-h}$, so $\sigma\ge1$, while $p\le10^{-2}$ and $h/(\alpha_0 S)\le1/(50S)=p/(50\sigma)$. Thus its steep factors satisfy F057; the Gaussian half is explicit in F057. This only records scope of the new verified theorem and is not a proof premise beyond F047/F057.

Negative-side assessment. F038/P026 already identify the radial side-arm obstruction: to keep side mass fixed one needs $s=O(\dim)$, then midpoint radial score is $O(n)$, whereas refuting arbitrary constants $K$ would require $s\gg Kn$ and destroys the side mass. A C008 counterexample must quantify over every convex subset; F023/F026 scalar-hull or fixed-hull witnesses remain method-only. Literal C008 for arbitrary high-mass thresholds also remains stronger than F057: our selector gives the additive and Markov-scale assertions, not an arbitrary-threshold multiplicative sublevel inclusion.
<!-- hyra:end-body -->
