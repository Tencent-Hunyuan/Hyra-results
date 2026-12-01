# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-3fbb8f6440acca5c)

<!-- hyra:body -->
Motivation and expected dichotomy. For one wall $g=B+C|x|^2$, the conditional $y$-density is the standard Gaussian multiplied by a penalty that increases in $|y|$, so its variance is at most one before whitening. A sharper estimate compares the $y$-scale with $U=\min(g,1)+\min(1,1/s)$: heuristically and plausibly rigorously, $b\lesssim (E U^3/EU)^{1/2}$. For $U=\min(B+CZ,1)+h$, $Z$ a $d$-dimensional chi-square variable, a moment bound $E U^3\lesssim (E U)^3$ gives $b\lesssim EU$, and hence $bs\lesssim sB+n+1$. If the post-whitening wall score $bs$ were $\omega(n)$, then $sB/n\to\infty$; the side-arm and active-tail masses are $O(n/(sB))$, so a central slab $|y|\le B$, capped at a fixed Gaussian quantile when $B$ is large, has mass tending to one and $O_c(\sqrt n)$ score. In the complementary regime $sB=O(n)$, a truncated box capturing the flat height and an $O_c(1)/s$ active tail should have $bs=O_c(n)$.

For parallel walls, Hessian convexity gives $\sum_jC_js_j\le1/2$. The total side-arm loss from all walls is controlled by $\sum_jC_jE|x|^2$, i.e. by $O(n/s)$ in the common-slope model and by an analogous weighted bound with $s_j$ after normalization. The independent case $C_j=0$ is already supported by F020/F025: making each one-dimensional core too small forces post-whitened slopes only of order the number of factors. Independent products with steep slopes make every factor concentrate in its core. These are route sketches, not a published proof; the conjecture is recorded as a precise target for either closure or counterexample.

The most valuable pressure test is the parameter regime $B_j\to0$, $C_j>0$, and $s_j\gg n$. The conjecture predicts that whitening shrinks the effective slope or concentration restores a central product box. A refutation must quantify over all symmetric convex selectors, not just local antipodal side-arm losses as in literal C007.

<!-- hyra:end-body -->
