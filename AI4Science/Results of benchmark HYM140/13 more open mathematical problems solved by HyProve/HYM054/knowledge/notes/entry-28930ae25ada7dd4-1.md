# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-28930ae25ada7dd4)

<!-- hyra:body -->
Candidate proof skeleton retained here for main's assessment; it has not passed `fact_submit` and is not certified.

For an admissible datum, let F065/F068/F072 supply radial $F,D$, continuity, attained finite norms and branch independence. Put $\Gamma(\eta)=SF(\eta)-\eta D(\eta)$. At any non-root $\zeta$, define $b_k=a_k/\zeta$, $x_k=(b_k+1)/(b_k-1)$, so $\operatorname{Re}x_k=(|b_k|^2-1)/|b_k-1|^2\ge0$. Set $\Lambda=\min s_k$, $r_k=s_k/\Lambda$, $Q=m\Lambda$. If $s_{k_0}=\Lambda$ then $Q=ms_{k_0}\in\mathbb Z_{>0}$, and $Qr_k=ms_k\in\mathbb Z_{>0}$. F089 applies to $r_k,x_k$, including coincidences and half-plane boundary. With $A_r(\mu)=\prod|1+\mu(x_k-1)|^{r_k}$, $A_s=\prod|1+\mu(x_k-1)|^{s_k}$, compactness gives $A_s=A_r^\Lambda$ and $\sup A_s=(\sup A_r)^\Lambda$. F089 and $H\ge1$ give $\sup A_s\ge H(\bar x)^\Lambda\ge H(\bar x)$. Parametrize $\mu=(1-w)/2$ with $w\in\mathbb T$; then $1+\mu(x_k-1)=(b_k-w)/(b_k-1)$, and radial limits give $|F(w\zeta)|/|F(\zeta)|=A_s(\mu)$, including the case $w\zeta$ is a boundary root where both sides are zero. Hence $\|f\|_{\mathbb T}/|F(\zeta)|=\sup A_s\ge H(\bar x)$. F068 gives $\zeta D/F=S(1-\bar x)/2$, and then $\Gamma/F=S(1+\bar x)/2$. So $|D|+|\Gamma|=S|F|H(\bar x)\le S\|f\|_{\mathbb T}$.

At a derivative-norm maximizer, $M'=\|f'\|_{\mathbb T}>0$. Non-root case: the preceding paragraph plus F075 gives $2M'\le|D|+|\Gamma|\le SM$, with strict first inequality if exterior. Root case: if the total boundary exponent exceeds $1$, F081 gives $D=0$, impossible for a positive maximizer; if it equals $1$, F081 gives $|D|=|\Gamma|$ and $|D|+|\Gamma|\le SM$, strictly if exterior. Thus upper bound always, strict if exterior.

If all roots are on $\mathbb T$, choose $\eta_0$ maximizing $|F|$. F065 gives $M>0$ and $F=0$ at roots, so $\eta_0$ is non-root. Then $\|f\|/|F(\eta_0)|=1$. The displayed F089 argument gives $1\ge H(\bar x)$; triangle gives $H\ge1$. Thus $|D|+|\Gamma|=SM$, and F075 equality at this non-root point gives $|D|=|\Gamma|=SM/2$. Hence $\|f'\|\ge SM/2$, while the upper bound gives $\le$, so equality.

Active-only dependency suggestion if independently checked: $27e55a11f8532ea3$, $66a4f567e7bd327b$, $27193bbd3a86dadf$, $465c8b4fd95fb222$, $b56645a12a2072d1$, $b82d5a55691821bd$. F077's printed proof is the template for the first paragraph, but the statement required here is stronger because F089 removes the extra non-common-scale condition.
<!-- hyra:end-body -->
