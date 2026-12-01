# Intuition — explanatory, not an additional fact

[Back to knowledge](../../KNOWLEDGE.md#fact-c4d1556afc8fc83d)

<!-- hyra:body -->
The proof adapts F078's passive-lip section argument. The correction to a Euclidean lower is not a Hessian lower bound: the individual walls $Y_i$ are not convex, only $F_i=|x|^2/2+Y_i$ is convex, and whitening multiplies an active gradient by the covariance eigenvalue $\sigma$. The needed lower bound $\sigma\ge\sigma_0$ follows because a positive fraction of the Gaussian core event $G$ keeps a fixed active coordinate in $[1/2,1]$ while another active coordinate is the unique passive-lip maximizer; on $G$, the auxiliary measure dominates the Gaussian measure. Thus the same section midpoints have Euclidean score $\gtrsim s_n$, and the parameters can be chosen in every large dimension with $s_n/n=\sqrt{\log n}/20\to\infty$.
<!-- hyra:end-body -->
