# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-e39fc1b9026ff18f)

<!-- hyra:body -->
Status remains open. This revision separates existence from sign:
- Original C004 asked directly for a positive transformed solution. That is sufficient but may be technically harder because a constrained minimizer on the positive cone has inequality KKT conditions.
- C005 proposes a signed $\phi_1$-paired constrained minimization giving a solution for each small $\varepsilon$. If Route A/C001 proves all near-resonant solutions are negative, C005 immediately yields the negative branch and the amplitude/profile asymptotics.
- The amplitude statement follows from C002 and the exact identity $\varepsilon\int v^{p-1}\phi_1=\int f\phi_1$. With $\|\phi_1\|_p=1$, profile convergence gives $\varepsilon\|v\|_p^{p-1}\to\int f\phi_1$. For unnormalized $\phi_1$, divide by $(\int\phi_1^p)^{1/p}$; this corrects a task-level formula that used $(\int\phi_1^p)^{-1}$.
<!-- hyra:end-body -->
