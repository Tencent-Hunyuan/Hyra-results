# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-36f7ec8a0ccddf9d)

<!-- hyra:body -->
Proof mechanisms. For the linear block reduce $r=\sigma\chi,y=\tau\psi$. The lower bound follows because $(y+\epsilon)e^{-t}$ is nonincreasing. The upper uses $BQ^2-Q-\delta/\epsilon=0$: start at $y=K\epsilon$, apply $a_s=0,a_u=1$ for time $\log Q$, reaching $r=y=\epsilon(BQ-1)$, then apply $a_s=-1,a_u=0$ for the same time, reaching $r=K\epsilon,y=\delta$.

For the cellular block the same construction is made exact after replacing the linear invariant by $J=\sin r\sin y+\epsilon r$ during the first phase. The first time $T$ at which phase A reaches $r=y$ is followed by the time-reverse with coordinates swapped, which is the phase $a_s=-1,a_u=0$; hence the second phase also lasts $T$ and reaches the symmetric port. The crossing value $a$ solves $\sin^2 a+\epsilon a=\sin\delta\sin(K\epsilon)+\epsilon\delta$, while the linear crossing solves $a_L^2+\epsilon a_L=\epsilon\delta B$. Taylor comparison gives $a/a_L=1+O_K(\delta^2)$. The logarithmic derivative comparison $d\log r/dt=-1+O(r^2+y^2)$ and $y\le r$ before crossing give $T=\log(\delta/a)+O(\delta^2)$, hence the stated $O_K(\delta^2+\sqrt{\epsilon/\delta})$.

Why full-side ports fail. In the canonical linear system, start at $r=\delta,y=\delta/2$ with zero control. Then $r(t)=\delta e^{-t}$, $y(t)=(\delta/2)e^t$, and at $t=\log2$, $r=\delta/2,y=\delta$. The same qualitative warning holds for the nonlinear local block for small $\delta$. This shows that a port width of order $\delta$ is too wide for a local lower-bound interface.

Interpretation of remainders. F003 is a two-parameter local expansion: $\delta\downarrow0$ controls the difference between the cellular and linear vector fields, and $\epsilon/\delta\to0$ controls the two-phase-vs-optimal port uncertainty. It answers the local question asked in P008: the local terms are $O(\delta^2)$ and $O_K(\sqrt{\epsilon/\delta})$. It does not by itself prove the original target. After adding both adjacent separatrix pieces, the $-\log\delta$ bookkeeping prevents choosing $\delta$ as a negative power of $A$; after fixing $\delta$, the bounded $O(\delta^2)$ term in F003 must be resolved to a genuine $c(\delta)$ to get the power denominator rate in F001. Global lower-bound localization to $K\epsilon$-wide ports is also still required.
<!-- hyra:end-body -->
