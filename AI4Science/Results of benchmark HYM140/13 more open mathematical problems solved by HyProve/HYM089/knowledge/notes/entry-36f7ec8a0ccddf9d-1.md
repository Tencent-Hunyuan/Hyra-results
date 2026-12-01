# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-36f7ec8a0ccddf9d)

<!-- hyra:body -->
Port proof schema. Reduce $r=\sigma\chi$, $y=\tau\psi$. Lower: $(y+\epsilon)e^{-t}$ is nonincreasing because $a_u\le1$, so $T\ge\log((\delta+\epsilon)/((K+1)\epsilon))$. Upper: start at $y_0=K\epsilon$. Let $B=K+1$, $\alpha=\delta/\epsilon$, and $Q>1$ solve $BQ^2-Q-\alpha=0$. Apply $a_s=0,a_u=1$ for time $\log Q$; then $r=y=\epsilon(BQ-1)$. Apply $a_s=-1,a_u=0$ for the same time; then $r=K\epsilon$, $y=\delta$. The path remains in the quadrant square.

Why full-side ports fail. For the canonical system, start from $r=\delta,y=\delta/2$ with zero control. Then $r(t)=\delta e^{-t}$, $y(t)=(\delta/2)e^t$, and at $t=\log2$ one has $r=\delta/2,y=\delta$. Thus if transverse coordinates up to $c\delta$ are allowed, the local minimum time is at most $O(1)$. This shows the necessity of a proved $O(\epsilon)$ (or otherwise quantified) transversality bound; otherwise a 'saddle transition' can be bypassed through the corner.

Sharpness hierarchy to distinguish in reports. At the level of the linear local block and fixed $K\ge0$, the discrepancy between lower and upper bounds is $O_K(\sqrt{\epsilon/\delta})$; for $K=0$ this is the exact point-to-point port. If the input is exactly on the stable separatrix but the output is allowed any fixed positive $K\epsilon$ width, a simpler one-control construction using $a_u=1,a_s=0$ gives an $O(\epsilon/\delta)$ upper/lower pair, but the symmetric $K,K$ ports needed for repeated composition are the ones recorded in F002. The repeated-composition constant shift is therefore $-\log(K+1)$.

Matching algebra. On a separatrix $x'=\sin x$ after orientation, $L_\delta=\int_\delta^{\pi-\delta}dx/\sin x=\log\tan((\pi-\delta)/2)-\log\tan(\delta/2)=-2\log\tan(\delta/2)$. Hence $L_\delta+\Theta$ has the expression displayed in the body. This formula is for a fixed-port decomposition, not a verified asymptotic of $\overline H$. In particular, the $-2\log\delta$ in the denominator prediction must not be silently sent to zero; a global localisation lemma or fixed-$\delta$ nonlinear comparison is needed before F001 can be applied to the truth.
<!-- hyra:end-body -->
