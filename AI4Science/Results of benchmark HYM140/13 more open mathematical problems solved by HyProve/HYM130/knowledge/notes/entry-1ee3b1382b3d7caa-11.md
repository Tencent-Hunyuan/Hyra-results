# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-1ee3b1382b3d7caa)

<!-- hyra:body -->
Verification/repair trail: V058 rejected the first directional-gauge draft for only Tonelli-a.e. rather than pointwise $Z_\theta<∞$ and an undefined C009 conclusion. Pointwise finiteness uses even convexity: if $H(t)=W(t\theta)$ is flat on $[0,∞)$, then for $p_T=(1-\lambda/T)z+\lambda\theta$ convexity gives $W(p_T)\le(1-\lambda/T)W(z)+(\lambda/T)W(0)$; $p_T\to z+\lambda\theta$. Applying the same inequality in direction $-\theta$ from $z+\lambda\theta$ gives the reverse, so $W$ is constant on every affine line parallel to $\theta$, contradicting finite mass; otherwise a secant bound gives exponential ray decay. V064 rejected the same convexity step because the factor $(1-\lambda/T)$ on $z$ was missing; V065 accepted the corrected proof.

F043 proof: for radial $W=w(r)$, set $a=r^{d-1}e^{-w(r)}$, $q=T/G$, $B=w'-(d-1)/r$. Then $F=q^{-2}$ has $F''$ proportional to $-Bq+3a/G$. If $B>0$, monotonicity of $w'$ gives $a(s)\le a(r)e^{-B(s-r)}$, hence $Bq\le a/G$. Thus $F$ is convex and increasing in $r$, and composition with the Euclidean norm is convex.

F044 proof: for radial blocks F039 identifies directional and radial gauges, gives independent Pareto variables $\Phi_j=q_j(|Y_j|)^{-2}$, and F043 gives convexity. For $Z_j=d_j^2\Phi_j$ and $L=9n^2/(1-c)^2$, $\mathbb P(Z_j>t)=d_j/\sqrt t$ for $t\ge d_j^2$; truncation at $L$, Markov, and a union bound give $\mathbb P(\sum Z_j>L)\le3n/\sqrt L=1-c$. Blockwise F039 and F016 give $\|\nabla W_j\|\le12d_j+4d_j\Phi_j^{1/2}$, and Minkowski gives the order-$n$ Euclidean bound.

C014/C015 distinction: convexity of all sublevel sets is quasiconvexity, not function convexity; example $\sqrt{\|x\|}$ has convex radial sublevels but is not convex. The one-block upper needs only C015. C014 would additionally give direct convex gauges and block C009 bookkeeping.
<!-- hyra:end-body -->
