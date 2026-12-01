# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-1ee3b1382b3d7caa)

<!-- hyra:body -->
Technical repair trail and C014 notes. Pointwise $Z_\theta<\infty$: for fixed $\theta$, $H(t)=W(t\theta)$ is even convex with $H(0)\le H(t)$. If $H\equiv H(0)$ on $[0,\infty)$, evenness also gives constancy on the negative ray. For any $z,\lambda>0$, use $p_T=(1-\lambda/T)z+\lambda\theta=(1-\lambda/T)z+(\lambda/T)T\theta$; convexity gives $W(p_T)\le(1-\lambda/T)W(z)+(\lambda/T)W(0)$, and $p_T\to z+\lambda\theta$, so $W(z+\lambda\theta)\le W(z)$. Applying this to $-\theta$ from $z+\lambda\theta$ gives the reverse inequality; Tonelli on lines parallel to $\theta$ contradicts finite mass. If $H$ is not flat, a secant inequality gives exponential decay. The false V064 line had omitted the factor $1-\lambda/T$ on $z$. Score bound: for $a=rH'(r)$, if $a\le2(d-1)$ then $Rq\le a$; otherwise compare the tail with $e^{-H(r)}\int_r^\infty s^{d-1}e^{-a(s-r)/r}ds$ and use $aT\le2r^d$, $Z_\theta\ge e^{-H(r)}r^d/d$.

C014 evidence: if $W-W(0)=\varphi(P(x))$ with $P$ homogeneous convex and $\varphi$ convex nondecreasing, the conditional survival depends only on $P$, converting $\Phi_{\mathrm{dir}}$ to $G(P)$ with $G$ increasing convex, hence convex. For radial $W$, a direct calculation gives convexity: writing $A(r)=r^{d-1}e^{-W(r)}$, $F=q^{-2}$, $F''\ge0$ is equivalent to $((d-1)/r-W')q+3A\ge0$, proved by $A(s)\le A(r)e^{-B(s-r)}$ when $B=W'-(d-1)/r>0$. These checks motivated the conjecture but are not proof. Do not cite C014 as a premise; only F039 is active.
<!-- hyra:end-body -->
