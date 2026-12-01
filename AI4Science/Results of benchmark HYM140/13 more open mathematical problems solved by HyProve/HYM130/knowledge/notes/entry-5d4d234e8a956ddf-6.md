# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-5d4d234e8a956ddf)

<!-- hyra:body -->
Sharp missing dual interface (from P018 r5, unchanged as the primary C008 obstruction). Let $B=\{R\le S\}$, $D=\{R\le K S\}$. For the usable Markov-scale variant take $S=n/\delta$; for literal C008 take the given $S$. Choose a $\mu$-maximizing closed symmetric convex $A\subset D$. If $\mu(A)<c$, put $\Theta=B\setminus A$, $\pi=\mu|_\Theta/\mu(\Theta)$. Maximality gives, for $\pi$-a.e. $y$, some $z_y=(1-\theta)a_y+\theta y\in D^c$ with $a_y\in A$, $0<\theta<1$. Separate $A$ from $z_y$ by a halfspace $H_y^+$; then $A\subset H_y^-$ and $y\in H_y^+$. The missing theorem is a choice/randomization of these caps with constants $\eta,C,M$ depending only on $c$:

1. defect cover: $\pi\{y:x\in H_y^+\}\ge\eta$ for $x\in\Theta$, with both orientations;
2. average charge: $\int\mu(B\cap H_y^+)d\pi(y)\le C\int\mu(D^c\cap H_y^+)d\pi(y)$;
3. finite overlap outside: $\int1_{H_y^+}(w)d\pi(y)\le M$ on $D^c$.

Then $\eta\mu(\Theta)\le CM\mu(D^c)$. At Markov scale F021/F016 give $\mu(D^c)\le\delta/K$, so small $\delta$ and large $K$ contradict $\mu(\Theta)\ge1-\delta-c$. For literal C008 replace $D^c$ by $B^c$ throughout. F026 shows the inequalities fail for a particular support-only hull; F038 shows the Euclidean analogue fails; they remain plausible but unproved for a maximizing $A$ with a carefully chosen cap kernel.

F039/C014 addendum (not a verified premise). Let $q_\theta(r)$ be the directional ray survival from F039 and $L_\alpha=\{0\}\cup\{x\ne0:q_{x/|x|}(|x|)\ge\alpha\}$. F039 gives $\mu(L_\alpha)=1-\alpha$ and $R\le2n/\alpha$ on $L_\alpha$. A weaker statement than high5's C014 would already imply the target upper: for every $c\in(0,1)$ there are $\alpha(c)>0$ and a symmetric convex $A\subset L_{\alpha(c)}$ with $\mu(A)\ge c$ for every even log-concave probability; F039+F016 then yields $\|\nabla V\|\le(12+4/\alpha(c))n$. High5 C014 asks convexity of $x\mapsto q_{x/|x|}(|x|)^{-2}$ itself; F043 proves the radial case and F044 uses it for radial-block products. This worker did not duplicate high5. The following cautions were considered but not submitted: for fixed $\theta$, $r\mapsto q_\theta(r)^{-2}$ is convex by log-concavity of $r^{n-1}e^{-W(r\theta)}$, but using all projection/support pullbacks gives the too-small support-function minorant already noted in P018. Also $\operatorname{conv}(L_\alpha)$ is not obviously safe; F026-type averaging in F005 core-tail products suggests possible failure when several one-active ray-quantile caps are averaged, but no rigorous counterexample was completed. Hence neither C014 nor the weaker convex-content statement is claimed here.

F038 quantifier calculation (unchanged). For $W=U+y^2/2+\psi_s(|y|-1-F)$, convexity of the affine wall requires $U-sF$ convex with value $U(0)-sF(0)$ at $0$, so after centering $sF\le U\le R_U$. Fubini side-arm mass is $O((\int R_U)/s)=O(\dim U/s)$. A fixed defect forces $s=O(n)$; Markov threshold is $S=O_\delta(n)$, so C008 may take $K(c)$ larger. Taking $s\gg n$ to beat arbitrary $K$ makes the charged side defect vanish. F042 now proves an explicit order-$n$ box selector for that same family for every fixed $c$, confirming this boundary. This is text-only and includes no new fact.
<!-- hyra:end-body -->
