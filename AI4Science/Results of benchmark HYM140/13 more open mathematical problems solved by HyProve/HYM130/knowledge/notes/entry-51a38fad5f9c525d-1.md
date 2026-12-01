# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-51a38fad5f9c525d)

<!-- hyra:body -->
Motivation and tests.

1. Necessary parameter scales. For the Gaussian, $K_p$ is a Euclidean ball with radius $R_p$ satisfying $R_p^2/p\to1/e$. Fixed or bounded $p$ gives exponentially small Gaussian mass, while $p=\alpha n$ gives mass tending to one whenever $\alpha>e$. Thus $p=\alpha n$ with large $\alpha(c)$ is a natural scaling. F008 shows the proposed shrink controls the radial derivative correctly: for $\gamma_n=1-\beta/p$, $\gamma_n^{-p}\to e^\beta$, hence

$$
\langle\nabla V(x),x\rangle\le p-1+\frac{p}{\gamma_n^{-p}-1}=O_{c}(n)
\quad(x\in\gamma_nK_p).
$$

2. Why the shrink must depend on n. F012 constructs smooth almost-cube product measures with boundary slope $L_n\gg p_n$ for any prescribed sequence $p_n$, giving $K_{p_n}\subset(1+\varepsilon)[-1,1]^n$. Hence every fixed $\gamma<1$ loses mass $\le[\gamma(1+\varepsilon)]^n\to0$. The proposed $\gamma_n=1-\beta/(\alpha n)$ avoids this: for an isotropic cube its mass is $(1-\beta/(\alpha n))^n\to e^{-\beta/\alpha}$, so choosing $\alpha$ large relative to $\beta$ and $|\log c|$ keeps mass at least $c$.

3. What is missing. Two independent lemmas are needed. First, a uniform mass theorem for $K_{\alpha n}$ itself: $\mu(K_{\alpha n})\ge c_0(\alpha)\to1$ as $\alpha\to\infty$. If this holds, then for any symmetric star body and even log-concave $\mu$, $\mu(\gamma K)\ge\gamma^n\mu(K)$ because along each ray the density is larger closer to the origin; thus $\gamma_n^n\mu(K_{\alpha n})$ can be made $\ge c$. Second, a full Euclidean gradient bound on $\gamma_nK_p$. F008 gives only radial control. The naive finite-difference argument using a fixed Euclidean ball inside $K_p$ and the potential-value bound gives $O(p/(1-\gamma_n))=O(n^2)$, so a sharper structural argument is required if the conjecture is true.

4. Concrete tests before attempting a proof. Check smooth separable measures with nonconvex score sublevels; product core-tail measures with transition width $O(1/n)$ and all tail-load regimes $o(1)\le\lambda_n\le\omega(1)$; Gaussian and cube; and possible coupled valley examples where the score is almost orthogonal to $x$. A counterexample with $\mu(\gamma_nK_{\alpha n})<c$, or with $\gamma_nK_{\alpha n}$ containing a point of score $\gg n$, would rule out this last Ball-body branch. Conversely, proving the mass lemma plus a full-gradient inequality would solve the upper half.

This conjecture is a route target, not a verified premise.
<!-- hyra:end-body -->
