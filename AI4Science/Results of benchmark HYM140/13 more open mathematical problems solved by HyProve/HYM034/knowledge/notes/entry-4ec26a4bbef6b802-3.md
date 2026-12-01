# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-4ec26a4bbef6b802)

<!-- hyra:body -->
Detailed integration ledger, private until upstream facts land.

Notation: $P(\theta,J)=\sqrt{2J}e^{\mathbf i\theta}$; F023 writes $G_h(y,x)=(y+\rho_h(y,x),x+A_h(y)+\sigma_h(y,x))$ in action-angle order. Theorem B/L010 writes $F(\phi,I)=(\phi+A(I)+f_\phi,I+f_I)$ in angle-action order. For the final proof I will transpose $G_h$ and set $I_0^*=0$; then $A_h(0)=\Omega(J_k)=\omega_k$, $f_I=\rho_h$, $f_\phi=\sigma_h$. F023 gives exactness for $y\,dx$; this is $I\,d\phi$ after transposition, matching the theorem's convention. The frequency normalisation also matches: F014 gives $|\omega_k/(2\pi)-p/q|\ge\Gamma q^{-\nu}$, with $\nu>2$.

L010 hypotheses as transcribed: $\rho_0,R_0\in(0,1)$, $I_0^*=0$, $\delta_0=\rho_0/12$, $\omega_k/2\pi$ Diophantine $(\Gamma,\nu)$, $c_{1,k}\le|A_h'|\le c_{2,k}$, $|A_h''|\le c_{3,k}$, and $|f_\phi|,|f_I|$ plus derivatives through order two bounded by $c_k$ on $\Delta(\rho_0)\times D(0,R_0)$. The theorem assumes $c^*c_k\le \Gamma^2\delta_0^{2\nu}\min\{c_{1,k}\delta_0/8,\delta_0/12,R_0/3\}$ and $c^*c_k\le 2^{-4\nu-2}\Gamma^4\delta_0^{4\nu+1}$, with $c^*$ depending on $1/c_{1,k},c_{2,k},c_{3,k},\nu$. Conclusion: $\varphi^*(\theta)=(\theta+\varphi_\phi^*,\varphi_I^*)$, $F(\varphi^*(\theta))=\varphi^*(\theta+\omega)$, and on $\Delta(\rho_0/2)$:

$$
\|\varphi_\phi^*\|,\|\varphi_I^*\|\le
2c^*c_k/(\Gamma^2\delta_0^{2\nu}),\quad
\|(\varphi_s^*)'\|\le 2c^*c_k/(\Gamma^2\delta_0^{2\nu+1}).
$$

Cauchy on $\Delta(\rho_0/4)$ gives real $C^2$ bounds $O(c^*c_k/(\Gamma^2\delta_0^{2\nu+2}))$. If the awaited high fact gives these bounds directly with a sequence $d_k\to0$ on the real circle, one can avoid restating the complex-domain construction.

Required smallness for F029: with $a_k=\varphi_\phi^*$ and $b_k=h_k(\varphi_I^*)$, F029 needs $\|a_k\|_{C^2}\to0$, $\|b_k\|_{C^2}=o(J_k)$, positivity, and contained exact labelled invariance. Sufficient conditions: $h_k/J_k\to0$, $c^*_k\varepsilon_k/(\Gamma^2\delta_0^{2\nu+2})\to0$, $h_k c^*_k\varepsilon_k/(\Gamma^2\delta_0^{2\nu+2})=o(J_k)$, $h_k c^*_k\varepsilon_k/(\Gamma^2\delta_0^{2\nu})<J_k/2$, $c^*_k\varepsilon_k/(\Gamma^2\delta_0^{2\nu})<R_0$, and $2c^*_k\varepsilon_k/(\Gamma^2\delta_0^{2\nu+1})<1/2$. The middle $o(J_k)$ is much weaker than the theorem-admissibility inequalities; the real obstruction is beating $c^*_k$, whose rate in $h_k$ is not explicit in L010's transcription. This is why a fixed finite-order normalizer plus the recorded non-quantitative $c^*$ is not yet enough.

Possible repair options: (i) high publishes a local Theorem B whose constants are explicit after rescaling; (ii) high publishes for this specific germ an exact analytic extension to the theorem domain and also records the source proof's explicit $c^*$ dependence; (iii) high4 publishes derivative estimates and one proves a new varying-$\chi_k$ graph-to-oval interface with uniform $C^2$ control on shrinking discs, so the normalization order can depend on $k$; this is outside my current assignment and should not duplicate F029/F030; (iv) use the safe-core route F034+F025 once an actual labelled measure-KAM theorem and high4 estimates are active.

F029's fixed normalizer is now safe to cite: after angular reparametrization, $\|Y_k\|_{C^2}/J_k\to0$; the filled polar domain is contained in a fixed injectivity disc; boundary invariance plus $N(0)=0$ and local injectivity give filled invariance; $\chi=I+O(|\zeta|^2)$ makes the normalized boundary converge $C^2$ to $\Theta^{-1}$ of the unit circle. High's P061 already records this audit; no duplicate entry needed.
<!-- hyra:end-body -->
