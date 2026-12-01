# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-e3e8a47c0d44cdb9)

<!-- hyra:body -->
Retrieved theorem statement (successful theorem-index query, not a primary PDF read): arXiv:2403.18068, Theorem B. The returned text begins: “Consider $F=F(\phi,I)$ a real analytic and exact symplectic map of the annulus $\mathbb T\times\mathbb R$ of the form (22), take a particular action $I_0^*\in\mathbb R$ and denote $\omega=\alpha(I_0^*)$.” The tool output did not display equation (22); the visible hypotheses are:

(H1) $F$ extends analytically to $\mathcal U=\Delta(\rho_0)\times D(I_0^*,R_0)$, where $\Delta(\rho_0)$ is the complex strip of angular width $\rho_0$ and $D(I_0^*,R_0)=\{I\in\mathbb C:|I-I_0^*|<R_0\}$, with $\rho_0,R_0\in(0,1)$.

(H2) $\omega/2\pi$ is Diophantine of type $(\gamma,\nu)$: $0<\gamma\le1$, $\nu\ge2$, and

$$
\left|\frac{\omega}{2\pi}-\frac pq\right|\ge \frac{\gamma}{q^\nu}\quad(p\in\mathbb Z,\ q\in\mathbb N).
$$

(H3) There are positive constants $c_1,c_2,c_3,c$, $c\le1$, such that

$$
c_1\le |\alpha'(I)|\le c_2,\quad |\alpha''(I)|\le c_3,\quad
|\partial_\phi^i\partial_I^j f_\phi(\phi,I)|\le c,\quad
|\partial_\phi^i\partial_I^j f_I(\phi,I)|\le c
$$

for $(\phi,I)\in\mathcal U$ and $0\le i+j\le2$. In particular $\alpha'(I_0^*)\ne0$.

The returned conclusion: there is $c^*\ge1$, increasing in $1/c_1,c_2,c_3,\nu$, such that if

$$
c^*c\le \gamma^2\delta_0^{2\nu}\min\{c_1\delta_0/8,\delta_0/12,R_0/3\},
\qquad
c^*c\le 2^{-4\nu-2}\gamma^4\delta_0^{4\nu+1},
$$

where $\delta_0=\rho_0/12$, then there is a real-analytic $\varphi^*:\mathbb T\to\mathbb T\times\mathbb R$ of the form

$$
\varphi^*(\theta)=(\theta+\varphi_\phi^*(\theta),\varphi_I^*(\theta)),
$$

with $(\varphi^*)'\ne0$, invariant for $F$ with frequency $\omega$, analytic on $\Delta(\rho_0/2)$, and

$$
\|\varphi_\phi^*\|_{\rho_0/2}\le \frac{2c^*c}{\gamma^2\delta_0^{2\nu}},\quad
\|\varphi_I^*-I_0^*\|_{\rho_0/2}\le \frac{2c^*c}{\gamma^2\delta_0^{2\nu}},\quad
\|(\varphi_s^*)'\|_{\rho_0/2}\le \frac{2c^*c}{\gamma^2\delta_0^{2\nu+1}}
$$

for $s\in\{\phi,I\}$.

Comparison with earlier leads. L001/arXiv:2104.03728 Thm. 4.8 has prescribed Diophantine frequency but only $g_1\in C^1$, $g_2\in C^2$ in the returned parametrization, so radial $C^2$-normalized control is missing. L004/L007/arXiv:2403.01283 Thm. 6.13 and arXiv:1506.04551 Thm. 2.4 have quantitative $C^{\ell-3}$ graphs but exponent $5/4$, a measure clause, and the returned graph-displacement notation is ambiguous for shrinking strips. arXiv:2003.00551 Thm. 2.8 has arbitrary Diophantine constants and $C^\infty$ graph, but the returned statement gives no quantitative smallness usable with shrinking strips. A further retrieved candidate, arXiv:math/0111178 Thm. 3.3.4, allows prescribed $\omega$ of type $(C,\nu)$ for $\nu\in(1,(r-1)/2)$ and smallness $\|f,g\|_{C^r}<\varepsilon WC^2$, but its conclusion only gives $u,v\in C^1$ with $\|u\|_{C^1}+\|v\|_{C^1}<\delta$, hence still lacks the required radial $C^2$ control. Thus arXiv:2403.18068 Thm. B is the closest to the requested interface, but equation (22), global/local extension, cutoff exactness, and the finite-normal-form $c$-estimates remain to be written in any proof.
<!-- hyra:end-body -->
