# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-f97cb84edea325af)

<!-- hyra:body -->
Details and exact statements behind the updated R-G handoff.

Trace and time regularity. From $b u\in L^2_tL^1_x$, dual Sobolev $L^1\hookrightarrow H^{-2}$ gives $u_t\in L^2_tH^{-3}$. The scalar fundamental theorem on a countable norming family gives a $C_tH^{-3}$ representative. Since the a.e. values are bounded in $L^2$, every $H^{-3}$-limit of such values belongs to $L^2$, with norm bounded by the essential supremum. This yields weak continuity in $L^2$. Thus a duality argument may use $u_0=\bar u(0)$ as a weak $L^2$ trace, but strong continuity at $0$ is not known.

Heat transposition. For $\bar u$ and $u_0$ as above, F009 states

$$
\bar u(t)=e^{t\Delta}u_0-\int_0^t e^{(t-s)\Delta}\operatorname{div}(b\bar u)(s)\,ds
$$

in $H^{-3}$. The integral is Bochner in $H^{-3}$. This formula is legitimate for every critical-endpoint solution. It compares with a heat solution, not with the drift variational solution; the rough term remains on the forcing side.

Parabolic competitor. F013 constructs, by smooth divergence-free $b_n\to b$ and finite Fourier Galerkin ODEs, a solution $v\in L^\infty_tL^2_x\cap L^2_tH^1_x$ with the same weak $L^2$ trace $u_0$. The Galerkin energy identity is independent of $b_n$:

$$
\|v_n(t)\|_2^2+2\int_0^t\|\nabla v_n\|_2^2ds=\|P_nu_0\|_2^2.
$$

A diagonal compactness argument gives strong $L^2_{t,x}$ convergence, hence strong $L^1$ convergence of $v_nb_n$, and the limit solves the rough equation. F001 identifies its weak trace. The competitor need not be unique and is not claimed to be the Lions variational solution at the endpoint.

Zero-trace reduction for the time-dependent question. Let $P$ be: there exist $T,b,u$ as in the problem with $u\notin L^2_tH^1_x$. Let $Z$ be: there exist such $T,b,w$ with the additional property that the F001 weak initial trace is $0$, and $w\notin L^2_tH^1_x$. Clearly $Z\Rightarrow P$. Conversely, assume $P$ with witness $u$. By F001 choose $u_0=\bar u(0)$. By F013 choose a parabolic $v$ with the same $b,T,u_0$. Then $w=\bar u-v$ lies in $L^\infty_tL^2_x$, has zero weak initial trace, and solves $w_t+\operatorname{div}(wb)=\Delta w$. Since $v\in L^2_tH^1_x$, if $w$ were in $L^2_tH^1_x$ then $u=w+v$ would be parabolic, contradicting $P$. Thus $w$ witnesses $Z$. Therefore $P$ and $Z$ are equivalent. For an autonomous witness $u$, the same argument with autonomous mollifications $b_n$ gives a time-dependent zero-trace witness for the same autonomous $b$, but not necessarily an autonomous one.

Volterra formulation. For zero trace, F009 gives

$$
w(t)=-\int_0^t e^{(t-s)\Delta}\operatorname{div}(bw)(s)\,ds.
$$

The endpoint obstruction is exact: $bw\in L^2_tL^1_x$, while $\nabla e^{\tau\Delta}:L^1_x\to L^2_x$ has norm of order $\tau^{-1}$, nonintegrable in time. If one assumes $bw\in L^2_{t,x}$, F006 gives $w\in L^2_tH^1_x$, and with zero trace the difference argument in F006 actually forces $w=0$. Thus any nonzero zero-trace critical solution must simultaneously exploit the $L^1$-endpoint failure and resist the pure-heat weak-trace uniqueness.

Adjoint admissibility. Testing a rough primal solution against a backward adjoint $\phi$ requires $\int u(-\phi_t-\Delta\phi)-\int ub\cdot\nabla\phi$ to be meaningful and the adjoint equation to cancel terms. Since $ub\in L^2_tL^1_x$, $\nabla\phi\in L^2_tL^\infty_x$ suffices; $\phi_t,\Delta\phi\in L^1_tL^2_x$ plus weak traces suffice for the other terms. Dense terminal data with such adjoints would imply uniqueness by testing at arbitrary final times. There is no verified theorem supplying these bounds for $b\in L^2_tL^2_x$. Failure of adjoint uniqueness alone does not yet construct a primal witness.

Relevance of sibling facts. F003 excludes interior spatially bounded drifts, including smooth temporal pulses. F006 excludes product $L^2$. F011 closes shear drifts with critical transverse profiles. F012 shows autonomous time averages solve forced stationary equations but does not yet settle autonomous nonparabolicity. F002/F010 handle smooth/punctured interface and flux conditions. These facts narrow construction considerably; R-G now supplies the comparison/existence side and the precise missing uniqueness statement.
<!-- hyra:end-body -->
