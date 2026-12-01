# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-58bc0dd356fcb97a)

<!-- hyra:body -->
## Direct-route line check (not a fact)

The proposed predecessor closure is F001, F004, F006, F009, F038 and F043 only. F043 has sole predecessor F038, and F038's predecessor list avoids F010. The old F034 proof is used only as a library of algebra, not as a premise.

For fixed $s>0,n\ge1$, F038 gives unique real exact-degree $G_n$, $G_n(0)=1$, active set $E_n$ of $n+1$ points excluding $1$, $P_n=G_n+wG_n^r=\prod_{\alpha\in E_n}(w-\alpha)$, no zeros of $G_n$ in $|\!w\!|\le1$, and original zeros $0<|\!z\!|<1$. Thus $a_n=[w^n]G_n$ is nonzero. With F001, $a_n=p_n(0)$; since $p_n$ is monic with all zero moduli strictly between 0 and 1, $|a_n|<1$.

F043 gives $U_n=(1-w)G_n'-sG_n$ of exact degree $n$, self-reciprocal, with simple zeros $\beta_j$ interlacing the active points on all arcs except the one containing $1$. The leading coefficient is $u_n=-(s+n)a_n$. Evaluating the factorizations at $w=1$ gives

$$
|P_n(1)|=\prod_{j=0}^n|1-\alpha_j|=|G_n(1)+G_n^r(1)|=2|G_n(1)|,
$$

and

$$
|U_n(1)|=(s+n)|a_n|\prod_{j=0}^{n-1}|1-\beta_j|=s|G_n(1)|.
$$

No sign of $a_n$ is needed.

Ordering as above and letting $k=\max\{j:\theta_j\le\pi\}$, conjugation invariance gives $0\le k\le n-1$. The map $t\mapsto|1-e^{it}|=2\sin(t/2)$ increases on $[0,\pi]$ and decreases on $[\pi,2\pi]$. For $j<k$ one has $t_j<\theta_{j+1}\le\pi$, hence $|1-\beta_j|\le|1-\alpha_{j+1}|$; $|1-\beta_k|\le2$; for $j>k$ one has $\theta_j\ge\theta_{k+1}>\pi$ and $t_j>\theta_j$, hence $|1-\beta_j|\le|1-\alpha_j|$. Multiplying yields the endpoint-surviving inequality.

For the active-distance lower bound, $F_n=\phi G_n$ is bounded by $M_n$ in the closed disk, so its Taylor coefficients are bounded by $M_n$. The positive coefficient convolution with $(1-w)^{-s}=\sum c_\ell w^\ell$ yields $|[w^r]G_n|\le M_n\sum_{\ell=0}^r c_\ell=M_n\binom{s+r}{r}$, hence $|G_n(w)|\le M_nS_n$ with $S_n=\binom{s+n+1}{n}$. At an active $\alpha$, $M_n=|1-\alpha|^s|G_n(\alpha)|$, so $1\le|1-\alpha|^sS_n$. Since $S_n$ has logarithmic growth $O_s(\log n)$, $|a_n|\ge C_sn^{-A_s}$ and $0<|a_n|<1$ imply $\frac1n\log|a_n|\to0$. This supplies F006's no-origin special case and completes the direct target proof.

Operational note: direct hyprover MCP calls in this session initially failed with `permission_denied` because optional `project` was explicitly sent as JSON null, exactly as E007 warned. Reissuing with optional fields omitted worked. No project configuration or deadline setting was modified.
<!-- hyra:end-body -->
