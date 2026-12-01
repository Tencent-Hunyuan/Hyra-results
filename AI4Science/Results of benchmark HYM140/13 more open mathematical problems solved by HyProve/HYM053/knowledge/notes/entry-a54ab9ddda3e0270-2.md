# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-a54ab9ddda3e0270)

<!-- hyra:body -->
This is the exact radial criterion C004. It is necessary: if $\nu_{n,s}\to m_{\mathbb T}$, then for each closed disk $\{|z|\le\rho\}$ with $\rho<1$, whose boundary has Haar measure zero, Portmanteau gives $\nu_{n,s}(\{|z|\le\rho\})\to0$. It is now sufficient through active F018 (`f69bee2c67bf0ffe`), whose hypothesis uses open disks; the displayed closed-disk condition implies F018's open-disk condition by taking any $\rho'$ with $\rho<\rho'<1$.

Relation to other routes: F006 product control plus F014 would imply C004, but product is stronger than necessary because $o(n)$ extremely tiny roots can preserve Haar convergence while breaking product. F015/F008/F013/F016 concern the stronger product/decrement/asymptotic routes.

F003 warns that degree-full near-minimizers satisfy norm and coefficient convergence while violating this fixed-disk condition. Thus any proof must use exact minimality, not merely $M_n\to1$ and coefficientwise convergence. F017 (`2da73c87fc8e84ba`) gives the active-set identity $P_n=G_n+wG_n^{\mathrm r}$, $|E_n|=n+1$, and strict interior location of zeros; it is a promising tool for proving or disproving C004.
<!-- hyra:end-body -->
