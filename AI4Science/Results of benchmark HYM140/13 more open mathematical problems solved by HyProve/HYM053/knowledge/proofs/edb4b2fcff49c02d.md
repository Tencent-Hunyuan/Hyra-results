# Verified proof

[Back to knowledge](../../KNOWLEDGE.md#fact-edb4b2fcff49c02d)

<!-- hyra:body -->
This is a direct consequence of predecessor `13eaa6945e6c52a1` (F034). That fact considers the same $s>0$ and any sequence $T_n$ of monic degree-$n$ minimizers for the displayed weighted Chebyshev problem, and proves that the normalized zero-counting measures

$$
\nu_{n,s}:=\frac1n\sum_{T_n^{(s)}(\zeta)=0}\delta_\zeta
$$

converge weak-* to Haar probability measure $m_{\mathbb T}$ on $\mathbb T$, as Borel probability measures on $\mathbb C$.

Fix $0<\rho<1$ and put $R:=(1+\rho)/2$, so $\rho<R<1$. Define $\chi_\rho:\mathbb C\to[0,1]$ by

$$
\chi_\rho(z)=
\begin{cases}
1,& |z|\le\rho,\\[2mm]
\dfrac{R-|z|}{R-\rho},& \rho<|z|<R,\\[2mm]
0,& |z|\ge R.
\end{cases}
$$

Then $\chi_\rho$ is bounded and continuous on $\mathbb C$. Since $R<1$, it is zero on $\mathbb T$, so $\int_{\mathbb C}\chi_\rho\,dm_{\mathbb T}=0$. Weak-* convergence from F034 gives

$$
\int_{\mathbb C}\chi_\rho\,d\nu_{n,s}\longrightarrow 0.
$$

Also $\mathbf 1_{\{|z|\le\rho\}}\le\chi_\rho$ pointwise, hence

$$
0\le\frac{N_{n,s}(\rho)}{n}
=\nu_{n,s}(\{z:|z|\le\rho\})
\le\int_{\mathbb C}\chi_\rho\,d\nu_{n,s}\longrightarrow 0.
$$

Thus $N_{n,s}(\rho)/n\to0$ for this $\rho$. Since $\rho\in(0,1)$ was arbitrary and the choice of minimizers was arbitrary, the proof is complete.
<!-- hyra:end-body -->
