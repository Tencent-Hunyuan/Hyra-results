# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-fbbab7d978210abc)

<!-- hyra:body -->
**F006 parameter check for F041.** In F006's proof put $\lambda_0=\log(4/c)$. The one-dimensional unscaled factor has $a\in(1,2)$, $s=(n/\lambda_0-1)/a$, $h=n^{-2}$, $\Delta=h/(\alpha s)$, and variance-scaling factor $\sigma$. For all large $n$, $s\le n/\lambda_0$ and $s\ge n/(4\lambda_0)$; $K_h=e^{-h}+(h/\alpha)A_h\le2$; and total tail $Q=K_h/(as+K_h)\le4\lambda_0/n$. Also $\Delta\le4\lambda_0/(\alpha n^3)$. F006 already proves $\sigma^2\ge1/12$. A crude upper bound follows from $Z_+\ge a\ge1$, $a<2$, $\Delta\le1$, $1/s\le1$: $M_+\le \int_0^a x^2dx+\int_a^{a+\Delta}(a+\Delta)^2dx+\int_0^\infty(a+\Delta+u)^2e^{-su}du\le 8/3+9+9+6+2<29$, so $\sigma^2\le29$. After replacing the factor by its law $Y/\sigma$, F041's parameters are $a'=a/\sigma\le4\sqrt3$, $\Delta'=\Delta/\sigma\le\sqrt{12}$ for large $n$, $h'=h\le1$, $S'=\sigma s\le\sqrt{29}\,n/\lambda_0$, and the same tail $q'=Q\le4\lambda_0/n$. Thus F041 applies with constants depending only on $c$.

**Other calibrations.** For Gaussian measure, choose $c'=(1+c)/2$, $R=\sqrt{n/(1-c')}$, $t=1/2$. Markov gives $\gamma(B_R)\ge c'$, and $W(x)=|x|^2/2$ gives $s=R^2/(2t^2)=2n/(1-c')$; hence $s\le K n(1-t)/t$ with $K=2/(1-c')$. For any radial $\mu$, F030 gives a ball $B_r$ with $\mu(B_r)\ge(1+c)/2$ and $R_\mu\le2n/(1-c)$ on it. Choose a large radius $R_0>r$, put $s=W(R_0)$, and let $r_s$ be the radius of $C_s$; then $t=r/r_s<1$ and $tC_s=B_r$, so the actual homothetic selector has $R_\mu\le2n/(1-c)$ and, by F016, $\|\nabla V\|\le(12+4/(1-c))n$. F036 shows this radial actual conclusion is compatible with failure of the sharper displayed C011 inequality.
<!-- hyra:end-body -->
