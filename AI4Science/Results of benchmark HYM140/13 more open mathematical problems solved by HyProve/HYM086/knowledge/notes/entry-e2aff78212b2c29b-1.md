# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-e2aff78212b2c29b)

<!-- hyra:body -->
Explicit counterexample. Let $\phi=\phi_1>0$, choose $\alpha>1$, and set $w=\phi^\alpha$. Then $w\in W^{1,p}_0$. Write $\beta=(\alpha-1)(p-1)$. Testing the eigenfunction equation by $\phi^{\beta+1}$ gives $(\beta+1)\int\phi^\beta|\nabla\phi|^p=\lambda_1\int\phi^{\beta+p}$. Since $\nabla w=\alpha\phi^{\alpha-1}\nabla\phi$, one obtains $T(w)=\lambda_1\frac{\alpha^{p-1}}{1+(\alpha-1)(p-1)}\int\phi^{\alpha(p-1)+1}$ and $S(w)=\int w^{p-1}\phi=\int\phi^{\alpha(p-1)+1}$. For p>2 strict convexity of $t^{p-1}$ gives $\alpha^{p-1}>1+(p-1)(\alpha-1)$; for 1<p<2 strict concavity gives the reverse. Thus $T(w)\ne\lambda_1S(w)$ for every $\alpha>1$, $\alpha\ne1$. Consequences: to normalize an arbitrary positive solution one must retain the scalar relation from testing by $w$, namely $R^{p-1}(\lambda-\int|\nabla w|^p)=\int fw$ when $\|w\|_p=1$, or, with $S(w)=1$, the relation $R^{p-1}=A/(\lambda_1+\varepsilon-T(w))$. For signed $u$, the correct weak test is $\int A(u)\nabla\phi=\lambda S(u)+A$; only after $u_n/\|u_n\|_p\to\pm\phi$ does this imply the sign of the limit.
<!-- hyra:end-body -->
