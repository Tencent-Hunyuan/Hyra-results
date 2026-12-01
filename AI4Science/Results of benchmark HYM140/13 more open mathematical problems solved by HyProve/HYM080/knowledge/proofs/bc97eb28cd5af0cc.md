# Verified proof

[Back to knowledge](../../KNOWLEDGE.md#fact-bc97eb28cd5af0cc)

<!-- hyra:body -->
We use the active facts F009 (`45b090d863b0605d`), F016 (`e9a564eba8cc3c13`), F002 (`b150812e60e3a7d3`), F050 (`811d4ecbce22e767`), F051 (`2738fa267aac2cd2`), F054 (`6756883717625290`), and F015 (`fdeeca0af26e36e3`). The positive-front hypothesis is part of the stated target but is not needed by the argument.

First choose the finite-valued locally bounded representative of the $L^\infty_{\mathrm{loc}}$ class $\gamma$ that is $C^1$ outside a compact set and has $\nabla\gamma(p)\to0$. This choice is harmless: two such representatives differ only on a null subset of $\mathbb R^n$, so the corresponding subgraph data differ only on a null subset of $\mathbb R^N$, and F016 gives the same bounded mild solution. F009 and F016 then give the positive-time regularity, strict vertical decrease, and unique level graph used below. Thus the $u$ and $X_\lambda$ in the statement are the same objects to which F050, F051, F054, and F015 refer.

Apply F054 and F051 to this $\gamma$, with $X^\gamma_\lambda=X_\lambda$. For every fixed $0<\tau<T<\infty$, F054 gives

$$
\lim_{R\to\infty}\ \sup_{\substack{\tau\le t\le T\\ |p|\ge R,\ 0<\lambda<1}}
|\nabla_pX_\lambda(t,p)|=0,
$$

and F051 gives

$$
\lim_{\delta\downarrow0}\ \sup_{\substack{\tau\le t\le T,\ p\in\mathbb R^n\\0<\lambda\le\delta}}
|\nabla_pX_\lambda(t,p)|=0,
\qquad
\lim_{\delta\downarrow0}\ \sup_{\substack{\tau\le t\le T,\ p\in\mathbb R^n\\1-\delta\le\lambda<1}}
|\nabla_pX_\lambda(t,p)|=0 .
$$

Taking $\tau=1$, these are exactly the two tail hypotheses required by F050 for every $T>1$.

Fix $\varepsilon>0$. By F002 with $m=1$ and transverse dimension $n$, there exist $R_\varepsilon>0$ and $\eta_\varepsilon\in C^1(\mathbb R^n)$ such that $\eta_\varepsilon=\gamma$ for $|p|\ge R_\varepsilon$ and

$$
L_\varepsilon:=\operatorname{Lip}(\eta_\varepsilon)\le\varepsilon .
$$

Because the chosen $\gamma$ is pointwise locally bounded and $\eta_\varepsilon$ is continuous, and because the two functions agree outside a ball,

$$
a_\varepsilon:=\operatorname{ess\,sup}_{p\in\mathbb R^n}|\gamma(p)-\eta_\varepsilon(p)|
\le \sup_{|p|\le R_\varepsilon}\bigl(|\gamma(p)|+|\eta_\varepsilon(p)|\bigr)<\infty .
$$

F009 supplies the mild solution $u^{\eta_\varepsilon}$, so all hypotheses of F050 hold for the pair $(\gamma,\eta_\varepsilon)$, with Lipschitz constant $L_\varepsilon$ and vertical discrepancy $a_\varepsilon$. F050 therefore implies

$$
\limsup_{t\to\infty}\ \sup_{p\in\mathbb R^n,\,0<\lambda<1}
|\nabla_pX_\lambda(t,p)|\le L_\varepsilon\le\varepsilon .
$$

Since $\varepsilon>0$ was arbitrary and the displayed supremum is nonnegative, we obtain

$$
\lim_{t\to\infty}\ \sup_{p\in\mathbb R^n,\,0<\lambda<1}
|\nabla_pX_\lambda(t,p)|=0 .
$$

In particular, for every fixed $\lambda_0\in(0,1)$,

$$
\lim_{t\to\infty}\sup_{\substack{p\in\mathbb R^n\\0<\lambda\le\lambda_0}}
|\nabla_pX_\lambda(t,p)|=0 .
$$

The last displayed limit is precisely the hypothesis of F015 for every $\lambda_0\in(0,1)$. Applying F015 to the same $f$, $\gamma$, and mild solution $u$ yields

$$
\lim_{t\to\infty}\sup_{x\in\mathbb R^N}|\nabla_{x'}u(t,x)|=0 ,
$$

which completes the proof.
<!-- hyra:end-body -->
