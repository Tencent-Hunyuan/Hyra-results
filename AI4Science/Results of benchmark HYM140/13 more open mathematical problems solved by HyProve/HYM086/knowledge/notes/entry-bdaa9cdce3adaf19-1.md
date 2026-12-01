# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-bdaa9cdce3adaf19)

<!-- hyra:body -->
NOT A FACT / handoff note. The intended IP* statement is the V324 shape with predecessor only F175:

Let $p=3$, $\lambda,\varepsilon>0$, $\Phi(s)=|s|s$, $\Theta=\Phi^{-1}$. Let $f_0\in L^\infty_+$ and let $z_*\in C^1$, $z_*>0$ in $(0,1)$, $z_*(0)=z_*(1)=0$, solve the shooting system with flux $R_*=\Phi(z_*')\in AC$. Write $\alpha_*=z_*'(0)>0$. Assume: (i) $R_*$ has one zero $\xi$ with sign margins $x_-,x_+,\sigma,m$; (ii) the global initial-slope linearized pair $Y_*,K_*$ satisfies $Y_*(1)<0$, $Y_*(\xi)>0$, $K_*(\xi)\ne0$; (iii) the right pure-displacement pair $W_*,L_*$ satisfies $W_*(1)\ne0$; (iv) $0\le x_{\rm old}<\xi<1/2$.

For every $\beta>0$ and prescribed $\rho>0$, choose one $h\in L^\infty_+$ supported on $[a,b]\subset(x_{\rm old},1/2)$ with $\|h\|_2<\beta$, a flat solution $z^\flat$ for $F=f_0+h$, a cutoff $x_0=(b+1/2)/2$, two disjoint compact intervals $J_1,J_2\subset(\alpha^\flat,\alpha^\flat+\rho)$, and constants $\kappa,\eta_0,\mu,\theta>0$. The intervals satisfy the F178/F137 interface: uniqueness/continuous dependence, opposite terminal signs, $R_\alpha\le-\kappa$ on $[x_0,1]$, $Z_\alpha'\ge2\mu$ on $[0,\eta_0]$, $Z_\alpha\ge2\mu$ on $[\eta_0,x_0]$. For every later nonnegative $g\in L^2$ with $g=0$ on $[0,x_0]$ and $\varepsilon\|g\|_2<\theta$, the same intervals persist: the shifted terminal map keeps endpoint signs, each interval contains a positive transformed root, and those roots are distinct $W^{1,3}_0$ weak solutions for datum $F+g$. At $g=0$, this gives two positive transformed weak solutions for the bounded datum $F$ at the same $\lambda,\varepsilon$. Finally, for every nonnegative nonzero $\varphi\in L^2$, $I_R^\varphi(F)=I_R^\varphi(f_0)$ and $0\le I_L^\varphi(F)-I_L^\varphi(f_0)<\beta\|\varphi\|_2$, giving the projection-surplus estimate and the $\|h\|_2<\beta$ summability budget.

The intended proof declares only F175. It should inline: (a) the F177 insertion using the described moving-zero $L^1$ estimates; (b) the F178 bracket choice with the prescribed $\rho$ kept separate from the auxiliary shooting radius; (c) the F137 persistence with a genuine continuation argument on $[0,x_0]$; and (d) the shooting-to-weak conversion. The only unsubmitted proof gap identified by V324 is item (a)'s moving-zero singular coefficient stability, as described in the report body.
<!-- hyra:end-body -->
