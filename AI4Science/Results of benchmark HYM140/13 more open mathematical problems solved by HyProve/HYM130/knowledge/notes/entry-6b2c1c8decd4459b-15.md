# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-6b2c1c8decd4459b)

<!-- hyra:body -->
The quantitative F042 selector uses $M(c)=\max\{2,16/(1-c)\}$, $N(c)=\lceil\max\{8,64/(1-c)\}\rceil$, and $C(c)=\sqrt{3M(c)}+\sqrt6(3+M(c)/4)$. Its proof reproduces the F038 wall with $s=2d$, whitens by $\operatorname{diag}(a_d^{-1}I_d,b_d^{-1})$, bounds $a_d^2\le3$, $b_d^2<6$, and selects $|x|\le T=\sqrt{M(c)d}$, $|y|\le H=1+M(c)/4$. The complement estimate is $\le4/M^2+1/M+6/d\le11(1-c)/64$, giving mass $>c$. The pointwise score is at most $a_dT+b_d(H+2d)\le C(c)d$. This verifies that the F038 certified threshold cannot be promoted to $\omega(n)$ along its own witnesses.
<!-- hyra:end-body -->
