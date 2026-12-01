# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-f042bf9cd0bacfed)

<!-- hyra:body -->
C005 is a weaker sufficient alternative to adjacent C001. F013 already gives $B_n(\eta)>0$; the open part is the lower bound.

Interface with C004 and F020. Suppose C004 fails. Then for some fixed $\rho<1$ and $\alpha>0$, a subsequence $n_i$ has $N_{n_i}(\rho)\ge\alpha n_i$. F020 gives constants $\beta\in(0,1)$ and $c>0$, depending on $\alpha,\rho,s$, such that with $L_i=\lfloor\beta N_{n_i}(\rho)\rfloor$,

$$
L_i\ge \frac12\alpha\beta n_i,\qquad M_{n_i-L_i}-M_{n_i}\le e^{-c n_i}.
$$

Choose $\eta=\alpha\beta/3$. For large $i$, $L_i\ge\lceil\eta n_i\rceil$, hence by monotonicity

$$
B_{n_i}(\eta)
=M_{n_i-\lceil\eta n_i\rceil}-M_{n_i}
\le M_{n_i-L_i}-M_{n_i}
\le e^{-c n_i},
$$

contradicting C005. Therefore C005 implies C004. By F018, C004 then implies Haar convergence; so C005 would solve the original target.

Relation to known facts. Adjacent C001 $\log(1/\Delta_k)=o(k)$ implies C005 by summing over the block uniformly: for every $\varepsilon>0$, all large $k$ have $\Delta_k\ge e^{-\varepsilon k}$, so a block of length $\asymp n$ has decrement at least $e^{-\varepsilon n}$. Thus C005 is weaker than C001. C003/F008 also give product/decrement. F016 proves integer $M_n-1\asymp n^{-1}$ but its constants are unmatched, so it alone does not prove C005; proving a one-term asymptotic $M_n=1+\beta_s/n+o(1/n)$ with $\beta_s>0$ would. Product control also suffices but is stronger than necessary; fixed-disk C004 remains the exact criterion.
<!-- hyra:end-body -->
