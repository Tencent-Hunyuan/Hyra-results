# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-1ee3b1382b3d7caa)

<!-- hyra:body -->
Detailed handoff (non-factual).

Resolved class. F018 (fact_id e9fcbc2ae81c4d8d, feedback V030) applies for every c in (0,1), every n>=1, and every one-dimensional probability nu with smooth positive even log-concave density f=e^{-v}, mean 0 automatically by evenness, variance 1. Thus it covers sequences nu_n^{otimes n} with n-dependent factor; no restriction on flat cores, affine tails, smoothing width, or tail profile beyond even isotropic smooth log-concavity.

Selector. For Q(r)=nu(|t|>r) (total symmetric tail), use
A_n={x: sum_i Q(|x_i|)^{-2} <= M(c)n^2}, M(c)=9/[2(1-c)^2].
The constants are K(c)=3/(1-c). F018 proves A_n compact convex symmetric, mu(A_n)>=c, and sup_A ||grad V||<=K(c)n. This is independent of F004/F011 and was submitted without source-link to C003; C003's stored one-sided/total wording is defective.

Tail convention. The proof uses the second assertion of F001: if q=int_r^infty f is the one-sided tail and Q=2q is the total tail, then v'(r)<=1/(sqrt2 q)=sqrt2/Q. At r=0, v'(0)=0 and Q(0)=1. No r with total tail >=1/2 causes an issue because r>0 implies q<1/2.

Why the gauge works. Let g(r)=Q(r)^{-2}. For r>=0, f(r)=int_r^infty v'(t)f(t)dt, so v'(r)Q(r)<=2f(r). Differentiating gives g''=4f Q^{-4}(6f-v'Q)>=0 and g'>0, so x->g(|x|) is convex by the triangle-inequality composition argument. Under X~nu, U=Q(|X|) is uniform on (0,1); hence Y=U^{-2} has tail P(Y>y)=y^{-1/2}, y>=1. Strassen/Markov is not applied to EY (which is infinite): with B=M n^2 and T=B/2, split on max Y_i>T and use E[Y;Y<=T]=sqrt(T)-1. This gives P(sum Y_i>B)<=sqrt(2/M)+1/sqrt(2M)=1-c. F001 then converts sum Q_i^{-2}<=B directly into an l2-score bound.

Exact product order. F002 constructs, for all large n depending on c, a smooth even isotropic product nu_s^{otimes n} such that every Borel mass-c set has pointwise Euclidean score >=a(c)n; its proof is explicitly product. Combining F002 with F018 gives Theta_c(n) for the product-restricted inf-sup.

Previous stress tests. The capped physical-l1 and shallow-hull diagnostics from revision 4 were only selector obstructions for chosen ansatzes. They do not contradict F018: the survival-probability gauge charges a coordinate according to its factor tail depth, not physical distance through a possibly thin transition. The one-level physical gauges are therefore not the right general product selector.

Remaining interface. This closes R005 item 1 (true) and removes the need for item 3 within product measures. It does not prove the original target for all P_n^infty or refute it. Current sibling facts broaden adjacent partial routes: F015 (block shallow-shrink selector inequality), F016 (Euclidean score from radial score plus O(n)), F017 (rotated bounded-slope/Gaussian complement); main has assigned the corresponding non-product/C005/C007/R003/R010/R011/R006 routes to other workers. The immediate missing bridge remains a universal convex mass-c selector for arbitrary even isotropic log-concave measures, or an all-convex lower bound omega(n). I did not duplicate those assignments in this round. No numerical or symbolic computation was used.
<!-- hyra:end-body -->
