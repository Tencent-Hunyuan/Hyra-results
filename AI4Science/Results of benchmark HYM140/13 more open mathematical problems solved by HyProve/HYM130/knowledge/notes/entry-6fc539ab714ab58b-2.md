# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-6fc539ab714ab58b)

<!-- hyra:body -->
This attachment replaces the pass-7 bridge inventory in P019 revision 1, whose R003 criterion used p/(1-γ)<=Cn and whose product/R010 paragraphs predate F018-F021.

Checked versions (snapshot 197): O001 revision 9; R001 revision 8; R003 revision 6; R005 revision 8; R006 revision 7; R010 revision 6; R011 revision 3; R012 revision 3; C006 and C008 revision 1; facts F016-F021 revision 1; feedback V025-V034 revision 1; reports P005 revision 6, P011 revision 3, P012 revision 5, P013 revision 5, P018 revision 1, P020 revision 1, P021 revision 1, P022 revision 1; reviews E015 and E016 as displayed. Older correction experiences E009-E011 remain historical/current for their named versions and are not overwritten.

F018 proof literal scope: one factor law ν, one total tail Q, and coordinates X_i independently sampled from ν. The probability-integral variables Y_i all have the same Pareto tail and the score bound uses the same F001 factor. Therefore the published theorem is ν^{⊗ n}; it does not contain the symbol Q_i or hypotheses for ν_i varying with i. F020 supplies that stronger statement. F018's display title says product but the complete verified statement controls reuse. P012 revision 5 is the current stale report sentence and is already version-bound by E016; no duplicate review.

Ball arm: F008 gives 0<=R<=p-1+p/(γ^{-p}-1)<=p/(1-γ). The last inequality is too crude for C006: for p=αn and γ=1-β/p it is quadratic in n, while the sharp middle expression is bounded by αn-1+αn/((1-β/(αn))^{-αn}-1)=O_{α,β}(n). R003 correctly states this and also allows variable p>=1 and γ_n->1 with the displayed sharp expression O_c(n). F019 excludes p<1 uniformly over γ, including γ_n, and does not touch C006's p=αn. Hence only mass remains in the Ball arm.

Radial arm: C008 assumes a sublevel of mass at least 1-δ(c) and returns a convex mass-c subset with R inflated by K(c). F021 gives R>=0 pointwise and E[R]=n. To avoid the irrelevant case δ(c)>=1, replace δ by δ0=min(δ(c),1/2) (the C008 hypothesis becomes stronger), choose S=n/δ0, and Markov gives the required high-mass sublevel. F016 then converts R<=K(c)n/δ0 on A to full score <=12n+2K(c)n/δ0. Therefore the current bridge depends logically on C008, F016, F021 and F002; no additional unverified integration-by-parts fact remains. C008 is still only a conjecture. Its current body, R012 and O001 say or imply those premises were pending; they need textual refresh after F021/V033.

Product/lower scope: F020 plus orthogonal invariance closes every coordinate product with possibly nonidentical one-dimensional factors and every rotation of such a product. F015 still requires chosen block gauges and parameters and is not a uniform theorem over block factors of dimension >1 or coupled measures. R001/R006 overbroad block wording and pre-F020 independent-factor steering are already reviewed by E015; F020 resolves the independent-factor part but not the F015 parameter-choice warning. R005/R006/O001/R012 now lag F020/F021 and should be resynced by main. R010 and R011 correctly ask for radial adaptive needles/caps. C007 remains secondary; V034's rejected toy is not a counterexample. Literature gateway was busy once; no bibliographic lead is added.
<!-- hyra:end-body -->
