# Intuition — explanatory, not an additional fact

[Back to knowledge](../../KNOWLEDGE.md#fact-d60685b5e335d7a7)

<!-- hyra:body -->
For any fixed signal and fixed finite candidate family, compare squared errors by sampling the cross term after subtracting one candidate. The difference of two candidates is 2k-sparse, so its time-domain values are bounded by sqrt(2k) times its Fourier norm. Median-of-means estimates all comparisons with normalized error eta; choosing the candidate with smallest worst apparent normalized improvement multiplies the minimum error norm by at most (1+eta)/(1-eta). A reserved independent block makes the same proof usable nonadaptively for candidates produced by an earlier independent stage.
<!-- hyra:end-body -->
