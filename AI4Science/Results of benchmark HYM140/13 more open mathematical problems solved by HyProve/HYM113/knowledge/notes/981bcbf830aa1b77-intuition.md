# Intuition — explanatory, not an additional fact

[Back to knowledge](../../KNOWLEDGE.md#fact-981bcbf830aa1b77)

<!-- hyra:body -->
Preallocated point samples cannot estimate each residual norm (a time spike fools such estimates). They can estimate pairwise error differences because two candidates differ in at most 2k frequencies. Median-of-means controls all ordered pairs with only logarithmic overhead; the score divides each perceived improvement by candidate distance, so the best candidate has small score and any much-worse candidate has large score.
<!-- hyra:end-body -->
