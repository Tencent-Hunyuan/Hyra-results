# Intuition — explanatory, not an additional fact

[Back to knowledge](../../KNOWLEDGE.md#fact-a37d688e8b5fc736)

<!-- hyra:body -->
Estimate every pairwise difference of squared errors from preallocated time samples. Each pair difference has only 2k-sparse Fourier support, so its pointwise product has second moment bounded by 2k times the two energies. Median-of-means gives all pairwise comparisons; a nearest-competitor score then chooses a norm-competitive candidate.
<!-- hyra:end-body -->
