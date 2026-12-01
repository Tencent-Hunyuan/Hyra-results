# Intuition — explanatory, not an additional fact

[Back to knowledge](../../KNOWLEDGE.md#fact-9b5dcd962f8aaaa8)

<!-- hyra:body -->
Use independent time samples to estimate each pairwise squared-error difference. The variance scales with the error of the first candidate and the distance between candidates, so one Chebyshev bound per ordered pair gives a relative comparison without any supplied norm. CL's score rule converts these approximate comparisons into a multiplicative guarantee. The explicit larger sample count removes the need for a median-of-means side theorem; full querying when the planned sample reaches N preserves the min{N, ...} resource form.
<!-- hyra:end-body -->
