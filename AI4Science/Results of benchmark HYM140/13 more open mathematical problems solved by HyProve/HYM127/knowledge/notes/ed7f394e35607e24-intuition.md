# Intuition — explanatory, not an additional fact

[Back to knowledge](../../KNOWLEDGE.md#fact-ed7f394e35607e24)

<!-- hyra:body -->
Store the first constant many stream positions, which are a uniform sample without replacement of occurrences. For each stored root initialize independent child reservoirs from the known prefix, and update them online as fresh coins arrive. Conditioned on the full order each delayed reservoir has the ideal iid uniform law; the remaining dependence is only sampling roots without replacement, so every type-coordinate has variance O(1/L). A constant number of roots then gives l1 concentration by Markov. Small m is stored and handled exactly.
<!-- hyra:end-body -->
