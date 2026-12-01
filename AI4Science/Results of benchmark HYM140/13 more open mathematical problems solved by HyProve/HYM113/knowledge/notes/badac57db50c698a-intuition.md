# Intuition — explanatory, not an additional fact

[Back to knowledge](../../KNOWLEDGE.md#fact-badac57db50c698a)

<!-- hyra:body -->
The prior capped Price-Woodruff construction already works whenever the capped block count is at least one. When the epsilon-dependent cap is below one, the block count is forced to one; then no large additive offset is needed, and the algorithm must identify almost all one-hot support blocks even for constant epsilon because the admissible noise is much smaller than the unit entries. A single positive-rate code therefore gives Omega(k), which is Omega(k/epsilon^2) with an absolute constant on the constant-epsilon range.
<!-- hyra:end-body -->
