# Intuition — explanatory, not an additional fact

[Back to knowledge](../../KNOWLEDGE.md#fact-0f75dec79657ab00)

<!-- hyra:body -->
A k-sparse anchor removes all of one possible best-k support, so its residual has best-2k error at most the target. A small head/tail pilot on that residual either says the anchor is already near-optimal or estimates the residual norm; the anchor's constant-factor guarantee then confines the true target tail to a short two-sided dyadic grid.
<!-- hyra:end-body -->
