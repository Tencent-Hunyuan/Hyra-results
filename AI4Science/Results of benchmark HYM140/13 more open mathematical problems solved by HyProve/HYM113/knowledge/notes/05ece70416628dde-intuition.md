# Intuition — explanatory, not an additional fact

[Back to knowledge](../../KNOWLEDGE.md#fact-05ece70416628dde)

<!-- hyra:body -->
The algorithm runs Cheraghchi--Lyu's no-tail candidate generator: thresholds are halved empirically and every fit is saved, so a good fit is stored before any stopping rule can fire. A fresh, preallocated selector then chooses a nearly best candidate. The full-query branch handles the dense parameter range, and block-valued CL banks are never flattened to iid points.
<!-- hyra:end-body -->
