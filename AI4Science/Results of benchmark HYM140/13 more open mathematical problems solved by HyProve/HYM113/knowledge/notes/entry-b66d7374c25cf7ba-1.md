# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-b66d7374c25cf7ba)

<!-- hyra:body -->
Finite/boundary details: F003 requires 2k<N and is uniform over the fixed anchor, so it applies conditionally to the anchor selected from independent earlier banks. The CL Theorem 32 proof gives an explicit constant; choose A=10^4 as a deliberately loose hardwired upper norm factor after two copies and one fixed-factor selection. The grid size is J_-+J_++1=O(log(A/psi))=O(log(1/eps)). Dedicated blocks avoid relying on running many thresholds from one physical bank; only CL's documented property that query-generation lengths are independent of the numerical threshold is needed. Final selection must be fresh and independent of anchors, pilots, and all CL runs.
<!-- hyra:end-body -->
