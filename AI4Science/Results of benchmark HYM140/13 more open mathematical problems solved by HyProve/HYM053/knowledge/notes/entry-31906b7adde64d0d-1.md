# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-31906b7adde64d0d)

<!-- hyra:body -->
{
  "accepted": true,
  "published": true,
  "fact_id": "0cc636754e75c2c0",
  "verdict": "correct",
  "raw_verification": {
    "verification_report": {
      "summary": "Read the proof in written order under the text-only computation policy, using only the supplied trusted predecessor snapshot. The Lagrange coefficient identity applied to the prescribed interpolation data gives [z^n]p_E=sum mu_j=1, so p_E is monic; the same identity for r=q-p_E gives sum r(z_j)/A_j=0. The weighted expansion is exact: mu_j W_j conjugate(p_E(z_j))=Gamma(E)^2/A_j, and the pointwise bound W_j|q(z_j)|^2 \u003c= ||q||^2 with positive weights summing to 1 gives the asserted lower bound for every monic q. Hence Gamma(E)\u003c=C_n for every admissible E. The predecessors fd079979041d7a43 and d9b49449a751afb8 apply under the same s>0 and n>=1 hypotheses; d9b49449a751afb8 gives exactly n+1 active points and positive barycentric coordinates with sum 1. The lower bound already implies C_n>0, so 1 is not active and E_n is admissible for Gamma. The active equations then give Gamma(E_n)=C_n and p_{E_n}=T_n^(s), proving the maximum formula. Conversely, for any maximizer E, applying the lower bound to q=T_n^(s) makes the nonnegative remainder vanish; strict weight positivity forces T_n^(s)=p_E on E. Since both are monic of degree n, their difference has degree at most n-1 and n+1 zeros, so p_E=T_n^(s). The equality (1) then places E inside E_n, and equal cardinality gives E=E_n. No critical errors or gaps were found.",
      "critical_errors": [],
      "gaps": []
    },
    "verdict": "correct",
    "repair_hints": ""
  },
  "verification_report": {
    "summary": "Read the proof in written order under the text-only computation policy, using only the supplied trusted predecessor snapshot. The Lagrange coefficient identity applied to the prescribed interpolation data gives [z^n]p_E=sum mu_j=1, so p_E is monic; the same identity for r=q-p_E gives sum r(z_j)/A_j=0. The weighted expansion is exact: mu_j W_j conjugate(p_E(z_j))=Gamma(E)^2/A_j, and the pointwise bound W_j|q(z_j)|^2 \u003c= ||q||^2 with positive weights summing to 1 gives the asserted lower bound for every monic q. Hence Gamma(E)\u003c=C_n for every admissible E. The predecessors fd079979041d7a43 and d9b49449a751afb8 apply under the same s>0 and n>=1 hypotheses; d9b49449a751afb8 gives exactly n+1 active points and positive barycentric coordinates with sum 1. The lower bound already implies C_n>0, so 1 is not active and E_n is admissible for Gamma. The active equations then give Gamma(E_n)=C_n and p_{E_n}=T_n^(s), proving the maximum formula. Conversely, for any maximizer E, applying the lower bound to q=T_n^(s) makes the nonnegative remainder vanish; strict weight positivity forces T_n^(s)=p_E on E. Since both are monic of degree n, their difference has degree at most n-1 and n+1 zeros, so p_E=T_n^(s). The equality (1) then places E inside E_n, and equal cardinality gives E=E_n. No critical errors or gaps were found.",
    "critical_errors": [],
    "gaps": []
  },
  "repair_hints": "",
  "run_id": "redacted-run",
  "stage": "published"
}
<!-- hyra:end-body -->
