# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-75e8da622faf4f84)

<!-- hyra:body -->
{
  "accepted": true,
  "published": true,
  "fact_id": "6e927294bde72989",
  "verdict": "correct",
  "raw_verification": {
    "verification_report": {
      "summary": "Checked the proof in its written order. The edge matrix is correctly decomposed into fresh diagonal blocks R0=rI+A and R1=sI+lambda A, and the hypothesis makes both transformed work-Z coefficients positive. The fresh-side rotation and sector reduction are valid; the one-qubit ground values for m=0 and m=1 agree with the displayed definitions. The coordinate comparison is valid for lambda on both sides of 1: the m=0 increment is 2q lambda, while the m=1 increment is bounded below using the 1-Lipschitz property by 2q min{1,lambda}; hence every used fresh eigenvalue is forced to -q. Therefore the source energy is a sum of separate functions of m_1 and m_2 and its four-point mixed difference is zero. For the target, the values at 00, 10 and 01 were recomputed. For 11, the antisymmetric eigenvalue and the symmetric block M were checked; M+3I has leading minors 11/2, 9 and 23/2, so B+3I is positive definite and E_T(1,1) is at least -3P. The rational inequality (137/17)^2\u003c65 gives Delta_T>P/34. Any proposed additive approximation with offset beta gives |Delta_S-Delta_T|\u003c=4eta\u003c=P/34, contradicting Delta_S=0. No critical errors or gaps were found.",
      "critical_errors": [],
      "gaps": []
    },
    "verdict": "correct",
    "repair_hints": ""
  },
  "verification_report": {
    "summary": "Checked the proof in its written order. The edge matrix is correctly decomposed into fresh diagonal blocks R0=rI+A and R1=sI+lambda A, and the hypothesis makes both transformed work-Z coefficients positive. The fresh-side rotation and sector reduction are valid; the one-qubit ground values for m=0 and m=1 agree with the displayed definitions. The coordinate comparison is valid for lambda on both sides of 1: the m=0 increment is 2q lambda, while the m=1 increment is bounded below using the 1-Lipschitz property by 2q min{1,lambda}; hence every used fresh eigenvalue is forced to -q. Therefore the source energy is a sum of separate functions of m_1 and m_2 and its four-point mixed difference is zero. For the target, the values at 00, 10 and 01 were recomputed. For 11, the antisymmetric eigenvalue and the symmetric block M were checked; M+3I has leading minors 11/2, 9 and 23/2, so B+3I is positive definite and E_T(1,1) is at least -3P. The rational inequality (137/17)^2\u003c65 gives Delta_T>P/34. Any proposed additive approximation with offset beta gives |Delta_S-Delta_T|\u003c=4eta\u003c=P/34, contradicting Delta_S=0. No critical errors or gaps were found.",
    "critical_errors": [],
    "gaps": []
  },
  "repair_hints": "",
  "run_id": "redacted-run",
  "stage": "published"
}
<!-- hyra:end-body -->
