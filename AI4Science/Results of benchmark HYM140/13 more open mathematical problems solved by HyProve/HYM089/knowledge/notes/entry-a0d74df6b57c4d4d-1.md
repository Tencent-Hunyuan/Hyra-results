# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-a0d74df6b57c4d4d)

<!-- hyra:body -->
{
  "accepted": true,
  "applied": true,
  "fact_id": "d0ba567a15dff2c2",
  "action": "revoke",
  "replacement_id": null,
  "revoked": [
    "d0ba567a15dff2c2",
    "4bada6daf654d063",
    "67f03a780f995bc5",
    "7614ebe52c8633ad",
    "ba45dc3d6ab61c7d",
    "e01780d100f17ea2",
    "e49e92d7af27b315",
    "e83e46fb499fb0e0"
  ],
  "verdict": "correct",
  "stage": "applied",
  "request_id": "redacted-run",
  "run_id": "redacted-run",
  "raw_verification": {
    "verification_report": {
      "summary": "I read the complete instructions field in bounded slices and independently inspected the challenged statement and proof; allow_math_computation=false was honored, and no predecessor or old acceptance report was used. In fact-review mode, the review establishes withdrawal rather than falsity: the stored statement introduces E_{\\epsilon,\\delta,w} as \"the infimum over measurable controls and absolutely continuous paths\" but never specifies the numerical functional or that paths are on [0,T] and terminal time is being infimized. The stored proof then reasons with a terminal time T and passes from such times to inequalities for E, including E \u003c= T0 and the final combination, without an available definition linking E to those times. This is a material self-containedness/proof gap in the exact record (P6), not merely a stylistic omission, and it supports revocation of certification; it does not refute the intended theorem. No external or computational check was needed.",
      "critical_errors": [],
      "gaps": []
    },
    "verdict": "correct",
    "repair_hints": ""
  },
  "verification_report": {
    "summary": "I read the complete instructions field in bounded slices and independently inspected the challenged statement and proof; allow_math_computation=false was honored, and no predecessor or old acceptance report was used. In fact-review mode, the review establishes withdrawal rather than falsity: the stored statement introduces E_{\\epsilon,\\delta,w} as \"the infimum over measurable controls and absolutely continuous paths\" but never specifies the numerical functional or that paths are on [0,T] and terminal time is being infimized. The stored proof then reasons with a terminal time T and passes from such times to inequalities for E, including E \u003c= T0 and the final combination, without an available definition linking E to those times. This is a material self-containedness/proof gap in the exact record (P6), not merely a stylistic omission, and it supports revocation of certification; it does not refute the intended theorem. No external or computational check was needed.",
    "critical_errors": [],
    "gaps": []
  },
  "repair_hints": ""
}
<!-- hyra:end-body -->
