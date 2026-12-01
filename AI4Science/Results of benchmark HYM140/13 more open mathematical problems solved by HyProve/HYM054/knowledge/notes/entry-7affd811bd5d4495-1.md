# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-7affd811bd5d4495)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "I checked the algebra for A(x)^2, the positive semidefiniteness and eigenvalue/Rayleigh-quotient reduction, the identity M=L^{S/2}, the inequality argument in the cases rho\u003c=1 and rho>1, and the equality analysis. The preceding arguments establish the stated target. However, the final sentence of the written proof asserts an additional universal equivalence that is false, so the proof as written cannot be certified.",
      "critical_errors": [
        {
          "location": "Final paragraph, last sentence: 'Since p=-Re mu, strictness is exactly Re mu\u003c0.'",
          "issue": "This asserts that strict inequality holds if and only if Re mu\u003c0. That is false and contradicts the proof's own preceding p=0 analysis, where M=rho^S and, for S>1 and q!=0, one has Re mu=0 while rho>1 and M=rho^S>rho. It also contradicts the target's equality clause, under which equality for Re mu=0 occurs exactly when S=1 or mu=0. Thus the written proof contains a concrete invalid assertion."
        }
      ],
      "gaps": []
    },
    "verdict": "wrong",
    "repair_hints": "Remove the final sentence or replace it with the weaker correct observation that the condition p>0 is exactly Re mu\u003c0. Keep the earlier p=0 equality analysis, which shows strictness also occurs when Re mu=0, S>1, and mu is nonzero. Do not claim that strictness is equivalent to Re mu\u003c0."
  },
  "verification_report": {
    "summary": "I checked the algebra for A(x)^2, the positive semidefiniteness and eigenvalue/Rayleigh-quotient reduction, the identity M=L^{S/2}, the inequality argument in the cases rho\u003c=1 and rho>1, and the equality analysis. The preceding arguments establish the stated target. However, the final sentence of the written proof asserts an additional universal equivalence that is false, so the proof as written cannot be certified.",
    "critical_errors": [
      {
        "location": "Final paragraph, last sentence: 'Since p=-Re mu, strictness is exactly Re mu\u003c0.'",
        "issue": "This asserts that strict inequality holds if and only if Re mu\u003c0. That is false and contradicts the proof's own preceding p=0 analysis, where M=rho^S and, for S>1 and q!=0, one has Re mu=0 while rho>1 and M=rho^S>rho. It also contradicts the target's equality clause, under which equality for Re mu=0 occurs exactly when S=1 or mu=0. Thus the written proof contains a concrete invalid assertion."
      }
    ],
    "gaps": []
  },
  "repair_hints": "Remove the final sentence or replace it with the weaker correct observation that the condition p>0 is exactly Re mu\u003c0. Keep the earlier p=0 equality analysis, which shows strictness also occurs when Re mu=0, S>1, and mu is nonzero. Do not claim that strictness is equivalent to Re mu\u003c0.",
  "run_id": "redacted-run",
  "undefined_symbols": [
    "A(x)",
    "B(0)",
    "B(x)",
    "L+",
    "Ns_k",
    "T(x,1)",
    "mu_k",
    "mu_kx",
    "s_1",
    "s_1+",
    "s_N",
    "s_k"
  ],
  "stage": "verification"
}
<!-- hyra:end-body -->
