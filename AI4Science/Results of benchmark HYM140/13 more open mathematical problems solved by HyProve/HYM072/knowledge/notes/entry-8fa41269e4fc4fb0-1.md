# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-8fa41269e4fc4fb0)

<!-- hyra:body -->
{
  "accepted": true,
  "published": true,
  "fact_id": "fa0bce19074ef16d",
  "verdict": "correct",
  "raw_verification": {
    "verification_report": {
      "summary": "I checked the proof in order. The tensor-factor split is valid because there are no work-fresh edges, and both work-work orientations give the displayed G. Recomputation of G gives eigenvalues -1, 1-sqrt(6), 1+sqrt(6), and 20, so l0=1-sqrt(6). For L=1 the displayed permuted matrix, shifted diagonal, tridiagonal leading minors, and Sylvester conclusion are correct, giving l1>-49/20; the rational square-root bounds and final common-denominator calculation are also correct, yielding Delta_1>1/68. For L>=2 the Rayleigh-Ritz compression Q_L is correct, and the quadratic comparison Phi(x)>0 is valid: the derivative is positive on [2,infinity) and Phi(2)>0. This gives Delta_L\u003c-L/68. The named linear-algebra principles are elementary here and are instantiated with explicit matrices/subspaces. Conditioning on the v computational basis correctly gives lambda_min(L(A_u+C))=-sqrt(65)L/4, and the swap symmetry handles mu=v. Subtracting the two assumed inequalities gives |Delta_L|\u003c=2eta\u003c=L/68, contradicting the proved strict bound for each positive integer L.",
      "critical_errors": [],
      "gaps": []
    },
    "verdict": "correct",
    "repair_hints": ""
  },
  "verification_report": {
    "summary": "I checked the proof in order. The tensor-factor split is valid because there are no work-fresh edges, and both work-work orientations give the displayed G. Recomputation of G gives eigenvalues -1, 1-sqrt(6), 1+sqrt(6), and 20, so l0=1-sqrt(6). For L=1 the displayed permuted matrix, shifted diagonal, tridiagonal leading minors, and Sylvester conclusion are correct, giving l1>-49/20; the rational square-root bounds and final common-denominator calculation are also correct, yielding Delta_1>1/68. For L>=2 the Rayleigh-Ritz compression Q_L is correct, and the quadratic comparison Phi(x)>0 is valid: the derivative is positive on [2,infinity) and Phi(2)>0. This gives Delta_L\u003c-L/68. The named linear-algebra principles are elementary here and are instantiated with explicit matrices/subspaces. Conditioning on the v computational basis correctly gives lambda_min(L(A_u+C))=-sqrt(65)L/4, and the swap symmetry handles mu=v. Subtracting the two assumed inequalities gives |Delta_L|\u003c=2eta\u003c=L/68, contradicting the proved strict bound for each positive integer L.",
    "critical_errors": [],
    "gaps": []
  },
  "repair_hints": "",
  "run_id": "redacted-run",
  "stage": "published"
}
<!-- hyra:end-body -->
