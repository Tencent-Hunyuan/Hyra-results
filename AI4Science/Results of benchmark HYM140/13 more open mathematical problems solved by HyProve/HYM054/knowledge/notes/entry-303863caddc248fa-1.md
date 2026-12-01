# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-303863caddc248fa)

<!-- hyra:body -->
{
  "accepted": true,
  "published": true,
  "fact_id": "58f2fdc8958b0263",
  "verdict": "correct",
  "raw_verification": {
    "verification_report": {
      "summary": "The statement is self-contained; the arithmetic condition ms_k in N is unused but harmless. The proof parametrizes t and sigma by the right unit semicircle, uses antipodal invariance of the quadratic form to pass to the full unit circle, and correctly identifies the maximum as the top eigenvalue of the displayed symmetric matrix. The 2x2 eigenvalue formula, the identity (r^2-1)^2+4q^2=|x^2-1|^2, and R^2=A are justified by the written algebra. In the coincident case all factors have the same nonnegative base and positive exponents, so their product is E_sigma(t)^{S/2}; monotonicity of y -> y^{S/2} on y>=0 gives the left side R^S. The triangle inequality gives R>=1, and S>=1 gives R^S>=R. The equality analysis is exhaustive: if R>1 then R^S=R forces S=1, equivalent to N=1 and s_1=1; if R=1 then equality in the triangle inequality places 1-x and 1+x on the same nonnegative real ray, equivalently real x in [-1,1], which with p>=0 is 0\u003c=x\u003c=1. The reverse implications are immediate. No external reference or computation is needed.",
      "critical_errors": [],
      "gaps": []
    },
    "verdict": "correct",
    "repair_hints": ""
  },
  "verification_report": {
    "summary": "The statement is self-contained; the arithmetic condition ms_k in N is unused but harmless. The proof parametrizes t and sigma by the right unit semicircle, uses antipodal invariance of the quadratic form to pass to the full unit circle, and correctly identifies the maximum as the top eigenvalue of the displayed symmetric matrix. The 2x2 eigenvalue formula, the identity (r^2-1)^2+4q^2=|x^2-1|^2, and R^2=A are justified by the written algebra. In the coincident case all factors have the same nonnegative base and positive exponents, so their product is E_sigma(t)^{S/2}; monotonicity of y -> y^{S/2} on y>=0 gives the left side R^S. The triangle inequality gives R>=1, and S>=1 gives R^S>=R. The equality analysis is exhaustive: if R>1 then R^S=R forces S=1, equivalent to N=1 and s_1=1; if R=1 then equality in the triangle inequality places 1-x and 1+x on the same nonnegative real ray, equivalently real x in [-1,1], which with p>=0 is 0\u003c=x\u003c=1. The reverse implications are immediate. No external reference or computation is needed.",
    "critical_errors": [],
    "gaps": []
  },
  "repair_hints": "",
  "run_id": "redacted-run",
  "undefined_symbols": [
    "E_{\\sigma,k}(t)",
    "M(u,v)",
    "Ns_k",
    "S>=1",
    "ms_k",
    "s_1",
    "s_N",
    "s_k",
    "x_1",
    "x_N"
  ],
  "stage": "published"
}
<!-- hyra:end-body -->
