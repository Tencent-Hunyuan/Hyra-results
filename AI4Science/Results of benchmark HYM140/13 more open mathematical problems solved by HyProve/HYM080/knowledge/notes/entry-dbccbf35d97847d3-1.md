# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-dbccbf35d97847d3)

<!-- hyra:body -->
{
  "accepted": true,
  "published": true,
  "fact_id": "700695f8aee5da09",
  "verdict": "correct",
  "raw_verification": {
    "verification_report": {
      "summary": "The hypotheses match predecessor F009, so u exists, is [0,1]-valued, satisfies the Duhamel formula, and is C^1 for positive times. The one-step Duhamel identity follows from the semigroup property and the change of variable sigma=t-1+s, with u(0) interpreted as the explicitly stated initial datum in the endpoint t=1 case. The displayed heat-kernel estimate is the elementary Gaussian scaling bound ||nabla G_r||_1 \u003c= C_N r^{-1/2}; together with convolution against an L^infty function it gives the stated gradient bound for S(r). Since ||u(t-1)||_infty \u003c= 1 and ||f(u(t-1+s))||_infty \u003c= M, the differentiated terms of (1) are dominated by C_N and C_N M(1-s)^{-1/2}, whose s-integral over [0,1] is finite; this justifies the differentiated identity by the usual dominated-convergence/Fubini argument. Taking supremum norms gives ||nabla u(t)||_infty \u003c= C_N+2C_NM for every t>=1, a constant depending only on N and sup_{[0,1]}|f| and not on gamma or t. No critical error or material gap remains.",
      "critical_errors": [],
      "gaps": []
    },
    "verdict": "correct",
    "repair_hints": ""
  },
  "verification_report": {
    "summary": "The hypotheses match predecessor F009, so u exists, is [0,1]-valued, satisfies the Duhamel formula, and is C^1 for positive times. The one-step Duhamel identity follows from the semigroup property and the change of variable sigma=t-1+s, with u(0) interpreted as the explicitly stated initial datum in the endpoint t=1 case. The displayed heat-kernel estimate is the elementary Gaussian scaling bound ||nabla G_r||_1 \u003c= C_N r^{-1/2}; together with convolution against an L^infty function it gives the stated gradient bound for S(r). Since ||u(t-1)||_infty \u003c= 1 and ||f(u(t-1+s))||_infty \u003c= M, the differentiated terms of (1) are dominated by C_N and C_N M(1-s)^{-1/2}, whose s-integral over [0,1] is finite; this justifies the differentiated identity by the usual dominated-convergence/Fubini argument. Taking supremum norms gives ||nabla u(t)||_infty \u003c= C_N+2C_NM for every t>=1, a constant depending only on N and sup_{[0,1]}|f| and not on gamma or t. No critical error or material gap remains.",
    "critical_errors": [],
    "gaps": []
  },
  "repair_hints": "",
  "run_id": "redacted-run",
  "stage": "published"
}
<!-- hyra:end-body -->
