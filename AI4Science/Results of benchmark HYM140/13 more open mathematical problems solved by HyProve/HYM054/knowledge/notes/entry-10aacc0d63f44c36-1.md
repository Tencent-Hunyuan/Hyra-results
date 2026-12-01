# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-10aacc0d63f44c36)

<!-- hyra:body -->
{
  "accepted": true,
  "published": true,
  "fact_id": "766abdb5f122a06d",
  "verdict": "correct",
  "raw_verification": {
    "verification_report": {
      "summary": "The candidate statement is proved. The invoked predecessor facts match the trusted snapshot: boundary values, zeros and positivity of the boundary norm from 65e34aa1baf8e209; the radial derivative formula from 15264306edcec71b; attained boundary norms from 7db9e9900291b79a; and the derivative-maximizer continuation, nonvanishing and real nonnegative rho from 9387c4039ecc6bc0. At a supposed common maximizer z0, the positivity of the F-norm rules out z0 being a boundary root, so the derivative-maximizer predecessor applies and supplies the local continuation and rho >= 0. The boundary derivative formula gives U = z0 G(z0)/F(z0) = sum s_k z0/(z0-a_k). Writing w_k=a_k/z0 gives |w_k|>=1 and w_k != 1, so Re(1/(1-w_k)) \u003c= 1/2, with strictness for at least one k because some root is exterior; hence Re U \u003c S/2. Since |F| has a local maximum at z0 along the circle and the boundary values agree locally with the analytic continuation, U is real and phi''(0)\u003c=0. The common-maximizer and non-strict derivative-norm assumptions give |U| >= S/2, while U real and Re U\u003cS/2 force U \u003c= -S/2 \u003c 0. On a root-free continuation neighbourhood the logarithmic derivative identity U(z)=sum s_k z/(z-a_k) holds by the defining equation for the continued branch; differentiating it gives zU'=U-E. Differentiating f'/f=U/z gives rho=U-E/U, so E is real from reality of rho and U. The second derivative inequality gives Re(z0U'(z0))=U-E >= 0, hence E \u003c= U \u003c 0 and therefore E/U >= 1. Thus rho = U-E/U \u003c= U-1 \u003c 0, contradicting rho >= 0. The strict exterior-root hypothesis is exactly what handles the equality case in the norm hypothesis. No external reference is needed, and no computation was used.",
      "critical_errors": [],
      "gaps": []
    },
    "verdict": "correct",
    "repair_hints": ""
  },
  "verification_report": {
    "summary": "The candidate statement is proved. The invoked predecessor facts match the trusted snapshot: boundary values, zeros and positivity of the boundary norm from 65e34aa1baf8e209; the radial derivative formula from 15264306edcec71b; attained boundary norms from 7db9e9900291b79a; and the derivative-maximizer continuation, nonvanishing and real nonnegative rho from 9387c4039ecc6bc0. At a supposed common maximizer z0, the positivity of the F-norm rules out z0 being a boundary root, so the derivative-maximizer predecessor applies and supplies the local continuation and rho >= 0. The boundary derivative formula gives U = z0 G(z0)/F(z0) = sum s_k z0/(z0-a_k). Writing w_k=a_k/z0 gives |w_k|>=1 and w_k != 1, so Re(1/(1-w_k)) \u003c= 1/2, with strictness for at least one k because some root is exterior; hence Re U \u003c S/2. Since |F| has a local maximum at z0 along the circle and the boundary values agree locally with the analytic continuation, U is real and phi''(0)\u003c=0. The common-maximizer and non-strict derivative-norm assumptions give |U| >= S/2, while U real and Re U\u003cS/2 force U \u003c= -S/2 \u003c 0. On a root-free continuation neighbourhood the logarithmic derivative identity U(z)=sum s_k z/(z-a_k) holds by the defining equation for the continued branch; differentiating it gives zU'=U-E. Differentiating f'/f=U/z gives rho=U-E/U, so E is real from reality of rho and U. The second derivative inequality gives Re(z0U'(z0))=U-E >= 0, hence E \u003c= U \u003c 0 and therefore E/U >= 1. Thus rho = U-E/U \u003c= U-1 \u003c 0, contradicting rho >= 0. The strict exterior-root hypothesis is exactly what handles the equality case in the norm hypothesis. No external reference is needed, and no computation was used.",
    "critical_errors": [],
    "gaps": []
  },
  "repair_hints": "",
  "run_id": "redacted-run",
  "undefined_symbols": [
    "E(z)",
    "E(z_0)",
    "F(z_0)",
    "F(z_0e^{it})",
    "G(z_0)",
    "Ns_k",
    "P(z)",
    "X_k(z)",
    "a_j",
    "a_k",
    "ms_k",
    "s_k",
    "w_k",
    "zX_k",
    "z_0",
    "z_0U",
    "{z}"
  ],
  "stage": "published"
}
<!-- hyra:end-body -->
