# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-b06ad10e00fd4e7b)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "Text-only audit; no computation was used. I checked the finite-convex continuity, coercivity and slice-integrability facts; the self-contained Prekopa--Leindler induction and its use for the linear marginal; the survival formula giving positivity, continuity, strict decrease, Q_u(0)=1 and the limit at infinity; the penalty approximation and dominated convergence for log-concavity of P_+ and Q_u; and the final intermediate-value argument. Those steps are sound. The proof as written has a defect in Section 3: for n>=2 the unit-vector evenness display integrates over {y:\u003cu,y>=0} x R instead of the fixed (n-1)-dimensional fiber at scalar -t, so the asserted equality for g_u(-t) is not valid as written. Since evenness is part of the claimed marginal and is used in the scaling statement, the zero-defect rule is not met.",
      "critical_errors": [
        {
          "location": "Section 3, final displayed formula proving evenness of g_u for unit u, case n>=2",
          "issue": "The proof writes g_u(-t) as an integral over {y:\u003cu,y>=0} x R. For fixed t the marginal fiber should be {y:\u003cu,y>=0} with scalar coordinate -t and dimension n-1. The written domain includes an extra R factor; under the natural product-coordinate reading the integrand is independent of that factor, so the right side cannot equal the finite slice density g_u(-t). Thus the displayed equality and subsequent change of variables do not prove evenness for n>=2 as written."
        }
      ],
      "gaps": []
    },
    "verdict": "wrong",
    "repair_hints": "Correct the evenness computation. For unit u write x=y+r u with y in the orthogonal complement of u, so g_u(-t)=integral over that hyperplane of e^{-V(y-tu)}dy. Use V(y-tu)=V(-y+tu) from evenness, then substitute y -> -y in the hyperplane to obtain g_u(t); for n=1 interpret the hyperplane as {0}. After replacing {y:\u003cu,y>=0} x R by {y:\u003cu,y>=0} in the displayed line, re-audit the paragraph."
  },
  "verification_report": {
    "summary": "Text-only audit; no computation was used. I checked the finite-convex continuity, coercivity and slice-integrability facts; the self-contained Prekopa--Leindler induction and its use for the linear marginal; the survival formula giving positivity, continuity, strict decrease, Q_u(0)=1 and the limit at infinity; the penalty approximation and dominated convergence for log-concavity of P_+ and Q_u; and the final intermediate-value argument. Those steps are sound. The proof as written has a defect in Section 3: for n>=2 the unit-vector evenness display integrates over {y:\u003cu,y>=0} x R instead of the fixed (n-1)-dimensional fiber at scalar -t, so the asserted equality for g_u(-t) is not valid as written. Since evenness is part of the claimed marginal and is used in the scaling statement, the zero-defect rule is not met.",
    "critical_errors": [
      {
        "location": "Section 3, final displayed formula proving evenness of g_u for unit u, case n>=2",
        "issue": "The proof writes g_u(-t) as an integral over {y:\u003cu,y>=0} x R. For fixed t the marginal fiber should be {y:\u003cu,y>=0} with scalar coordinate -t and dimension n-1. The written domain includes an extra R factor; under the natural product-coordinate reading the integrand is independent of that factor, so the right side cannot equal the finite slice density g_u(-t). Thus the displayed equality and subsequent change of variables do not prove evenness for n>=2 as written."
      }
    ],
    "gaps": []
  },
  "repair_hints": "Correct the evenness computation. For unit u write x=y+r u with y in the orthogonal complement of u, so g_u(-t)=integral over that hyperplane of e^{-V(y-tu)}dy. Use V(y-tu)=V(-y+tu) from evenness, then substitute y -> -y in the hyperplane to obtain g_u(t); for n=1 interpret the hyperplane as {0}. After replacing {y:\u003cu,y>=0} x R by {y:\u003cu,y>=0} in the displayed line, re-audit the paragraph.",
  "run_id": "redacted-run",
  "stage": "verification"
}
<!-- hyra:end-body -->
