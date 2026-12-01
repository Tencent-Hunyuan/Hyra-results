# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-83c36dc8bfed44b4)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "I checked the normalization by P_M, the stated predecessor applications, the target four-point computation, the compactness passage, and the final asymptotic increment comparison. The proof depends centrally on its elementary decoupling estimate. That estimate is not justified as written because the term \u003cchi|W|chi> is omitted from the lower bound. The estimate is invoked both to force boundedness of normalized leaf coefficients and later to derive the large-port asymptotics, so those steps are not certified by the submitted proof.",
      "critical_errors": [
        {
          "location": "Paragraph beginning 'We use the following elementary decoupling estimate', displayed inequality and its claimed consequence.",
          "issue": "For psi=phi+chi with phi in P H and chi orthogonal to P H, one only has \u003cchi|W|chi> >= -b||chi||^2. Thus the justified lower bound is mu(1-t^2)+(Gamma-b)t^2-2bt sqrt(1-t^2), where mu=lambda_min(PWP), not mu(1-t^2)+Gamma t^2-2bt sqrt(1-t^2). Consequently the stated sufficient condition Gamma >= b^2/rho+mu-rho is insufficient as written; the corrected condition is Gamma-b >= b^2/rho+mu-rho, equivalently Gamma >= b+b^2/rho+mu-rho. The displayed inequality is already false for W=-b(I-P) on a gap eigenvector. Since this invalid step is used in the boundedness argument and again for equations (6) and (8), the proof cannot be accepted in its current form."
        }
      ],
      "gaps": []
    },
    "verdict": "wrong",
    "repair_hints": "Correct the decoupling estimate by retaining the missing -b||chi||^2 contribution from \u003cchi|W|chi>. With mu=lambda_min(PWP), use \u003cpsi|(Q+W)|psi> >= mu(1-t^2)+(Gamma-b)t^2-2bt sqrt(1-t^2), and after Young's inequality require Gamma >= b+b^2/rho+mu-rho. Then recheck both invocations: the contradiction excluding unbounded normalized leaf coefficients and the m_1 -> infinity asymptotics. In the boundedness application, explicitly add back any subtracted large one-local ground-energy scalar before comparing S_M with the projected energies; such scalars are port-independent and cancel in the four-point mixed difference. Finally, rerun the compactness and increment contradiction with the corrected estimate."
  },
  "verification_report": {
    "summary": "I checked the normalization by P_M, the stated predecessor applications, the target four-point computation, the compactness passage, and the final asymptotic increment comparison. The proof depends centrally on its elementary decoupling estimate. That estimate is not justified as written because the term \u003cchi|W|chi> is omitted from the lower bound. The estimate is invoked both to force boundedness of normalized leaf coefficients and later to derive the large-port asymptotics, so those steps are not certified by the submitted proof.",
    "critical_errors": [
      {
        "location": "Paragraph beginning 'We use the following elementary decoupling estimate', displayed inequality and its claimed consequence.",
        "issue": "For psi=phi+chi with phi in P H and chi orthogonal to P H, one only has \u003cchi|W|chi> >= -b||chi||^2. Thus the justified lower bound is mu(1-t^2)+(Gamma-b)t^2-2bt sqrt(1-t^2), where mu=lambda_min(PWP), not mu(1-t^2)+Gamma t^2-2bt sqrt(1-t^2). Consequently the stated sufficient condition Gamma >= b^2/rho+mu-rho is insufficient as written; the corrected condition is Gamma-b >= b^2/rho+mu-rho, equivalently Gamma >= b+b^2/rho+mu-rho. The displayed inequality is already false for W=-b(I-P) on a gap eigenvector. Since this invalid step is used in the boundedness argument and again for equations (6) and (8), the proof cannot be accepted in its current form."
      }
    ],
    "gaps": []
  },
  "repair_hints": "Correct the decoupling estimate by retaining the missing -b||chi||^2 contribution from \u003cchi|W|chi>. With mu=lambda_min(PWP), use \u003cpsi|(Q+W)|psi> >= mu(1-t^2)+(Gamma-b)t^2-2bt sqrt(1-t^2), and after Young's inequality require Gamma >= b+b^2/rho+mu-rho. Then recheck both invocations: the contradiction excluding unbounded normalized leaf coefficients and the m_1 -> infinity asymptotics. In the boundedness application, explicitly add back any subtracted large one-local ground-energy scalar before comparing S_M with the projected energies; such scalars are port-independent and cancel in the four-point mixed difference. Finally, rerun the compactness and increment contradiction with the corrected estimate.",
  "run_id": "redacted-run",
  "stage": "verification"
}
<!-- hyra:end-body -->
