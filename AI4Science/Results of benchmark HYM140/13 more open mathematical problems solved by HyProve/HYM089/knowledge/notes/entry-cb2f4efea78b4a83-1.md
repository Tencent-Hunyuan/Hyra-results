# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-cb2f4efea78b4a83)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "I checked the sign and reversal symmetries, the hypotheses for the F031 lower bound, the two Hamiltonian legs, the duration estimates, the logarithm of X_0Y_0, and the power-regime conversion. The written proof is not accepted because the Phase B paragraph controlling d contains an inequality that does not follow from the displayed smallness assumptions. The next displayed bound x+y\u003c=6sqrt(S)\u003ctheta would suffice for the needed d\u003c1 conclusion, but the exact proof also asserts the unsupported bound x+y\u003c1/8; under the whole-proof review rule this prevents a correct verdict.",
      "critical_errors": [
        {
          "location": "Phase B, paragraph proving d\u003c1: sentence 'By (Yup) and (C1), x+y\u003c1/8.'",
          "issue": "This estimate is not justified by the cited displays. One has x=4sqrt(S), so (C1) gives only x\u003c1/8; (Yup) gives y=Y_0/delta \u003c= (Lambda+1)sqrt(S) \u003c 2sqrt(S) \u003c 1/16. Thus the cited inequalities give only x+y\u003c3/16, not x+y\u003c1/8. An extra unstated shrinking, for example sqrt(S)\u003c1/64, would be needed to obtain the asserted bound. Although the proof immediately supplies the valid bound x+y\u003c=6sqrt(S)\u003ctheta, which is enough for d\u003c1, the written proof contains this invalid mathematical inference."
        }
      ],
      "gaps": []
    },
    "verdict": "wrong",
    "repair_hints": "Delete the invalid sentence or add an explicit additional smallness condition before using x+y\u003c1/8, e.g. require sqrt(S)\u003c1/64 as well as the current theta bound. For the actual proof of d\u003c1, use the already displayed valid estimate x+y\u003c=6sqrt(S)\u003ctheta; for the later V-d estimate, use the separately valid bounds x\u003c1/8 and y\u003c1/16\u003c1/8."
  },
  "verification_report": {
    "summary": "I checked the sign and reversal symmetries, the hypotheses for the F031 lower bound, the two Hamiltonian legs, the duration estimates, the logarithm of X_0Y_0, and the power-regime conversion. The written proof is not accepted because the Phase B paragraph controlling d contains an inequality that does not follow from the displayed smallness assumptions. The next displayed bound x+y\u003c=6sqrt(S)\u003ctheta would suffice for the needed d\u003c1 conclusion, but the exact proof also asserts the unsupported bound x+y\u003c1/8; under the whole-proof review rule this prevents a correct verdict.",
    "critical_errors": [
      {
        "location": "Phase B, paragraph proving d\u003c1: sentence 'By (Yup) and (C1), x+y\u003c1/8.'",
        "issue": "This estimate is not justified by the cited displays. One has x=4sqrt(S), so (C1) gives only x\u003c1/8; (Yup) gives y=Y_0/delta \u003c= (Lambda+1)sqrt(S) \u003c 2sqrt(S) \u003c 1/16. Thus the cited inequalities give only x+y\u003c3/16, not x+y\u003c1/8. An extra unstated shrinking, for example sqrt(S)\u003c1/64, would be needed to obtain the asserted bound. Although the proof immediately supplies the valid bound x+y\u003c=6sqrt(S)\u003ctheta, which is enough for d\u003c1, the written proof contains this invalid mathematical inference."
      }
    ],
    "gaps": []
  },
  "repair_hints": "Delete the invalid sentence or add an explicit additional smallness condition before using x+y\u003c1/8, e.g. require sqrt(S)\u003c1/64 as well as the current theta bound. For the actual proof of d\u003c1, use the already displayed valid estimate x+y\u003c=6sqrt(S)\u003ctheta; for the later V-d estimate, use the separately valid bounds x\u003c1/8 and y\u003c1/16\u003c1/8.",
  "run_id": "redacted-run",
  "stage": "verification"
}
<!-- hyra:end-body -->
