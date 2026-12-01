# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-fd11f4bea7bd47f2)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "I checked the hypotheses, sign conventions, time integration, convection integration by parts, Laplacian Green identity, and each stated consequence. The displayed distribution formulas are consistent with those calculations. However the proof as written is not accepted: the boundary-layer separation contains a false pairing sign for the Laplacian dipole term, and it uses signed-distance collar test functions that need not be admissible C_c^infinity tests for a merely C^2 interface without a limiting or density justification.",
      "critical_errors": [
        {
          "location": "Consequences, first paragraph: 'Only the term -div_x([U]n delta_Gamma), paired as -integral_Gamma [U] partial_n phi, survives in the Laplacian pairing'",
          "issue": "This contradicts the previously derived Laplacian identity. For Delta U the boundary dipole is -div_x([U]n delta_Gamma), whose pairing is +integral_Gamma [U] partial_n phi dS; the displayed minus sign is the pairing for +div_x([U]n delta_Gamma) in the full-residual formula. The final forced conclusion would be unchanged by correcting the sign, but the written inference uses a false identity."
        }
      ],
      "gaps": [
        {
          "location": "Consequences, first and third paragraphs: collar test functions alpha(t) beta(y) eta(s)",
          "issue": "With Gamma only C^2, signed-distance/tangential coordinates need not be smooth, so alpha(t) beta(y) eta(s) is not generally an element of C_c^infinity(I x M). The proof does not justify extending the distribution identities to such functions, nor approximate them by smooth tests while controlling boundary value and normal derivative. These tests are the sole argument separating the order-one layer from the order-zero layer."
        }
      ]
    },
    "verdict": "wrong",
    "repair_hints": "Correct the Laplacian dipole pairing sign in the separation paragraph. Then make the boundary-layer separation rigorous for admissible test functions: either construct smooth tests with approximating boundary jets, or explicitly invoke density of C_c^infinity in the relevant C^1/C^{1,2} topology and continuity of the displayed boundary functional, before using tests with eta(0)=0 and arbitrary eta'(0)."
  },
  "verification_report": {
    "summary": "I checked the hypotheses, sign conventions, time integration, convection integration by parts, Laplacian Green identity, and each stated consequence. The displayed distribution formulas are consistent with those calculations. However the proof as written is not accepted: the boundary-layer separation contains a false pairing sign for the Laplacian dipole term, and it uses signed-distance collar test functions that need not be admissible C_c^infinity tests for a merely C^2 interface without a limiting or density justification.",
    "critical_errors": [
      {
        "location": "Consequences, first paragraph: 'Only the term -div_x([U]n delta_Gamma), paired as -integral_Gamma [U] partial_n phi, survives in the Laplacian pairing'",
        "issue": "This contradicts the previously derived Laplacian identity. For Delta U the boundary dipole is -div_x([U]n delta_Gamma), whose pairing is +integral_Gamma [U] partial_n phi dS; the displayed minus sign is the pairing for +div_x([U]n delta_Gamma) in the full-residual formula. The final forced conclusion would be unchanged by correcting the sign, but the written inference uses a false identity."
      }
    ],
    "gaps": [
      {
        "location": "Consequences, first and third paragraphs: collar test functions alpha(t) beta(y) eta(s)",
        "issue": "With Gamma only C^2, signed-distance/tangential coordinates need not be smooth, so alpha(t) beta(y) eta(s) is not generally an element of C_c^infinity(I x M). The proof does not justify extending the distribution identities to such functions, nor approximate them by smooth tests while controlling boundary value and normal derivative. These tests are the sole argument separating the order-one layer from the order-zero layer."
      }
    ]
  },
  "repair_hints": "Correct the Laplacian dipole pairing sign in the separation paragraph. Then make the boundary-layer separation rigorous for admissible test functions: either construct smooth tests with approximating boundary jets, or explicitly invoke density of C_c^infinity in the relevant C^1/C^{1,2} topology and continuity of the displayed boundary functional, before using tests with eta(0)=0 and arbitrary eta'(0).",
  "run_id": "redacted-run",
  "stage": "verification"
}
<!-- hyra:end-body -->
