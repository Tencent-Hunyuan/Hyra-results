# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-cca649ed8a8c46d9)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "I checked the statement and the full proof using only the supplied definitions. The fresh-qubit diagonalization, the separated-work formula, and the target mixed-difference computation are otherwise convincing. However, the central local-flip argument compares the wrong Z-coefficients as written: it defines D as the contribution from other fresh vertices, but applies the one-qubit eigenvalue formulas and the Lipschitz estimate as if D already included the contribution of c in its -q state. This leaves the claimed all-(-q) minimizing assignment unjustified in the submitted proof.",
      "critical_errors": [
        {
          "location": "Paragraph beginning 'Fix all fresh eigenvalues except one c with a_c=+q', through equations (2)-(3)",
          "issue": "With D defined as the sum over all other adjacent fresh vertices, the actual coefficient D_u before and after changing c from +q to -q is D+delta_+q and then D+delta_-q. The proof instead compares D with D+DeltaD = D+delta_+q-delta_-q and asserts D+DeltaD is nonnegative. That assertion is false for lambda>1 when c is the only neighbor of u. Consequently the displayed use of lambda_min(DZ)=-D and especially the Lipschitz bound applied to R(D+DeltaD)-R(D) do not check the actual flip; the actual endpoints should be D+delta_-q and D+delta_+q. Thus equations (2)-(3) and the conclusion that every minimizer has all fresh eigenvalues -q are not established as written."
        }
      ],
      "gaps": []
    },
    "verdict": "wrong",
    "repair_hints": "In the local-flip paragraph, define M and D as the total one-qubit scalar and Z coefficients obtained after setting c to -q, i.e. replace the stated other-only values by M_other+mu_-q and D_other+delta_-q. Then the values with c at +q are M+DeltaM and D+DeltaD, both Z coefficients are nonnegative, and the estimates in (2)-(3) apply. Alternatively rewrite (2)-(3) explicitly with the endpoints D_other+delta_-q and D_other+delta_+q."
  },
  "verification_report": {
    "summary": "I checked the statement and the full proof using only the supplied definitions. The fresh-qubit diagonalization, the separated-work formula, and the target mixed-difference computation are otherwise convincing. However, the central local-flip argument compares the wrong Z-coefficients as written: it defines D as the contribution from other fresh vertices, but applies the one-qubit eigenvalue formulas and the Lipschitz estimate as if D already included the contribution of c in its -q state. This leaves the claimed all-(-q) minimizing assignment unjustified in the submitted proof.",
    "critical_errors": [
      {
        "location": "Paragraph beginning 'Fix all fresh eigenvalues except one c with a_c=+q', through equations (2)-(3)",
        "issue": "With D defined as the sum over all other adjacent fresh vertices, the actual coefficient D_u before and after changing c from +q to -q is D+delta_+q and then D+delta_-q. The proof instead compares D with D+DeltaD = D+delta_+q-delta_-q and asserts D+DeltaD is nonnegative. That assertion is false for lambda>1 when c is the only neighbor of u. Consequently the displayed use of lambda_min(DZ)=-D and especially the Lipschitz bound applied to R(D+DeltaD)-R(D) do not check the actual flip; the actual endpoints should be D+delta_-q and D+delta_+q. Thus equations (2)-(3) and the conclusion that every minimizer has all fresh eigenvalues -q are not established as written."
      }
    ],
    "gaps": []
  },
  "repair_hints": "In the local-flip paragraph, define M and D as the total one-qubit scalar and Z coefficients obtained after setting c to -q, i.e. replace the stated other-only values by M_other+mu_-q and D_other+delta_-q. Then the values with c at +q are M+DeltaM and D+DeltaD, both Z coefficients are nonnegative, and the estimates in (2)-(3) apply. Alternatively rewrite (2)-(3) explicitly with the endpoints D_other+delta_-q and D_other+delta_+q.",
  "run_id": "redacted-run",
  "stage": "verification"
}
<!-- hyra:end-body -->
