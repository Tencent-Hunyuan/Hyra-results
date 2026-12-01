# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-adb45a7eb183418c)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "I checked the proof in order. Its later target-side spectral computations are internally consistent, but the proof's first structural identity misstates the operator h specified in the statement. Hence the central replacement H_Z = M*kappa*I + sum B_x D_y and the resulting vanishing mixed difference are unjustified for the stated h. In addition, the displayed h is non-Hermitian for lambda>0, while the statement uses lambda_min without giving a non-Hermitian convention.",
      "critical_errors": [
        {
          "location": "Proof, equation (0), case y=1",
          "issue": "With the declared computational basis, the restriction of the displayed h to the subspace where the second tensor factor is 1, ordered as |01>,|11>, is [[s+3lambda/4, -lambda], [0, s-3lambda/4]]. The claimed RHS kappa I + lambda B_x has block [[s+3lambda/4, -lambda], [-lambda, s-3lambda/4]]. Since lambda>0, the (11,01) entries differ (0 versus -lambda). Therefore h_xy = kappa I + B_x D_y is false for every edge with the displayed h. The subsequent decomposition of H_Z, the operator inequalities using C_1 K_a, and the conclusion Delta S=0 prove a statement about a different matrix, not the operator in the theorem."
        }
      ],
      "gaps": [
        {
          "location": "Statement, definition of h and use of lambda_min(H_Z+...)",
          "issue": "As displayed, h_{01,11}=-lambda and h_{11,01}=0; so h is not Hermitian for lambda>0. Allowed nonempty edge sets make H_Z (and H_Z plus the work-field terms) non-Hermitian. The statement does not define lambda_min for this non-Hermitian situation, so its asserted inequalities are not well-defined under the standard Hermitian meaning of lambda_min."
        }
      ]
    },
    "verdict": "wrong",
    "repair_hints": "Either correct the matrix so that the missing entry h_{11,01} is -lambda, in which case equation (0) becomes valid and the displayed strategy can be rechecked against the corrected statement, or, if the asymmetric displayed h is intended, first specify a precise spectral convention for lambda_min of the resulting non-Hermitian matrices and supply a proof for that actual operator. As written, equation (0) must be removed or justified; all conclusions depending on it are currently unsupported."
  },
  "verification_report": {
    "summary": "I checked the proof in order. Its later target-side spectral computations are internally consistent, but the proof's first structural identity misstates the operator h specified in the statement. Hence the central replacement H_Z = M*kappa*I + sum B_x D_y and the resulting vanishing mixed difference are unjustified for the stated h. In addition, the displayed h is non-Hermitian for lambda>0, while the statement uses lambda_min without giving a non-Hermitian convention.",
    "critical_errors": [
      {
        "location": "Proof, equation (0), case y=1",
        "issue": "With the declared computational basis, the restriction of the displayed h to the subspace where the second tensor factor is 1, ordered as |01>,|11>, is [[s+3lambda/4, -lambda], [0, s-3lambda/4]]. The claimed RHS kappa I + lambda B_x has block [[s+3lambda/4, -lambda], [-lambda, s-3lambda/4]]. Since lambda>0, the (11,01) entries differ (0 versus -lambda). Therefore h_xy = kappa I + B_x D_y is false for every edge with the displayed h. The subsequent decomposition of H_Z, the operator inequalities using C_1 K_a, and the conclusion Delta S=0 prove a statement about a different matrix, not the operator in the theorem."
      }
    ],
    "gaps": [
      {
        "location": "Statement, definition of h and use of lambda_min(H_Z+...)",
        "issue": "As displayed, h_{01,11}=-lambda and h_{11,01}=0; so h is not Hermitian for lambda>0. Allowed nonempty edge sets make H_Z (and H_Z plus the work-field terms) non-Hermitian. The statement does not define lambda_min for this non-Hermitian situation, so its asserted inequalities are not well-defined under the standard Hermitian meaning of lambda_min."
      }
    ]
  },
  "repair_hints": "Either correct the matrix so that the missing entry h_{11,01} is -lambda, in which case equation (0) becomes valid and the displayed strategy can be rechecked against the corrected statement, or, if the asymmetric displayed h is intended, first specify a precise spectral convention for lambda_min of the resulting non-Hermitian matrices and supply a proof for that actual operator. As written, equation (0) must be removed or justified; all conclusions depending on it are currently unsupported.",
  "run_id": "redacted-run",
  "stage": "verification"
}
<!-- hyra:end-body -->
