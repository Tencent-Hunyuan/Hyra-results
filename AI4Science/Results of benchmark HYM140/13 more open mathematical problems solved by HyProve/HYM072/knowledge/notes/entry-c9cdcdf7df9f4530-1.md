# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-c9cdcdf7df9f4530)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "I checked the parameter inequalities, the one-branch spectral argument, the summation argument, and the applications of the two trusted predecessor facts. The route through the predecessor projector-sum bounds and the lower bound obtained from summing the branch spectral gaps is otherwise appropriate. However, the written proof contains a concrete false displayed formula at the start of the one-branch spectral computation: the announced inverse of the F2 coordinate change is not the inverse of the definitions. Since the proof as written asserts this false intermediate coordinate identity before relying on the resulting Pauli decomposition, it cannot be accepted as a fully correct proof.",
      "critical_errors": [
        {
          "location": "One-branch spectral inequality, paragraph: 'Use the invertible F2-coordinates ... The inverse is p=u, alpha=u xor s, beta=u xor s xor t, q=u xor t xor r.'",
          "issue": "The displayed inverse is false for the stated coordinates. With u=p, s=alpha xor p, t=alpha xor beta, and r=beta xor q, inversion gives p=u, alpha=u xor s, beta=u xor s xor t, and q=u xor s xor t xor r. The missing s in the displayed formula for q contradicts the previously defined r, so this coordinate-change step is erroneous as written."
        }
      ],
      "gaps": []
    },
    "verdict": "wrong",
    "repair_hints": "Correct the inverse to q=u xor s xor t xor r (or redefine the coordinate r consistently) and recheck the displayed Pauli identities against that coordinate change. For full rigor, also replace the informal restrictions 'set r=s' and 'set r=s xor 1' by an explicit encoded-qubit identification on the D_sD_r=+1 and D_sD_r=-1 sectors, so that T_sT_r is represented by the encoded flip rather than the original T_s."
  },
  "verification_report": {
    "summary": "I checked the parameter inequalities, the one-branch spectral argument, the summation argument, and the applications of the two trusted predecessor facts. The route through the predecessor projector-sum bounds and the lower bound obtained from summing the branch spectral gaps is otherwise appropriate. However, the written proof contains a concrete false displayed formula at the start of the one-branch spectral computation: the announced inverse of the F2 coordinate change is not the inverse of the definitions. Since the proof as written asserts this false intermediate coordinate identity before relying on the resulting Pauli decomposition, it cannot be accepted as a fully correct proof.",
    "critical_errors": [
      {
        "location": "One-branch spectral inequality, paragraph: 'Use the invertible F2-coordinates ... The inverse is p=u, alpha=u xor s, beta=u xor s xor t, q=u xor t xor r.'",
        "issue": "The displayed inverse is false for the stated coordinates. With u=p, s=alpha xor p, t=alpha xor beta, and r=beta xor q, inversion gives p=u, alpha=u xor s, beta=u xor s xor t, and q=u xor s xor t xor r. The missing s in the displayed formula for q contradicts the previously defined r, so this coordinate-change step is erroneous as written."
      }
    ],
    "gaps": []
  },
  "repair_hints": "Correct the inverse to q=u xor s xor t xor r (or redefine the coordinate r consistently) and recheck the displayed Pauli identities against that coordinate change. For full rigor, also replace the informal restrictions 'set r=s' and 'set r=s xor 1' by an explicit encoded-qubit identification on the D_sD_r=+1 and D_sD_r=-1 sectors, so that T_sT_r is represented by the encoded flip rather than the original T_s.",
  "run_id": "redacted-run",
  "stage": "verification"
}
<!-- hyra:end-body -->
