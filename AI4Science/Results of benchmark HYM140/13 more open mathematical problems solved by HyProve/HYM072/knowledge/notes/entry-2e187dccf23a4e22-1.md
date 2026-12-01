# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-2e187dccf23a4e22)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "I read the entire candidate proof and checked the construction, legality estimates, Schrieffer-Wolff expansion, norm bookkeeping, and threshold bookkeeping. The submitted argument nevertheless has a concrete sign defect in its one-pair encoding identities. With the local ket convention induced by the qubit order written as va,vb, the displayed projections have the opposite signs. The later encoded-interaction formula is repairable, but it is not established by the displayed identities as written. No external references or mathematical computation were used.",
      "critical_errors": [
        {
          "location": "Paragraph beginning \"It remains to compute Pi D Pi - R\", in the displayed line Pi_v Z_va Pi_v = -X_v, Pi_v Z_vb Pi_v = X_v.",
          "issue": "Taking |01> in the usual written order |0_{va} 1_{vb}> and the Pauli Z convention of the statement, Z_va psi0 = psi1, Z_va psi1 = psi0, Z_vb psi0 = -psi1, and Z_vb psi1 = -psi0. Hence Pi_v Z_va Pi_v = +X_v and Pi_v Z_vb Pi_v = -X_v, the reverse of the asserted signs. This is an elementary false identity at a key point used to derive the encoded ZZ operator and equation (11). If the author intended the local tensor factors to be ordered vb,va, that convention is not stated before defining psi0 and psi1; as written, the proof uses sign identities inconsistent with its notation."
        }
      ],
      "gaps": []
    },
    "verdict": "wrong",
    "repair_hints": "Fix the local sign convention explicitly before using the states psi0,psi1. Either write the local basis as |b_v a_v> so that Pi_v Z_va Pi_v = -X_v and Pi_v Z_vb Pi_v = X_v, or, for the usual order |a_v b_v>, replace the displayed line by Pi_v Z_va Pi_v = X_v and Pi_v Z_vb Pi_v = -X_v. Then rederive Pi D Pi and equation (11) under that single consistent convention, keeping the logical Z in the final Hadamard step as the Pauli Z of the problem statement."
  },
  "verification_report": {
    "summary": "I read the entire candidate proof and checked the construction, legality estimates, Schrieffer-Wolff expansion, norm bookkeeping, and threshold bookkeeping. The submitted argument nevertheless has a concrete sign defect in its one-pair encoding identities. With the local ket convention induced by the qubit order written as va,vb, the displayed projections have the opposite signs. The later encoded-interaction formula is repairable, but it is not established by the displayed identities as written. No external references or mathematical computation were used.",
    "critical_errors": [
      {
        "location": "Paragraph beginning \"It remains to compute Pi D Pi - R\", in the displayed line Pi_v Z_va Pi_v = -X_v, Pi_v Z_vb Pi_v = X_v.",
        "issue": "Taking |01> in the usual written order |0_{va} 1_{vb}> and the Pauli Z convention of the statement, Z_va psi0 = psi1, Z_va psi1 = psi0, Z_vb psi0 = -psi1, and Z_vb psi1 = -psi0. Hence Pi_v Z_va Pi_v = +X_v and Pi_v Z_vb Pi_v = -X_v, the reverse of the asserted signs. This is an elementary false identity at a key point used to derive the encoded ZZ operator and equation (11). If the author intended the local tensor factors to be ordered vb,va, that convention is not stated before defining psi0 and psi1; as written, the proof uses sign identities inconsistent with its notation."
      }
    ],
    "gaps": []
  },
  "repair_hints": "Fix the local sign convention explicitly before using the states psi0,psi1. Either write the local basis as |b_v a_v> so that Pi_v Z_va Pi_v = -X_v and Pi_v Z_vb Pi_v = X_v, or, for the usual order |a_v b_v>, replace the displayed line by Pi_v Z_va Pi_v = X_v and Pi_v Z_vb Pi_v = -X_v. Then rederive Pi D Pi and equation (11) under that single consistent convention, keeping the logical Z in the final Hadamard step as the Pauli Z of the problem statement.",
  "run_id": "redacted-run",
  "stage": "verification"
}
<!-- hyra:end-body -->
