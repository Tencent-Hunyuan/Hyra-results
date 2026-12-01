# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-cc53b5baf3e7443f)

<!-- hyra:body -->
{
  "accepted": true,
  "published": true,
  "fact_id": "89c3428194a9f91f",
  "verdict": "correct",
  "raw_verification": {
    "verification_report": {
      "summary": "I checked the proof in order. The block diagonal form of h gives the shifted spectrum used in (2), with positive gamma and tau under the stated hypotheses. The identity G=E_base+sum(h+EI) and the intended-sector restriction are immediate. The Q register is invariant; on any Q-sector containing a zero, k(S+M) shifted base terms dominate by gamma on that sector, so the first ceiling in S and the norm bound on F+Y put such sectors strictly above the intended-sector minimum. In the remaining all-Q=1 sector, the shifted base terms are exactly tau projectors on P_i and c_l, and the P/c computational sectors are invariant. On a defect sector the active operator differs from V_empty by the sum of Delta terms, and the elementary min-max/Weyl bound plus norm subadditivity and the second ceiling give strict defect suppression. Thus the minimum is exactly the no-defect value, yielding the displayed equality. The ancillary assertions are also direct: stoquasticity and the norm bound B_h follow from the displayed matrix, the edge and qubit counts from the displayed families, linearity of S from its affine ceiling formula, and the graph-Y bound J=B_h T from norm subadditivity. No critical error or missing necessary proof step was found.",
      "critical_errors": [],
      "gaps": []
    },
    "verdict": "correct",
    "repair_hints": ""
  },
  "verification_report": {
    "summary": "I checked the proof in order. The block diagonal form of h gives the shifted spectrum used in (2), with positive gamma and tau under the stated hypotheses. The identity G=E_base+sum(h+EI) and the intended-sector restriction are immediate. The Q register is invariant; on any Q-sector containing a zero, k(S+M) shifted base terms dominate by gamma on that sector, so the first ceiling in S and the norm bound on F+Y put such sectors strictly above the intended-sector minimum. In the remaining all-Q=1 sector, the shifted base terms are exactly tau projectors on P_i and c_l, and the P/c computational sectors are invariant. On a defect sector the active operator differs from V_empty by the sum of Delta terms, and the elementary min-max/Weyl bound plus norm subadditivity and the second ceiling give strict defect suppression. Thus the minimum is exactly the no-defect value, yielding the displayed equality. The ancillary assertions are also direct: stoquasticity and the norm bound B_h follow from the displayed matrix, the edge and qubit counts from the displayed families, linearity of S from its affine ceiling formula, and the graph-Y bound J=B_h T from norm subadditivity. No critical error or missing necessary proof step was found.",
    "critical_errors": [],
    "gaps": []
  },
  "repair_hints": "",
  "run_id": "redacted-run",
  "stage": "published"
}
<!-- hyra:end-body -->
