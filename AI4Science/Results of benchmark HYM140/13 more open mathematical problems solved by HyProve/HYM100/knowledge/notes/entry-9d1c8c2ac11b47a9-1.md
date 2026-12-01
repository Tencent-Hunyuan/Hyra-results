# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-9d1c8c2ac11b47a9)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "I read the statement and proof in order; no predecessor facts or external references are needed. The generator-to-pullback strategy is coherent, but the proof of the nonunital scalar-multiple lemma, used later to multiply relations by r and by u_i v_j, contains an invalid congruence-compatibility step as written. Therefore the proof text does not establish the claimed fact.",
      "critical_errors": [
        {
          "location": "First paragraph, induction step for the elementary nonunital fact: the assertion `(m+1)X=mX+X ~ mX+Y` justified 'by adding X'.",
          "issue": "The available inductive relation is mX ~ mY. Adding X to that relation gives (m+1)X ~ mY+X, not (m+1)X ~ mX+Y. The latter relation would follow by adding the context mX to the original relation X ~ Y, but that is not the justification supplied. Thus the written induction is invalid for m>1, and subsequent applications of this lemma are unsupported as written."
        }
      ],
      "gaps": []
    },
    "verdict": "wrong",
    "repair_hints": "Correct the scalar-multiple lemma induction: from X ~ Y add the context mX to obtain (m+1)X ~ mX+Y; from mX ~ mY add Y to obtain mX+Y ~ (m+1)Y; then use transitivity. After this correction, recheck all later uses with zero coefficients and explicitly avoid adding an empty context when only one positive summand is present."
  },
  "verification_report": {
    "summary": "I read the statement and proof in order; no predecessor facts or external references are needed. The generator-to-pullback strategy is coherent, but the proof of the nonunital scalar-multiple lemma, used later to multiply relations by r and by u_i v_j, contains an invalid congruence-compatibility step as written. Therefore the proof text does not establish the claimed fact.",
    "critical_errors": [
      {
        "location": "First paragraph, induction step for the elementary nonunital fact: the assertion `(m+1)X=mX+X ~ mX+Y` justified 'by adding X'.",
        "issue": "The available inductive relation is mX ~ mY. Adding X to that relation gives (m+1)X ~ mY+X, not (m+1)X ~ mX+Y. The latter relation would follow by adding the context mX to the original relation X ~ Y, but that is not the justification supplied. Thus the written induction is invalid for m>1, and subsequent applications of this lemma are unsupported as written."
      }
    ],
    "gaps": []
  },
  "repair_hints": "Correct the scalar-multiple lemma induction: from X ~ Y add the context mX to obtain (m+1)X ~ mX+Y; from mX ~ mY add Y to obtain mX+Y ~ (m+1)Y; then use transitivity. After this correction, recheck all later uses with zero coefficients and explicitly avoid adding an empty context when only one positive summand is present.",
  "run_id": "redacted-run",
  "undefined_symbols": [
    "F([u])",
    "F(d_uv)",
    "F(d_vu)",
    "F(e_i)",
    "F(u)",
    "F(v)",
    "F(x)",
    "F(y)",
    "G(u,v)",
    "Lambda",
    "N_0",
    "Z_{>0}",
    "a_1",
    "a_i",
    "a_iF(e_j)",
    "a_ie_j",
    "a_it_j",
    "a_j",
    "a_jF(e_i)",
    "a_je_i",
    "a_jt_i",
    "a_k",
    "d_u",
    "d_uv_jF(e_j)",
    "d_v",
    "d_vu_iF(e_i)",
    "e_1",
    "e_i",
    "e_j",
    "e_k",
    "t_i",
    "t_j",
    "u_1",
    "u_i",
    "u_iv_j",
    "u_j",
    "u_k",
    "v_j"
  ],
  "stage": "verification"
}
<!-- hyra:end-body -->
