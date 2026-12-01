# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-81a7e7ebb9994c2b)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "I checked the parameter choices, change of variables, construction of the constant-control orbit, conserved quantity, implicit curve, time upper bound, comparison-function lower bound, and the estimate for L_delta-I_{epsilon,delta}. The quantitative argument for the signed edge passage is sound at the level of the main estimates. However, the submitted proof is not acceptable as written: it makes a false strict endpoint assertion in the allowed degenerate case W=0, and the proof does not establish the final sentence of the Statement about all translated/reflected/swapped edge variants. These defects do not show the displayed bounds are false, but they leave the Markdown proof text incomplete/incorrect under the required zero-findings rule.",
      "critical_errors": [
        {
          "location": "Upper-bound construction, paragraph beginning 'Let M_0 be the common endpoint value', specifically the two claims 'with equality only at y=pi-delta' and 'with equality only at y=delta'.",
          "issue": "These strict 'only' claims are false in the permitted boundary case W=w_-+w_+=0. The proof itself instructs one to take c=0 and q=1 when W=0; then w_-=w_+=0, M_0=0, and both displayed differences M(-w_-,y)-M_0 and M(w_+,y)-M_0 reduce identically to 0 for every y in [delta,pi-delta]. Thus the paragraph is not valid uniformly over the cases it says it covers. The construction is repairable by separating W=0 before making strict endpoint statements, but the proof as submitted contains this concrete false assertion."
        }
      ],
      "gaps": [
        {
          "location": "Statement, final sentence beginning 'Translations by multiples of pi in x_1 and x_2, together with the time-reversing symmetry ... and sign reflections, give the corresponding edge variants as reversed admissible paths.'",
          "issue": "This is an additional claimed conclusion about edge variants, but the proof provides no verification of the relevant invariance/anti-invariance identities for V under translations, sign reflections, and coordinate swap, nor of how controls and time orientation transform. Consequently the submitted proof establishes the quantitative estimate for the single displayed downward vertical edge, but not this final variant assertion."
        }
      ]
    },
    "verdict": "wrong",
    "repair_hints": "Repair the W=0 case explicitly: either take u(y)=0 directly and skip the strict endpoint sentences, or state them only under the already-established implication W>0 => c in (0,1). For the final variant sentence, either remove it from the theorem statement if it is only commentary, or add a short verification: for each listed affine isometry g, compute V(gx)=sigma Dg V(x) with sigma in {+1,-1}; when sigma=+1 transport controls by Dg, and when sigma=-1 reverse time and use control -Dg a(T-t), checking that the rectangle and port endpoints are sent to the claimed variant. Then restate the main conclusion unchanged."
  },
  "verification_report": {
    "summary": "I checked the parameter choices, change of variables, construction of the constant-control orbit, conserved quantity, implicit curve, time upper bound, comparison-function lower bound, and the estimate for L_delta-I_{epsilon,delta}. The quantitative argument for the signed edge passage is sound at the level of the main estimates. However, the submitted proof is not acceptable as written: it makes a false strict endpoint assertion in the allowed degenerate case W=0, and the proof does not establish the final sentence of the Statement about all translated/reflected/swapped edge variants. These defects do not show the displayed bounds are false, but they leave the Markdown proof text incomplete/incorrect under the required zero-findings rule.",
    "critical_errors": [
      {
        "location": "Upper-bound construction, paragraph beginning 'Let M_0 be the common endpoint value', specifically the two claims 'with equality only at y=pi-delta' and 'with equality only at y=delta'.",
        "issue": "These strict 'only' claims are false in the permitted boundary case W=w_-+w_+=0. The proof itself instructs one to take c=0 and q=1 when W=0; then w_-=w_+=0, M_0=0, and both displayed differences M(-w_-,y)-M_0 and M(w_+,y)-M_0 reduce identically to 0 for every y in [delta,pi-delta]. Thus the paragraph is not valid uniformly over the cases it says it covers. The construction is repairable by separating W=0 before making strict endpoint statements, but the proof as submitted contains this concrete false assertion."
      }
    ],
    "gaps": [
      {
        "location": "Statement, final sentence beginning 'Translations by multiples of pi in x_1 and x_2, together with the time-reversing symmetry ... and sign reflections, give the corresponding edge variants as reversed admissible paths.'",
        "issue": "This is an additional claimed conclusion about edge variants, but the proof provides no verification of the relevant invariance/anti-invariance identities for V under translations, sign reflections, and coordinate swap, nor of how controls and time orientation transform. Consequently the submitted proof establishes the quantitative estimate for the single displayed downward vertical edge, but not this final variant assertion."
      }
    ]
  },
  "repair_hints": "Repair the W=0 case explicitly: either take u(y)=0 directly and skip the strict endpoint sentences, or state them only under the already-established implication W>0 => c in (0,1). For the final variant sentence, either remove it from the theorem statement if it is only commentary, or add a short verification: for each listed affine isometry g, compute V(gx)=sigma Dg V(x) with sigma in {+1,-1}; when sigma=+1 transport controls by Dg, and when sigma=-1 reverse time and use control -Dg a(T-t), checking that the rectangle and port endpoints are sent to the claimed variant. Then restate the main conclusion unchanged.",
  "run_id": "redacted-run",
  "stage": "verification"
}
<!-- hyra:end-body -->
