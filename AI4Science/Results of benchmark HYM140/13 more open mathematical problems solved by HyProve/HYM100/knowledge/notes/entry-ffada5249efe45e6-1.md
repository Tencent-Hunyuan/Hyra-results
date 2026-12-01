# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-ffada5249efe45e6)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "The elementary parts were checked in order: Lambda is contained in Eq_a, which gives the positive degree homomorphism and the stated quotient properties; the substitution map T is well defined and has degree multiplied by r; the displayed expansion and the three replacements verify that every defining pair of Lambda is sent to a Lambda-related pair, including the cases where some displayed summands are zero under the stated omission convention; and the non-power argument correctly forces s=r from any coordinate j different from i and then contradicts (t,r e_i) not in Lambda. No external theorem is used. However, the final implication from Theta_a not contained in Lambda_a to a pure-versus-nonpure witness is not established.",
      "critical_errors": [],
      "gaps": [
        {
          "location": "Final paragraph, sentence beginning 'At least one member of this pair is pure.'",
          "issue": "The previous sentence only yields some generator pair (u,v) of G with (u,v) not in Lambda_a. Membership in G says only that w(u)=w(v)=h for some h in H_a. It does not say that one of the chosen vectors u or v is pure, and no argument is given that the non-Lambda witness can be chosen with a pure member. Consequently the subsequent choice of the other member as t and the pure member as r e_i is unsupported by the proof as written."
        }
      ]
    },
    "verdict": "wrong",
    "repair_hints": "After obtaining (u,v) in G with (u,v) not in Lambda_a at common degree h, choose a pure vector p=r e_i with w(p)=h, which exists because h is in H_a. If both (u,p) and (v,p) lay in Lambda_a, transitivity (with symmetry) would imply (u,v) in Lambda_a. Hence at least one of (u,p), (v,p) is outside Lambda_a and has a pure member; call the other member t and apply the already-proved precise assertion. Add this transitivity step instead of asserting purity of one member of the original witness."
  },
  "verification_report": {
    "summary": "The elementary parts were checked in order: Lambda is contained in Eq_a, which gives the positive degree homomorphism and the stated quotient properties; the substitution map T is well defined and has degree multiplied by r; the displayed expansion and the three replacements verify that every defining pair of Lambda is sent to a Lambda-related pair, including the cases where some displayed summands are zero under the stated omission convention; and the non-power argument correctly forces s=r from any coordinate j different from i and then contradicts (t,r e_i) not in Lambda. No external theorem is used. However, the final implication from Theta_a not contained in Lambda_a to a pure-versus-nonpure witness is not established.",
    "critical_errors": [],
    "gaps": [
      {
        "location": "Final paragraph, sentence beginning 'At least one member of this pair is pure.'",
        "issue": "The previous sentence only yields some generator pair (u,v) of G with (u,v) not in Lambda_a. Membership in G says only that w(u)=w(v)=h for some h in H_a. It does not say that one of the chosen vectors u or v is pure, and no argument is given that the non-Lambda witness can be chosen with a pure member. Consequently the subsequent choice of the other member as t and the pure member as r e_i is unsupported by the proof as written."
      }
    ]
  },
  "repair_hints": "After obtaining (u,v) in G with (u,v) not in Lambda_a at common degree h, choose a pure vector p=r e_i with w(p)=h, which exists because h is in H_a. If both (u,p) and (v,p) lay in Lambda_a, transitivity (with symmetry) would imply (u,v) in Lambda_a. Hence at least one of (u,p), (v,p) is outside Lambda_a and has a pure member; call the other member t and apply the already-proved precise assertion. Add this transitivity step instead of asserting purity of one member of the original witness.",
  "run_id": "redacted-run",
  "undefined_symbols": [
    "Au_1+w(U)",
    "Au_1v_1t",
    "Au_1v_1t+w(U)",
    "Au_1v_1t+w(V)",
    "Av_1+w(V)",
    "H_a",
    "Lambda",
    "N_0",
    "N_{>0}",
    "Nu_1V",
    "Nv_1U",
    "T(P)",
    "T([e_j])",
    "T([u])",
    "T(c)",
    "T(e_1)",
    "T(e_i)",
    "T(e_j)",
    "T(p)",
    "T(p+c)",
    "T(q)",
    "T(q+c)",
    "T(u)",
    "T(v)",
    "T(z)",
    "Theta",
    "Z_{>0}",
    "a_1",
    "a_i",
    "a_j",
    "a_ju_j",
    "a_k",
    "e_1",
    "e_i",
    "e_j",
    "u_1",
    "u_1e_1+U",
    "u_1t",
    "u_1t+Nv_1U+r",
    "u_1t+rU",
    "v_1",
    "v_1e_1+V",
    "v_1t",
    "v_1t+Nu_1V+r",
    "v_1t+rV"
  ],
  "stage": "verification"
}
<!-- hyra:end-body -->
