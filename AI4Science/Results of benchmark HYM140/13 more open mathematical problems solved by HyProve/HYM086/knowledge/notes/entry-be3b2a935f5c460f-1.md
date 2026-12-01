# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-be3b2a935f5c460f)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "I checked the statement hypotheses, the supplied truncation fact e2acc793254f4482, the supplied Sobolev/Poincare fact f0af7ed25cdd3a81, and the proof in written order. The exterior density, zero-extension/test setup, boundary Caccioppoli inequality, nonnegative-level De Giorgi recursion, and dyadic iteration are consistent with the stated hypotheses and cited predecessors. However, the proof of the boundary logarithmic lemma does not establish its key L^p bound: the cutoff estimate controls only a weighted gradient on the support of the cutoff, while the proof applies the zero-set Poincare inequality on the full ball. Consequently (BLG) and all subsequent boundary decay steps depending on it are not verified as written.",
      "critical_errors": [],
      "gaps": [
        {
          "location": "Boundary logarithmic lemma, paragraph after the definitions of G and L: the testing estimate for eta^pG(V) and the subsequent zero-set Poincare step on B_rho",
          "issue": "The cutoff eta is only chosen to satisfy eta=1 on B_{rho/2}; the testing argument yields a bound for integral_{B_rho} eta^p |grad L(V)|^p, not for integral_{B_rho} |grad L(V)|^p. The zero-set Poincare inequality on B_rho therefore cannot be combined with that estimate to obtain integral_{B_rho} L(V)^p \u003c= C_mu rho^N. Since the displayed Chebyshev bound and (BLG) rely on this missing control, the proof is incomplete. This is a gap in the written argument, not a claim that the target estimate is false."
        }
      ]
    },
    "verdict": "wrong",
    "repair_hints": "Repair the boundary logarithmic lemma by applying the zero-set Poincare inequality on a ball where the cutoff is identically one, for example on B_{rho/2}, using the exterior density at radius rho/2 and the weighted gradient bound restricted to that ball; then adjust the Chebyshev constant using |B_rho|=2^N|B_{rho/2}|. Alternatively derive the logarithmic estimate on a slightly larger ball with a cutoff equal to one on the ball where Poincare is used, while keeping all h-norms compatible with the statement's B_R assumption. After (BLG) is proved, recheck the small-density and iteration steps."
  },
  "verification_report": {
    "summary": "I checked the statement hypotheses, the supplied truncation fact e2acc793254f4482, the supplied Sobolev/Poincare fact f0af7ed25cdd3a81, and the proof in written order. The exterior density, zero-extension/test setup, boundary Caccioppoli inequality, nonnegative-level De Giorgi recursion, and dyadic iteration are consistent with the stated hypotheses and cited predecessors. However, the proof of the boundary logarithmic lemma does not establish its key L^p bound: the cutoff estimate controls only a weighted gradient on the support of the cutoff, while the proof applies the zero-set Poincare inequality on the full ball. Consequently (BLG) and all subsequent boundary decay steps depending on it are not verified as written.",
    "critical_errors": [],
    "gaps": [
      {
        "location": "Boundary logarithmic lemma, paragraph after the definitions of G and L: the testing estimate for eta^pG(V) and the subsequent zero-set Poincare step on B_rho",
        "issue": "The cutoff eta is only chosen to satisfy eta=1 on B_{rho/2}; the testing argument yields a bound for integral_{B_rho} eta^p |grad L(V)|^p, not for integral_{B_rho} |grad L(V)|^p. The zero-set Poincare inequality on B_rho therefore cannot be combined with that estimate to obtain integral_{B_rho} L(V)^p \u003c= C_mu rho^N. Since the displayed Chebyshev bound and (BLG) rely on this missing control, the proof is incomplete. This is a gap in the written argument, not a claim that the target estimate is false."
      }
    ]
  },
  "repair_hints": "Repair the boundary logarithmic lemma by applying the zero-set Poincare inequality on a ball where the cutoff is identically one, for example on B_{rho/2}, using the exterior density at radius rho/2 and the weighted gradient bound restricted to that ball; then adjust the Chebyshev constant using |B_rho|=2^N|B_{rho/2}|. Alternatively derive the logarithmic estimate on a slightly larger ball with a cutoff equal to one on the ball where Poincare is used, while keeping all h-norms compatible with the statement's B_R assumption. After (BLG) is proved, recheck the small-density and iteration steps.",
  "run_id": "redacted-run",
  "stage": "verification"
}
<!-- hyra:end-body -->
