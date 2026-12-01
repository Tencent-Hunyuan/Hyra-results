# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-c63a4cfcc3204e26)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "I checked the proof in written order, including the Poincare setup, boundary consequences from b5e09e587b119a49, the collar from b271ec073c7012b8, the cutoffs, and the Picone identity from f6b2da6683d0f49c. Those predecessor hypotheses match. The written argument nevertheless fails to establish compact embedding: the crucial uniform radial collar tail estimate (6) contains an invalid bound for the term involving F(s). The later total-boundedness step near Z, and the kernel and coercivity arguments that use the resulting compactness, are therefore not justified by the submitted proof.",
      "critical_errors": [
        {
          "location": "Display (6), paragraph beginning 'Let 0\u003cδ\u003cr_*/2. Choose s∈[δ,2δ] ...'",
          "issue": "The selected radius satisfies s^{m-1}F(s)≤L/δ. Multiplying the displayed first term 2F(s)δ^m/m by this bound gives only (2/m)Lδ^{m-1}/s^{m-1}≤CL, because s≥δ. It does not give CδL. Hence the stated proof of the uniform collar tail bound ∫_{ρ_j\u003cδ}|w|²≤C(δ+δ^{2-α})||u||_φ² is invalid at this step. The subsequent Rellich total-boundedness argument for the smooth H_phi-unit ball depends on this uniform tail bound, so compactness into L², and then the kernel and coercivity conclusions relying on compactness, are not established."
        }
      ],
      "gaps": []
    },
    "verdict": "wrong",
    "repair_hints": "Re-prove the radial collar tail estimate before compactness. One possible repair is to choose the reference radius s in a fixed annulus, e.g. [R/2,R] with R=2r_*, instead of [δ,2δ]; then averaging gives F(s)δ^m≤CδL. The Fubini computation must be redone with upper limit s≈R rather than 2δ, yielding an estimate of the required type O(δL)+O(δ^{2-α}A_rad) with an additional harmless O(δA_rad) in codimension one. After supplying a correct uniform tail bound, rerun the total-boundedness, kernel, and coercivity steps."
  },
  "verification_report": {
    "summary": "I checked the proof in written order, including the Poincare setup, boundary consequences from b5e09e587b119a49, the collar from b271ec073c7012b8, the cutoffs, and the Picone identity from f6b2da6683d0f49c. Those predecessor hypotheses match. The written argument nevertheless fails to establish compact embedding: the crucial uniform radial collar tail estimate (6) contains an invalid bound for the term involving F(s). The later total-boundedness step near Z, and the kernel and coercivity arguments that use the resulting compactness, are therefore not justified by the submitted proof.",
    "critical_errors": [
      {
        "location": "Display (6), paragraph beginning 'Let 0\u003cδ\u003cr_*/2. Choose s∈[δ,2δ] ...'",
        "issue": "The selected radius satisfies s^{m-1}F(s)≤L/δ. Multiplying the displayed first term 2F(s)δ^m/m by this bound gives only (2/m)Lδ^{m-1}/s^{m-1}≤CL, because s≥δ. It does not give CδL. Hence the stated proof of the uniform collar tail bound ∫_{ρ_j\u003cδ}|w|²≤C(δ+δ^{2-α})||u||_φ² is invalid at this step. The subsequent Rellich total-boundedness argument for the smooth H_phi-unit ball depends on this uniform tail bound, so compactness into L², and then the kernel and coercivity conclusions relying on compactness, are not established."
      }
    ],
    "gaps": []
  },
  "repair_hints": "Re-prove the radial collar tail estimate before compactness. One possible repair is to choose the reference radius s in a fixed annulus, e.g. [R/2,R] with R=2r_*, instead of [δ,2δ]; then averaging gives F(s)δ^m≤CδL. The Fubini computation must be redone with upper limit s≈R rather than 2δ, yielding an estimate of the required type O(δL)+O(δ^{2-α}A_rad) with an additional harmless O(δA_rad) in codimension one. After supplying a correct uniform tail bound, rerun the total-boundedness, kernel, and coercivity steps.",
  "run_id": "redacted-run",
  "stage": "verification"
}
<!-- hyra:end-body -->
