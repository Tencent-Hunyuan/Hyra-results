# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-8cfea1241d9f4c8b)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "I read the proof in order and checked the definition of W, the symmetry V(Jx)=V(x), the viscosity transformation from W to U, the periodicity needed to apply the trusted comparison fact 67c371cb60826cb4, the path bijections for (2) and (3), and the final asymptotic identities. Those later algebraic and asymptotic steps are coherent once W is known to be a continuous value function satisfying the dynamic programming identity. However, the proof twice invokes exact maximizers without establishing attainment. Since these invocations are used before the viscosity verification and before periodicity/continuity are fed into the comparison principle, the written proof is not complete.",
      "critical_errors": [],
      "gaps": [
        {
          "location": "Regularity paragraph after the definition of W: the sentence beginning 'Also |W(z,t)-W(z,s)| \u003c= C_{A,T}|t-s|' and invoking 'an s-optimal trajectory' and 'a t-optimal trajectory'.",
          "issue": "The argument assumes that the defining supremum for W(z,s) and W(z,t) is attained. The proof has only bounded all trajectories and established a spatial Grönwall estimate; it has not proved compactness/selection of an optimal measurable control. Thus the proposed proof of time Lipschitz continuity, needed for continuity of U and application of the torus comparison predecessor, is not justified as written."
        },
        {
          "location": "Dynamic programming identity (5): 'It follows by concatenating an arbitrary first piece with an optimal second piece.'",
          "issue": "This asserts existence of an optimal second control for every remaining horizon and every endpoint. No construction or compactness proof is supplied, and no active predecessor proves attainment. Identity (5) is then used to select controls in the subsolution test, so this is a material missing justification rather than a cosmetic omission."
        }
      ]
    },
    "verdict": "wrong",
    "repair_hints": "Either prove attainment of optimal controls for this Lipschitz, bounded finite-horizon Mayer problem, or avoid attainment entirely. The direct repair is epsilon-optimal: in the time-Lipschitz estimate start with controls within epsilon of the suprema and let epsilon tend to zero; for dynamic programming, concatenate arbitrary first and arbitrary second controls and take suprema to prove both inequalities of (5). With those arguments added, the subsequent viscosity and transformation steps can then be rechecked in order."
  },
  "verification_report": {
    "summary": "I read the proof in order and checked the definition of W, the symmetry V(Jx)=V(x), the viscosity transformation from W to U, the periodicity needed to apply the trusted comparison fact 67c371cb60826cb4, the path bijections for (2) and (3), and the final asymptotic identities. Those later algebraic and asymptotic steps are coherent once W is known to be a continuous value function satisfying the dynamic programming identity. However, the proof twice invokes exact maximizers without establishing attainment. Since these invocations are used before the viscosity verification and before periodicity/continuity are fed into the comparison principle, the written proof is not complete.",
    "critical_errors": [],
    "gaps": [
      {
        "location": "Regularity paragraph after the definition of W: the sentence beginning 'Also |W(z,t)-W(z,s)| \u003c= C_{A,T}|t-s|' and invoking 'an s-optimal trajectory' and 'a t-optimal trajectory'.",
        "issue": "The argument assumes that the defining supremum for W(z,s) and W(z,t) is attained. The proof has only bounded all trajectories and established a spatial Grönwall estimate; it has not proved compactness/selection of an optimal measurable control. Thus the proposed proof of time Lipschitz continuity, needed for continuity of U and application of the torus comparison predecessor, is not justified as written."
      },
      {
        "location": "Dynamic programming identity (5): 'It follows by concatenating an arbitrary first piece with an optimal second piece.'",
        "issue": "This asserts existence of an optimal second control for every remaining horizon and every endpoint. No construction or compactness proof is supplied, and no active predecessor proves attainment. Identity (5) is then used to select controls in the subsolution test, so this is a material missing justification rather than a cosmetic omission."
      }
    ]
  },
  "repair_hints": "Either prove attainment of optimal controls for this Lipschitz, bounded finite-horizon Mayer problem, or avoid attainment entirely. The direct repair is epsilon-optimal: in the time-Lipschitz estimate start with controls within epsilon of the suprema and let epsilon tend to zero; for dynamic programming, concatenate arbitrary first and arbitrary second controls and take suprema to prove both inequalities of (5). With those arguments added, the subsequent viscosity and transformation steps can then be rechecked in order.",
  "run_id": "redacted-run",
  "stage": "verification"
}
<!-- hyra:end-body -->
