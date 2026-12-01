# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-f62ff469ed7145fe)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "I checked the cited predecessor 91dd6c17d565f59e: under its explicit front hypotheses it supplies exactly the necessary inequalities f'(1)≤0 and f'(0)≤c^2/4. I independently audited the attainability construction: the choices of A and B satisfy the required endpoint slope equations; the polynomial V is positive on (0,1) with the stated endpoint asymptotics; H is a C∞ increasing diffeomorphism onto R; φ(z)=H^{-1}(-z) satisfies φ'=-V(φ), the ODE φ''+cφ'+f(φ)=0, and the two limits; and the endpoint derivative computations give f'(0)=b and f'(1)=a. Under the intended interpretation that 'front' includes the traveling-wave ODE, no further mathematical defect was found. However, the submitted statement itself never states that defining equation or its sign convention. Hence the central hypothesis used by the predecessor and by the proof is not determinable from the statement alone, so the candidate cannot be certified as correct in the required self-contained form.",
      "critical_errors": [],
      "gaps": [
        {
          "location": "Statement, first sentence: hypothesis 'that a C^2 front φ with speed c>0, 0\u003cφ\u003c1, φ(-∞)=1, φ(+∞)=0 exists'",
          "issue": "Hard Prohibition P6: statement is not self-contained; the reader cannot determine the hypotheses from the statement alone. The statement does not include the traveling-wave equation φ''+cφ'+f(φ)=0 (nor the sign convention by which speed c produces this equation), although that equation is essential both for the cited predecessor and for the claimed necessity. Without this explicit hypothesis the statement could be read as merely assuming a C² heteroclinic profile, for which the claimed endpoint restrictions would not follow."
        }
      ]
    },
    "verdict": "wrong",
    "repair_hints": "Restate the theorem with the full front hypothesis explicitly: for each c>0 assume f∈C^1([0,1]), f(0)=f(1)=0, and there exists φ∈C^2(R) satisfying φ''+cφ'+f(φ)=0 on R, 0\u003cφ\u003c1, lim_{z->-∞}φ(z)=1 and lim_{z->+∞}φ(z)=0. With this repair, predecessor 91dd6c17d565f59e gives necessity and the provided construction verifies every pair (a,b) with a≤0 and b≤c^2/4, so the intended characterization and consequences follow."
  },
  "verification_report": {
    "summary": "I checked the cited predecessor 91dd6c17d565f59e: under its explicit front hypotheses it supplies exactly the necessary inequalities f'(1)≤0 and f'(0)≤c^2/4. I independently audited the attainability construction: the choices of A and B satisfy the required endpoint slope equations; the polynomial V is positive on (0,1) with the stated endpoint asymptotics; H is a C∞ increasing diffeomorphism onto R; φ(z)=H^{-1}(-z) satisfies φ'=-V(φ), the ODE φ''+cφ'+f(φ)=0, and the two limits; and the endpoint derivative computations give f'(0)=b and f'(1)=a. Under the intended interpretation that 'front' includes the traveling-wave ODE, no further mathematical defect was found. However, the submitted statement itself never states that defining equation or its sign convention. Hence the central hypothesis used by the predecessor and by the proof is not determinable from the statement alone, so the candidate cannot be certified as correct in the required self-contained form.",
    "critical_errors": [],
    "gaps": [
      {
        "location": "Statement, first sentence: hypothesis 'that a C^2 front φ with speed c>0, 0\u003cφ\u003c1, φ(-∞)=1, φ(+∞)=0 exists'",
        "issue": "Hard Prohibition P6: statement is not self-contained; the reader cannot determine the hypotheses from the statement alone. The statement does not include the traveling-wave equation φ''+cφ'+f(φ)=0 (nor the sign convention by which speed c produces this equation), although that equation is essential both for the cited predecessor and for the claimed necessity. Without this explicit hypothesis the statement could be read as merely assuming a C² heteroclinic profile, for which the claimed endpoint restrictions would not follow."
      }
    ]
  },
  "repair_hints": "Restate the theorem with the full front hypothesis explicitly: for each c>0 assume f∈C^1([0,1]), f(0)=f(1)=0, and there exists φ∈C^2(R) satisfying φ''+cφ'+f(φ)=0 on R, 0\u003cφ\u003c1, lim_{z->-∞}φ(z)=1 and lim_{z->+∞}φ(z)=0. With this repair, predecessor 91dd6c17d565f59e gives necessity and the provided construction verifies every pair (a,b) with a≤0 and b≤c^2/4, so the intended characterization and consequences follow.",
  "run_id": "redacted-run",
  "stage": "verification"
}
<!-- hyra:end-body -->
