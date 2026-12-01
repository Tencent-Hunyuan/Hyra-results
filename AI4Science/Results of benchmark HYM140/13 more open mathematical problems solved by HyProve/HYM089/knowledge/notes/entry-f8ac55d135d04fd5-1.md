# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-f8ac55d135d04fd5)

<!-- hyra:body -->
{
  "accepted": true,
  "published": true,
  "fact_id": "1880b5b44c67a88d",
  "verdict": "correct",
  "raw_verification": {
    "verification_report": {
      "summary": "The proof is correct. I checked the hypotheses and use of F033, F018 and F012: F033 identifies the original effective Hamiltonian for p=e1 with F018's reward speed, and F012's integral formula is used only for A>1. The constructed U_epsilon is C1 and 2pi-quasiperiodic; the displayed substitution for the controlled Hamiltonian is exact. The outer scalar choice is admissible for s>=5epsilon by the two sign cases and the stated numerical margin. The lower scaled choices are admissible for 0\u003c=u\u003c=6 because the epsilon=0 Hamiltonian is bounded by 1-eta0 and, using the standing relation s=epsilon*u\u003c=1, the positive-epsilon error is at most 50epsilon^2\u003ceta0/2 for epsilon\u003c=1/250. Convexity in m handles the 5\u003c=u\u003c=6 interpolation. Along rescaled trajectories this gives dU/dt\u003c=1, hence AK_A>=sigma+W(z)-W(y). For every m-step chain the lower bound telescopes; taking the infimum and using W>=W(0) gives AS_2m>=m sigma, and F018 then yields B_A=A tau_A-2L>=sigma/2-2L. The sigma estimate was checked: the limiting lower quantity g equals B-((1-q)log7+qlog4-qI), the formula for I is correct, and the displayed elementary bounds prove g>1901/14000>1/8, so eventually sigma>=D0+1/2. With D0=2J_A and the verified lower bound J_A>=2L+2log2-2A^-2, the required inequality follows for all sufficiently large A. No critical errors or material gaps were found.",
      "critical_errors": [],
      "gaps": []
    },
    "verdict": "correct",
    "repair_hints": ""
  },
  "verification_report": {
    "summary": "The proof is correct. I checked the hypotheses and use of F033, F018 and F012: F033 identifies the original effective Hamiltonian for p=e1 with F018's reward speed, and F012's integral formula is used only for A>1. The constructed U_epsilon is C1 and 2pi-quasiperiodic; the displayed substitution for the controlled Hamiltonian is exact. The outer scalar choice is admissible for s>=5epsilon by the two sign cases and the stated numerical margin. The lower scaled choices are admissible for 0\u003c=u\u003c=6 because the epsilon=0 Hamiltonian is bounded by 1-eta0 and, using the standing relation s=epsilon*u\u003c=1, the positive-epsilon error is at most 50epsilon^2\u003ceta0/2 for epsilon\u003c=1/250. Convexity in m handles the 5\u003c=u\u003c=6 interpolation. Along rescaled trajectories this gives dU/dt\u003c=1, hence AK_A>=sigma+W(z)-W(y). For every m-step chain the lower bound telescopes; taking the infimum and using W>=W(0) gives AS_2m>=m sigma, and F018 then yields B_A=A tau_A-2L>=sigma/2-2L. The sigma estimate was checked: the limiting lower quantity g equals B-((1-q)log7+qlog4-qI), the formula for I is correct, and the displayed elementary bounds prove g>1901/14000>1/8, so eventually sigma>=D0+1/2. With D0=2J_A and the verified lower bound J_A>=2L+2log2-2A^-2, the required inequality follows for all sufficiently large A. No critical errors or material gaps were found.",
    "critical_errors": [],
    "gaps": []
  },
  "repair_hints": "",
  "run_id": "redacted-run",
  "stage": "published"
}
<!-- hyra:end-body -->
