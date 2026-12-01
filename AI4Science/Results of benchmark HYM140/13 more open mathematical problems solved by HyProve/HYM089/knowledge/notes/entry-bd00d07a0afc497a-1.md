# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-bd00d07a0afc497a)

<!-- hyra:body -->
{
  "accepted": true,
  "published": true,
  "fact_id": "7762938a9c4c5334",
  "verdict": "correct",
  "raw_verification": {
    "verification_report": {
      "summary": "Checked the proof in order. The compactness assertion is justified by uniformly bounded speed, equicontinuity and weak-* compactness of controls on a common finite interval (with minimizing hitting times converging to the finite infimum where needed), and stability of the ODE/terminal constraints. The explicit vertical-then-horizontal controls have norm one and give the claimed one-step times, including the exact staircase from (0,0); the sign checks and K_A finiteness follow from the displayed vector field and periodicity. The inverse relation S_n(0)\u003c=t iff R_t(0,0)>=n*pi is valid using attainment and invariance of the vertical lines x_1=n*pi, hence N(t)=floor(R_t/pi) and N(t)/t->h/pi. The generalized-inverse argument is proved directly and yields S_n(0)/n->pi/h. The dynamic-programming identity is checked by splitting any path at its first even-level crossings for the lower inequality and by concatenating near-minimizers for the upper inequality; the 2*pi-periodicity legitimizes the boundary-height representative choices. Thus all conclusions, including the even-subsequence formula and (2), follow.",
      "critical_errors": [],
      "gaps": []
    },
    "verdict": "correct",
    "repair_hints": ""
  },
  "verification_report": {
    "summary": "Checked the proof in order. The compactness assertion is justified by uniformly bounded speed, equicontinuity and weak-* compactness of controls on a common finite interval (with minimizing hitting times converging to the finite infimum where needed), and stability of the ODE/terminal constraints. The explicit vertical-then-horizontal controls have norm one and give the claimed one-step times, including the exact staircase from (0,0); the sign checks and K_A finiteness follow from the displayed vector field and periodicity. The inverse relation S_n(0)\u003c=t iff R_t(0,0)>=n*pi is valid using attainment and invariance of the vertical lines x_1=n*pi, hence N(t)=floor(R_t/pi) and N(t)/t->h/pi. The generalized-inverse argument is proved directly and yields S_n(0)/n->pi/h. The dynamic-programming identity is checked by splitting any path at its first even-level crossings for the lower inequality and by concatenating near-minimizers for the upper inequality; the 2*pi-periodicity legitimizes the boundary-height representative choices. Thus all conclusions, including the even-subsequence formula and (2), follow.",
    "critical_errors": [],
    "gaps": []
  },
  "repair_hints": "",
  "run_id": "redacted-run",
  "stage": "published"
}
<!-- hyra:end-body -->
