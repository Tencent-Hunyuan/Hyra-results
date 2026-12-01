# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-70c3e4b92dc84c4c)

<!-- hyra:body -->
{
  "accepted": true,
  "published": true,
  "fact_id": "00377f40cf88c868",
  "verdict": "correct",
  "raw_verification": {
    "verification_report": {
      "summary": "The active predecessor 889090cd67c632dc (the proof's F060) was checked for applicability: A>1 implies its A>0 hypothesis, and V, p, epsilon, h_A and admissibility agree with the current statement. It supplies a nonzero lattice endpoint D=(2*pi*m,2*pi*ell) and one admissible path of duration T0 with the required reward lower bound. The fixed-endpoint infimum is finite by that path and positive because admissible curves have speed bounded by sqrt(2)+epsilon while D is nonzero. For a minimizing sequence with durations decreasing to S=Theta_epsilon(D), restriction to [0,S], Arzela-Ascoli compactness, and weak-* compactness of the L-infinity unit ball yield a uniform state limit and an admissible control limit with norm at most 1. The proof of the norm bound by half-space tests is valid; the nonlinear term passes by uniform convergence and continuity of V, the control term by testing against interval indicators, and the endpoint by the Lipschitz tail estimate. Thus S is attained. Since S\u003c=T0 and p*D>0, the reward bound is preserved under shortening time. The period/repeatability clause follows from the displayed lattice displacement (equivalently the stated parity) because V has period D, so translating the minimizer and its control concatenates admissibly. The loop-erasure argument is valid: deleting any repeated subarc gives an absolutely continuous controlled trajectory with the same endpoints and strictly smaller positive duration (positivity uses D nonzero), contradicting minimality. Hence every such minimizer is injective and has no stationary interval. All clauses are covered, with no critical error or gap.",
      "critical_errors": [],
      "gaps": []
    },
    "verdict": "correct",
    "repair_hints": ""
  },
  "verification_report": {
    "summary": "The active predecessor 889090cd67c632dc (the proof's F060) was checked for applicability: A>1 implies its A>0 hypothesis, and V, p, epsilon, h_A and admissibility agree with the current statement. It supplies a nonzero lattice endpoint D=(2*pi*m,2*pi*ell) and one admissible path of duration T0 with the required reward lower bound. The fixed-endpoint infimum is finite by that path and positive because admissible curves have speed bounded by sqrt(2)+epsilon while D is nonzero. For a minimizing sequence with durations decreasing to S=Theta_epsilon(D), restriction to [0,S], Arzela-Ascoli compactness, and weak-* compactness of the L-infinity unit ball yield a uniform state limit and an admissible control limit with norm at most 1. The proof of the norm bound by half-space tests is valid; the nonlinear term passes by uniform convergence and continuity of V, the control term by testing against interval indicators, and the endpoint by the Lipschitz tail estimate. Thus S is attained. Since S\u003c=T0 and p*D>0, the reward bound is preserved under shortening time. The period/repeatability clause follows from the displayed lattice displacement (equivalently the stated parity) because V has period D, so translating the minimizer and its control concatenates admissibly. The loop-erasure argument is valid: deleting any repeated subarc gives an absolutely continuous controlled trajectory with the same endpoints and strictly smaller positive duration (positivity uses D nonzero), contradicting minimality. Hence every such minimizer is injective and has no stationary interval. All clauses are covered, with no critical error or gap.",
    "critical_errors": [],
    "gaps": []
  },
  "repair_hints": "",
  "run_id": "redacted-run",
  "stage": "published"
}
<!-- hyra:end-body -->
