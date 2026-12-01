# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-f90afea68e254d19)

<!-- hyra:body -->
{
  "accepted": true,
  "published": true,
  "fact_id": "4c7c0df97e09193b",
  "verdict": "correct",
  "raw_verification": {
    "verification_report": {
      "summary": "I checked the proof in written order. Predecessor 65e34aa1baf8e209 applies to the stated admissible datum and gives existence and branch description for the radial boundary value F; predecessor 15264306edcec71b gives the corresponding radial derivative value D; predecessor 7db9e9900291b79a gives continuity, finiteness, attainment and branch/log-choice independence of both boundary norms. The only conditional input to the bridge fact 45ae6bc4fc8f45e9 is RNC003. The proof verifies RNC003 correctly: for each quantified instance and each zeta avoiding all roots, w_j=alpha_j/zeta satisfies w_j != 1 and |w_j|>=1, so Re((w_j+1)/(w_j-1))=(|w_j|^2-1)/|w_j-1|^2>=0; the weights in RNC003 have r_j>=1, min r_j=1 and Qr_j a positive integer, exactly the hypotheses of 38b4f19655a63728. That predecessor then yields precisely the polar-ellipse supremum inequality required by RNC003, with the same definition of bar x. The additional restrictions in RNC003 are unnecessary for this application and therefore do not obstruct its universal proof. With RNC003 discharged by a signed fact, bridge fact 45ae6bc4fc8f45e9 applies to every datum in the present theorem and yields the asserted Bernstein inequality and equality characterization. The final exterior-root strict formulation is an immediate logical consequence of the non-strict inequality, the equality iff condition, and |a_k|>=1. No citation to the problem text, vague appeal to an unnamed result, undischarged conditional premise, or external reference is used.",
      "critical_errors": [],
      "gaps": []
    },
    "verdict": "correct",
    "repair_hints": ""
  },
  "verification_report": {
    "summary": "I checked the proof in written order. Predecessor 65e34aa1baf8e209 applies to the stated admissible datum and gives existence and branch description for the radial boundary value F; predecessor 15264306edcec71b gives the corresponding radial derivative value D; predecessor 7db9e9900291b79a gives continuity, finiteness, attainment and branch/log-choice independence of both boundary norms. The only conditional input to the bridge fact 45ae6bc4fc8f45e9 is RNC003. The proof verifies RNC003 correctly: for each quantified instance and each zeta avoiding all roots, w_j=alpha_j/zeta satisfies w_j != 1 and |w_j|>=1, so Re((w_j+1)/(w_j-1))=(|w_j|^2-1)/|w_j-1|^2>=0; the weights in RNC003 have r_j>=1, min r_j=1 and Qr_j a positive integer, exactly the hypotheses of 38b4f19655a63728. That predecessor then yields precisely the polar-ellipse supremum inequality required by RNC003, with the same definition of bar x. The additional restrictions in RNC003 are unnecessary for this application and therefore do not obstruct its universal proof. With RNC003 discharged by a signed fact, bridge fact 45ae6bc4fc8f45e9 applies to every datum in the present theorem and yields the asserted Bernstein inequality and equality characterization. The final exterior-root strict formulation is an immediate logical consequence of the non-strict inequality, the equality iff condition, and |a_k|>=1. No citation to the problem text, vague appeal to an unnamed result, undischarged conditional premise, or external reference is used.",
    "critical_errors": [],
    "gaps": []
  },
  "repair_hints": "",
  "run_id": "redacted-run",
  "undefined_symbols": [
    "D(\\zeta)",
    "P(z)",
    "Qr_j",
    "Z_{>0}",
    "a_1",
    "a_N",
    "a_j",
    "a_k",
    "alpha",
    "ms_k",
    "r_1",
    "r_K",
    "r_j",
    "s_1",
    "s_N",
    "s_k",
    "w_j",
    "w_j+1",
    "x_1",
    "x_K",
    "x_j",
    "{S}"
  ],
  "stage": "published"
}
<!-- hyra:end-body -->
