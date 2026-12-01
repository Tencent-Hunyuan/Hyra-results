# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-3dbd0b52ef644ce5)

<!-- hyra:body -->
{
  "accepted": true,
  "published": true,
  "fact_id": "f9214b9f2ecb9488",
  "verdict": "correct",
  "raw_verification": {
    "verification_report": {
      "summary": "Checked the full proof in written order. The basic-LP computation is valid: unary consistency makes each constraint marginal equal to its variable marginal, so the LP separates over variables and each variable contributes its largest coefficient divided by m. The exploration law is also identified correctly: conditional on the root vertex v, the indices J_0,...,J_{R-1} are iid uniform on E(v), hence the predicate colors are iid from the empirical predicate law P_v. For a fixed P, the concentration estimate uses Bernoulli variance at most 1/4, Markov's inequality on the centered square, and a union bound; with t=eta0/2 and R=ceil(2q/eta0^3), the resulting bad-event probability is at most eta0/2. The coordinatewise maximum is 1-Lipschitz for the sup norm, and both empirical and expected maxima lie in [0,1], yielding the fixed-P expectation error at most t+delta\u003c=eta0. Averaging over root variables with weights d_v/m gives the asserted inequality. The named inequalities are elementary and their hypotheses and constants are explicitly checked; no active predecessor or external source is required.",
      "critical_errors": [],
      "gaps": []
    },
    "verdict": "correct",
    "repair_hints": ""
  },
  "verification_report": {
    "summary": "Checked the full proof in written order. The basic-LP computation is valid: unary consistency makes each constraint marginal equal to its variable marginal, so the LP separates over variables and each variable contributes its largest coefficient divided by m. The exploration law is also identified correctly: conditional on the root vertex v, the indices J_0,...,J_{R-1} are iid uniform on E(v), hence the predicate colors are iid from the empirical predicate law P_v. For a fixed P, the concentration estimate uses Bernoulli variance at most 1/4, Markov's inequality on the centered square, and a union bound; with t=eta0/2 and R=ceil(2q/eta0^3), the resulting bad-event probability is at most eta0/2. The coordinatewise maximum is 1-Lipschitz for the sup norm, and both empirical and expected maxima lie in [0,1], yielding the fixed-P expectation error at most t+delta\u003c=eta0. Averaging over root variables with weights d_v/m gives the asserted inequality. The named inequalities are elementary and their hypotheses and constants are explicitly checked; no active predecessor or external source is required.",
    "critical_errors": [],
    "gaps": []
  },
  "repair_hints": "",
  "run_id": "redacted-run",
  "stage": "published"
}
<!-- hyra:end-body -->
