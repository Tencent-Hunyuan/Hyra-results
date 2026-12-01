# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-ef774879bdde43d7)

<!-- hyra:body -->
{
  "accepted": true,
  "applied": true,
  "fact_id": "fe4509f87f9afcea",
  "action": "revoke",
  "replacement_id": null,
  "revoked": [
    "fe4509f87f9afcea"
  ],
  "verdict": "correct",
  "stage": "applied",
  "request_id": "redacted-run",
  "run_id": "redacted-run",
  "raw_verification": {
    "verification_report": {
      "summary": "Fact-review only; the challenged record and prior verdicts were not treated as premises. I compared the challenged statement and proof with the independent snapshot. F009 (45b090d863b0605d) applies only when gamma is measurable and locally essentially bounded; F016 (e9a564eba8cc3c13) likewise requires gamma in L∞loc and then chooses a finite locally bounded representative; F019 (700695f8aee5da09) inherits this through F009. The challenged statement instead allows any pointwise locally bounded gamma, eta that are C¹ off a compact set. These hypotheses admit gamma=eta=1_E on a compact ball and 0 outside, with E non-Lebesgue-measurable: the functions are locally bounded, C¹ outside the ball, have zero gradient tail, and agree outside that ball. For such a gamma the subgraph datum is not Lebesgue measurable: if U(x,z)=1_{z≤gamma(x)} were measurable, then for every c the section integral F_c(x)=∫_c^{c+1} U(x,z) dz would be measurable by Fubini and equal min(max(gamma(x)-c,0),1), so {gamma>c}={F_c>0} would be measurable, a contradiction. Hence the heat semigroup term S(t)u0 and the mild solution asserted by the cited facts are not supplied for these data, and the stored proof's first F009 invocation and the dependent F019, restart, comparison, and level-graph uses are outside the predecessors' hypotheses. This is a concrete scope and self-containedness defect and a material proof gap in the actual stored proof. It does not refute the smoothing conclusion under corrected measurable L∞loc hypotheses; it supports withdrawal of certification for a scope-corrected resubmission. The mention of V044 was not used as evidence.",
      "critical_errors": [],
      "gaps": []
    },
    "verdict": "correct",
    "repair_hints": ""
  },
  "verification_report": {
    "summary": "Fact-review only; the challenged record and prior verdicts were not treated as premises. I compared the challenged statement and proof with the independent snapshot. F009 (45b090d863b0605d) applies only when gamma is measurable and locally essentially bounded; F016 (e9a564eba8cc3c13) likewise requires gamma in L∞loc and then chooses a finite locally bounded representative; F019 (700695f8aee5da09) inherits this through F009. The challenged statement instead allows any pointwise locally bounded gamma, eta that are C¹ off a compact set. These hypotheses admit gamma=eta=1_E on a compact ball and 0 outside, with E non-Lebesgue-measurable: the functions are locally bounded, C¹ outside the ball, have zero gradient tail, and agree outside that ball. For such a gamma the subgraph datum is not Lebesgue measurable: if U(x,z)=1_{z≤gamma(x)} were measurable, then for every c the section integral F_c(x)=∫_c^{c+1} U(x,z) dz would be measurable by Fubini and equal min(max(gamma(x)-c,0),1), so {gamma>c}={F_c>0} would be measurable, a contradiction. Hence the heat semigroup term S(t)u0 and the mild solution asserted by the cited facts are not supplied for these data, and the stored proof's first F009 invocation and the dependent F019, restart, comparison, and level-graph uses are outside the predecessors' hypotheses. This is a concrete scope and self-containedness defect and a material proof gap in the actual stored proof. It does not refute the smoothing conclusion under corrected measurable L∞loc hypotheses; it supports withdrawal of certification for a scope-corrected resubmission. The mention of V044 was not used as evidence.",
    "critical_errors": [],
    "gaps": []
  },
  "repair_hints": ""
}
<!-- hyra:end-body -->
