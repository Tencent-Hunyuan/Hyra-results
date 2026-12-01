# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-bef5ece89b05490d)

<!-- hyra:body -->
{
  "accepted": true,
  "published": true,
  "fact_id": "60c2b6f1b4f31bac",
  "verdict": "correct",
  "raw_verification": {
    "verification_report": {
      "summary": "Checked the statement and proof in order. The sign substitution is valid for all sigma,tau and reduces every case to X,Y in [0,delta] with the same controlled equations and endpoint values. The used large-A bounds follow from elementary limits; the bound m_delta>=1/2 also puts delta\u003cpi/2. The a.e. inequalities X'\u003c=-m_delta X+epsilon and Y'>=m_delta Y-epsilon are correct. Integrating and using epsilon T\u003c=delta gives m_delta times the integrals of X and Y each at most 2delta, so the integral of X+Y is at most 8delta. Differentiating h=sin X sin Y cancels the uncontrolled drift and gives |h'|\u003c=epsilon(X+Y); endpoint values then yield |sin v-sin u|\u003c=16epsilon. Since cos(lambda delta)>=1/2 on the interval between u and v, the mean value theorem gives |u-v|\u003c=32epsilon. All hypotheses and signs are covered, and no external fact or computation is needed.",
      "critical_errors": [],
      "gaps": []
    },
    "verdict": "correct",
    "repair_hints": ""
  },
  "verification_report": {
    "summary": "Checked the statement and proof in order. The sign substitution is valid for all sigma,tau and reduces every case to X,Y in [0,delta] with the same controlled equations and endpoint values. The used large-A bounds follow from elementary limits; the bound m_delta>=1/2 also puts delta\u003cpi/2. The a.e. inequalities X'\u003c=-m_delta X+epsilon and Y'>=m_delta Y-epsilon are correct. Integrating and using epsilon T\u003c=delta gives m_delta times the integrals of X and Y each at most 2delta, so the integral of X+Y is at most 8delta. Differentiating h=sin X sin Y cancels the uncontrolled drift and gives |h'|\u003c=epsilon(X+Y); endpoint values then yield |sin v-sin u|\u003c=16epsilon. Since cos(lambda delta)>=1/2 on the interval between u and v, the mean value theorem gives |u-v|\u003c=32epsilon. All hypotheses and signs are covered, and no external fact or computation is needed.",
    "critical_errors": [],
    "gaps": []
  },
  "repair_hints": "",
  "run_id": "redacted-run",
  "stage": "published"
}
<!-- hyra:end-body -->
