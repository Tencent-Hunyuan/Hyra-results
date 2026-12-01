# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-5a1af2ca1a9a432e)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "I checked the proof in order. The construction of the admissible gamma and eta, the comparison and linearization arguments, the heat-kernel lower bound for h, and the F017 upper bound for P establish the displayed fixed-time divergence of the standalone quotient |h|/p_min. Acceptance fails at the advertised bridge to F032. In the active F032 statement (b293f3ce365e4660), the weighted hypothesis is a limit of a sum of derivative quotients and a term |h|/p_min multiplied by sup |Q_i^eta|; it has no standalone |h|/p_min summand. For the chosen planar eta, Q_i^eta=0 and partial_i v=0, so that product term vanishes. Thus the proved divergence does not falsify F032's antecedent as stated, and the proof gives no estimates for the derivative quotients that actually appear. No fact-review is proposed.",
      "critical_errors": [],
      "gaps": [
        {
          "location": "Final implication paragraph beginning 'Thus the F032 antecedent is not merely difficult but false...'",
          "issue": "The proof moves from (1), divergence of sup |h(t,p,z_1)|/p_min, to falsity of F032's antecedent. F032 (`b293f3ce365e4660`) instead asks for lim_{t to infinity} sup over P of [|partial_i h|/p_min + |partial_N h|/p_min + |partial_i v||partial_N h|/p_min^2 + (|h|/p_min) sup |Q_i^eta|] = 0. With eta identically zero, v is planar, hence partial_i v=0 and Q_i^eta=0; the displayed quotient (1) is therefore not one of the active hypothesis terms. The proof does not show that any of the derivative terms are nonzero or fail to tend to zero, so the conclusion that F032's antecedent is false for these data is an unsupported bridge."
        }
      ]
    },
    "verdict": "wrong",
    "repair_hints": "Either restrict the statement to the proved standalone quotient, or prove the actual F032 hypothesis fails. For the latter, since eta is planar, it suffices to show one derivative quotient fails. A concrete route is to use F017 for the upper bound h(t,0,Z) \u003c= e^{Lambda t} S_N(t)h_0(0,Z), combine it with the existing lower bound at Z-1 and the mean value theorem on [Z-1,Z] to find s with large |partial_z h(t,0,s)|; then use the admissible triple (0,s,Z) with lambda=V(t,Z) and the bound P(t,s) \u003c= e^{Lambda t} g_t(s) to show sup of |partial_N h|/p_min is infinite. Also state F032's exact antecedent or cite its signed fact id in the statement/proof."
  },
  "verification_report": {
    "summary": "I checked the proof in order. The construction of the admissible gamma and eta, the comparison and linearization arguments, the heat-kernel lower bound for h, and the F017 upper bound for P establish the displayed fixed-time divergence of the standalone quotient |h|/p_min. Acceptance fails at the advertised bridge to F032. In the active F032 statement (b293f3ce365e4660), the weighted hypothesis is a limit of a sum of derivative quotients and a term |h|/p_min multiplied by sup |Q_i^eta|; it has no standalone |h|/p_min summand. For the chosen planar eta, Q_i^eta=0 and partial_i v=0, so that product term vanishes. Thus the proved divergence does not falsify F032's antecedent as stated, and the proof gives no estimates for the derivative quotients that actually appear. No fact-review is proposed.",
    "critical_errors": [],
    "gaps": [
      {
        "location": "Final implication paragraph beginning 'Thus the F032 antecedent is not merely difficult but false...'",
        "issue": "The proof moves from (1), divergence of sup |h(t,p,z_1)|/p_min, to falsity of F032's antecedent. F032 (`b293f3ce365e4660`) instead asks for lim_{t to infinity} sup over P of [|partial_i h|/p_min + |partial_N h|/p_min + |partial_i v||partial_N h|/p_min^2 + (|h|/p_min) sup |Q_i^eta|] = 0. With eta identically zero, v is planar, hence partial_i v=0 and Q_i^eta=0; the displayed quotient (1) is therefore not one of the active hypothesis terms. The proof does not show that any of the derivative terms are nonzero or fail to tend to zero, so the conclusion that F032's antecedent is false for these data is an unsupported bridge."
      }
    ]
  },
  "repair_hints": "Either restrict the statement to the proved standalone quotient, or prove the actual F032 hypothesis fails. For the latter, since eta is planar, it suffices to show one derivative quotient fails. A concrete route is to use F017 for the upper bound h(t,0,Z) \u003c= e^{Lambda t} S_N(t)h_0(0,Z), combine it with the existing lower bound at Z-1 and the mean value theorem on [Z-1,Z] to find s with large |partial_z h(t,0,s)|; then use the admissible triple (0,s,Z) with lambda=V(t,Z) and the bound P(t,s) \u003c= e^{Lambda t} g_t(s) to show sup of |partial_N h|/p_min is infinite. Also state F032's exact antecedent or cite its signed fact id in the statement/proof.",
  "run_id": "redacted-run",
  "stage": "verification"
}
<!-- hyra:end-body -->
