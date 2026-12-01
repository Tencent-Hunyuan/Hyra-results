# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-e4a9fadad7a04d61)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "I checked the proof in written order. The existence of rational D and B0, the promise for the fallback instance, non-firing of the preliminary tests on source-promised inputs, the polynomial size bounds, the elementary Weyl estimate, correctness on YES and NO instances, and the target inverse-polynomial gap are all substantiated; the named Weyl inequality is proved inline rather than cited as an external theorem. However, the submitted statement itself is not self-contained: after the algorithm it uses P_A in the clause 'so one may take P_A(m)=1' without defining P_A or the condition this polynomial is supposed to satisfy. The proof does not repair that omission. Under the self-contained-statement requirement this is a material gap in the candidate as written.",
      "critical_errors": [],
      "gaps": [
        {
          "location": "Statement, paragraph beginning 'On every source-promised input the fallback tests do not fire.'",
          "issue": "Hard Prohibition P6: statement is not self-contained; the reader cannot determine the hypotheses from the statement alone. The symbol P_A is introduced only by the phrase 'so one may take P_A(m)=1'; no antecedent defines P_A, its quantifier scope, or the property it must satisfy, and the proof neither defines nor verifies that asserted choice."
        }
      ]
    },
    "verdict": "wrong",
    "repair_hints": "Delete the P_A clause if it is not needed. If P_A is intended to be a bound for the inverse common scale, first state that requirement explicitly, e.g. 'a polynomial P_A satisfying 1/alpha(x) \u003c= P_A(|x|) for every source-promised x', and then verify it from S >= 1."
  },
  "verification_report": {
    "summary": "I checked the proof in written order. The existence of rational D and B0, the promise for the fallback instance, non-firing of the preliminary tests on source-promised inputs, the polynomial size bounds, the elementary Weyl estimate, correctness on YES and NO instances, and the target inverse-polynomial gap are all substantiated; the named Weyl inequality is proved inline rather than cited as an external theorem. However, the submitted statement itself is not self-contained: after the algorithm it uses P_A in the clause 'so one may take P_A(m)=1' without defining P_A or the condition this polynomial is supposed to satisfy. The proof does not repair that omission. Under the self-contained-statement requirement this is a material gap in the candidate as written.",
    "critical_errors": [],
    "gaps": [
      {
        "location": "Statement, paragraph beginning 'On every source-promised input the fallback tests do not fire.'",
        "issue": "Hard Prohibition P6: statement is not self-contained; the reader cannot determine the hypotheses from the statement alone. The symbol P_A is introduced only by the phrase 'so one may take P_A(m)=1'; no antecedent defines P_A, its quantifier scope, or the property it must satisfy, and the proof neither defines nor verifies that asserted choice."
      }
    ]
  },
  "repair_hints": "Delete the P_A clause if it is not needed. If P_A is intended to be a bound for the inverse common scale, first state that requirement explicitly, e.g. 'a polynomial P_A satisfying 1/alpha(x) \u003c= P_A(|x|) for every source-promised x', and then verify it from S >= 1.",
  "run_id": "redacted-run",
  "stage": "verification"
}
<!-- hyra:end-body -->
