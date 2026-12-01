# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-5a1d512b5a414ebd)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "The algebraic and analytic arguments inside the submitted text were checked in order: the principal-branch and continuous-extension claims, the coefficientwise reciprocal transform and inverse, the product formula over zeros, the pointwise identity including z=w=1, and the finite-dimensional compactness proof of attainment for M_n are all valid. However the final conclusion refers to the minimum in the 'original monic problem' without defining that minimization in the submitted statement. Since the proof also speaks of two displayed minima while only M_n is displayed, the equality and minimizer correspondence with the monic side are not determined by the submitted candidate text alone. This is a self-containedness gap rather than a detected contradiction in the checked algebra.",
      "critical_errors": [],
      "gaps": [
        {
          "location": "Statement, final sentence beginning 'Consequently the minimum in the original monic problem ...'",
          "issue": "Hard Prohibition P6: statement is not self-contained; the reader cannot determine the hypotheses from the statement alone. The phrase \"the original monic problem\" depends on outside problem text; the monic minimax over monic degree-n p of max over z in T of |z-1|^s |p(z)| is not displayed or defined in the submitted statement, so the asserted equality and minimizer correspondence have no determinate conclusion from the candidate alone."
        },
        {
          "location": "Proof, final paragraph beginning 'It remains to justify that the two displayed minima are attained.'",
          "issue": "Only the minimum defining M_n is displayed in the submitted statement and proof. The reference to a second displayed minimum assumes an external formulation; even though the preceding bijection and pointwise identity would suffice after the objective is explicitly defined, that final transfer is not tied to a displayed monic objective in the submitted text."
        }
      ]
    },
    "verdict": "wrong",
    "repair_hints": "Replace the reference to the original monic problem by an explicit definition, for example A_n := min over monic degree-n p of max over z in T of |z-1|^s |p(z)|. Then add one explicit line that for G=R_n(p), max over z in T of |z-1|^s |p(z)| equals N(G), since z maps bijectively to w=1/z on T, and conclude equality of values and minimizer correspondence via the already proved bijection. Avoid saying 'two displayed minima' unless both minima are actually displayed."
  },
  "verification_report": {
    "summary": "The algebraic and analytic arguments inside the submitted text were checked in order: the principal-branch and continuous-extension claims, the coefficientwise reciprocal transform and inverse, the product formula over zeros, the pointwise identity including z=w=1, and the finite-dimensional compactness proof of attainment for M_n are all valid. However the final conclusion refers to the minimum in the 'original monic problem' without defining that minimization in the submitted statement. Since the proof also speaks of two displayed minima while only M_n is displayed, the equality and minimizer correspondence with the monic side are not determined by the submitted candidate text alone. This is a self-containedness gap rather than a detected contradiction in the checked algebra.",
    "critical_errors": [],
    "gaps": [
      {
        "location": "Statement, final sentence beginning 'Consequently the minimum in the original monic problem ...'",
        "issue": "Hard Prohibition P6: statement is not self-contained; the reader cannot determine the hypotheses from the statement alone. The phrase \"the original monic problem\" depends on outside problem text; the monic minimax over monic degree-n p of max over z in T of |z-1|^s |p(z)| is not displayed or defined in the submitted statement, so the asserted equality and minimizer correspondence have no determinate conclusion from the candidate alone."
      },
      {
        "location": "Proof, final paragraph beginning 'It remains to justify that the two displayed minima are attained.'",
        "issue": "Only the minimum defining M_n is displayed in the submitted statement and proof. The reference to a second displayed minimum assumes an external formulation; even though the preceding bijection and pointwise identity would suffice after the objective is explicitly defined, that final transfer is not tied to a displayed monic objective in the submitted text."
      }
    ]
  },
  "repair_hints": "Replace the reference to the original monic problem by an explicit definition, for example A_n := min over monic degree-n p of max over z in T of |z-1|^s |p(z)|. Then add one explicit line that for G=R_n(p), max over z in T of |z-1|^s |p(z)| equals N(G), since z maps bijectively to w=1/z on T, and conclude equality of values and minimizer correspondence via the already proved bijection. Avoid saying 'two displayed minima' unless both minima are actually displayed.",
  "run_id": "redacted-run",
  "stage": "verification"
}
<!-- hyra:end-body -->
