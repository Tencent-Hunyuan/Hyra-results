# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-53ac9afe83fc45d8)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "I checked the construction, the t-wise-independence calculation, the strict-minimum/tie decomposition, the product total-variation telescoping, the online invariant, and the space accounting. I also retrieved arXiv:2607.27157v2; Definition 1.1 and Theorem 2.1 match the specialization quoted for singleton Y. The candidate is nevertheless not acceptable as a self-contained proof of the submitted statement: it invokes an unstated project bound on the number m of CSP occurrences, and the statement itself refers to 'the project' and 'C005' without specifying all hypotheses.",
      "critical_errors": [
        {
          "location": "CSP application paragraph: 'then m \u003c= n^c \u003c= N'",
          "issue": "Hard Prohibition P1: cites problem.md as math source. Replace with a specific signed fact_id from the verified facts in the project's KNOWLEDGE.md. The symbol m is not defined in the statement, and the bound m \u003c= n^c is neither proved in the submitted proof nor supplied as a verified predecessor; it is essential for applying the theorem with N = ceil(n^c)."
        }
      ],
      "gaps": [
        {
          "location": "Statement, CSP 'In particular' sentence and final 'C005' sentence",
          "issue": "Hard Prohibition P6: statement is not self-contained; the reader cannot determine the hypotheses from the statement alone. The phrase 'for the project with N = ceil(n^c)' and the label 'C005' rely on external project conventions; in particular no stream length m or hypothesis m \u003c= N is specified for the promised CSP instantiation."
        }
      ]
    },
    "verdict": "wrong",
    "repair_hints": "Restate the CSP corollary entirely inside the statement: define n, m or T, Gamma, k, and include the stream-length bound m \u003c= ceil(n^c) as an explicit hypothesis, or cite an independently verified fact proving that bound. Remove undefined references to the project and C005, or define their literal requirements. Then rerun the proof and address all empty/singleton/prefix conventions explicitly."
  },
  "verification_report": {
    "summary": "I checked the construction, the t-wise-independence calculation, the strict-minimum/tie decomposition, the product total-variation telescoping, the online invariant, and the space accounting. I also retrieved arXiv:2607.27157v2; Definition 1.1 and Theorem 2.1 match the specialization quoted for singleton Y. The candidate is nevertheless not acceptable as a self-contained proof of the submitted statement: it invokes an unstated project bound on the number m of CSP occurrences, and the statement itself refers to 'the project' and 'C005' without specifying all hypotheses.",
    "critical_errors": [
      {
        "location": "CSP application paragraph: 'then m \u003c= n^c \u003c= N'",
        "issue": "Hard Prohibition P1: cites problem.md as math source. Replace with a specific signed fact_id from the verified facts in the project's KNOWLEDGE.md. The symbol m is not defined in the statement, and the bound m \u003c= n^c is neither proved in the submitted proof nor supplied as a verified predecessor; it is essential for applying the theorem with N = ceil(n^c)."
      }
    ],
    "gaps": [
      {
        "location": "Statement, CSP 'In particular' sentence and final 'C005' sentence",
        "issue": "Hard Prohibition P6: statement is not self-contained; the reader cannot determine the hypotheses from the statement alone. The phrase 'for the project with N = ceil(n^c)' and the label 'C005' rely on external project conventions; in particular no stream length m or hypothesis m \u003c= N is specified for the promised CSP instantiation."
      }
    ]
  },
  "repair_hints": "Restate the CSP corollary entirely inside the statement: define n, m or T, Gamma, k, and include the stream-length bound m \u003c= ceil(n^c) as an explicit hypothesis, or cite an independently verified fact proving that bound. Remove undefined references to the project and C005, or define their literal requirements. Then rerun the proof and address all empty/singleton/prefix conventions explicitly.",
  "run_id": "redacted-run",
  "stage": "verification"
}
<!-- hyra:end-body -->
