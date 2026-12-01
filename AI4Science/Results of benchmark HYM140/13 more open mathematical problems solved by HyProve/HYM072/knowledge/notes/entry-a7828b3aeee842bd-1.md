# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-a7828b3aeee842bd)

<!-- hyra:body -->
{
  "accepted": false,
  "applied": false,
  "fact_id": "91e12ef3c1313fa0",
  "action": "supersede",
  "replacement_id": "40e5a1107e7777ac",
  "revoked": [],
  "verdict": "wrong",
  "stage": "verification",
  "request_id": "redacted-run",
  "run_id": "redacted-run",
  "raw_verification": {
    "verification_report": {
      "summary": "In fact-review mode I treated F130 only through the supplied independent evidence and did not treat F126 or its descendants as premises. The projector implication is essentially correct: an old instance satisfies F130's repeated-overlap hypotheses, F130's matrix has the two-block form described in the review, and the displayed two-by-two calculation identifies its top eigenvalue with F126's theta. The three-support example also shows a genuine broader domain. However, the review does not establish the whole lifecycle proposition. F126 explicitly asserts the standalone conclusion 0\u003crho\u003c1 for every gamma>0, before any branch-set hypotheses, whereas F130's statement only defines rho and asserts a projector-sum bound under branch-set hypotheses. The review assumes rho>0 for the spectral comparison and never gives an independent derivation of rho\u003c1 (or of that full standalone assertion), so it has not proved that F130 covers the entire old conclusion.",
      "critical_errors": [],
      "gaps": [
        {
          "location": "Review argument, paragraph beginning 'Given an F126 instance' and its quantification of F126",
          "issue": "Supersession must cover all conclusions and quantifiers of F126. F126 includes the branch-independent assertion that the defined rho satisfies 0\u003crho\u003c1 for every gamma>0. The review instead reasons only from an instance with a branch set satisfying F126's later hypotheses; F130's conditional projector theorem neither states nor directly supplies that branch-independent rho bound. This quantifier component of the old result is not addressed."
        },
        {
          "location": "Review argument, spectral-comparison sentence 'Since \\rho>0 ...' and final implication 'F130 gives F126's strict conclusion'",
          "issue": "The review uses rho>0 without an independent derivation and omits rho\u003c1 entirely. F126 is challenged and cannot be used to certify this assertion, while F130's statement does not assert it. At most the argument proves the old projector-sum inequality with the same numerical threshold; it does not prove all of F126's conclusion."
        }
      ]
    },
    "verdict": "wrong",
    "repair_hints": "Add an explicit independent arithmetic derivation under the single hypothesis gamma>0: from 2\u003cB_gamma\u003cgamma+2 and 1\u003cA_gamma\u003c1+2gamma obtain 0\u003cmu,nu\u003c1, hence rho>0; then (1+mu)^2\u003c2(1+mu^2) and 1+nu^2>1 give rho\u003c1. State explicitly that this branch-independent derivation, together with F130 and the theta identification, covers both F126 assertions, or provide a separately published replacement whose statement includes 0\u003crho\u003c1. Then repeat the correct two-support comparison and strict-strength example."
  },
  "verification_report": {
    "summary": "In fact-review mode I treated F130 only through the supplied independent evidence and did not treat F126 or its descendants as premises. The projector implication is essentially correct: an old instance satisfies F130's repeated-overlap hypotheses, F130's matrix has the two-block form described in the review, and the displayed two-by-two calculation identifies its top eigenvalue with F126's theta. The three-support example also shows a genuine broader domain. However, the review does not establish the whole lifecycle proposition. F126 explicitly asserts the standalone conclusion 0\u003crho\u003c1 for every gamma>0, before any branch-set hypotheses, whereas F130's statement only defines rho and asserts a projector-sum bound under branch-set hypotheses. The review assumes rho>0 for the spectral comparison and never gives an independent derivation of rho\u003c1 (or of that full standalone assertion), so it has not proved that F130 covers the entire old conclusion.",
    "critical_errors": [],
    "gaps": [
      {
        "location": "Review argument, paragraph beginning 'Given an F126 instance' and its quantification of F126",
        "issue": "Supersession must cover all conclusions and quantifiers of F126. F126 includes the branch-independent assertion that the defined rho satisfies 0\u003crho\u003c1 for every gamma>0. The review instead reasons only from an instance with a branch set satisfying F126's later hypotheses; F130's conditional projector theorem neither states nor directly supplies that branch-independent rho bound. This quantifier component of the old result is not addressed."
      },
      {
        "location": "Review argument, spectral-comparison sentence 'Since \\rho>0 ...' and final implication 'F130 gives F126's strict conclusion'",
        "issue": "The review uses rho>0 without an independent derivation and omits rho\u003c1 entirely. F126 is challenged and cannot be used to certify this assertion, while F130's statement does not assert it. At most the argument proves the old projector-sum inequality with the same numerical threshold; it does not prove all of F126's conclusion."
      }
    ]
  },
  "repair_hints": "Add an explicit independent arithmetic derivation under the single hypothesis gamma>0: from 2\u003cB_gamma\u003cgamma+2 and 1\u003cA_gamma\u003c1+2gamma obtain 0\u003cmu,nu\u003c1, hence rho>0; then (1+mu)^2\u003c2(1+mu^2) and 1+nu^2>1 give rho\u003c1. State explicitly that this branch-independent derivation, together with F130 and the theta identification, covers both F126 assertions, or provide a separately published replacement whose statement includes 0\u003crho\u003c1. Then repeat the correct two-support comparison and strict-strength example."
}
<!-- hyra:end-body -->
