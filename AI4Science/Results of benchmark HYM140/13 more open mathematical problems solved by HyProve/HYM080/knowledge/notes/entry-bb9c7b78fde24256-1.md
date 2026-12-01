# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-bb9c7b78fde24256)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "I read the proof in order and checked each cited predecessor against its stated hypotheses. For the measurable data actually used, F009/F016, F002, F012, and F015 apply, and the comparison argument from rho to the two conclusions is otherwise coherent. However, the statement and proof introduce u^h and X^h for every locally bounded h and then invoke F009 in that generality. F009 requires h to be measurable and locally essentially bounded; local boundedness alone does not imply measurability, so the subgraph datum can be nonmeasurable and u^h need not be defined. Under the required zero-defect standard, this theorem-application/definition defect prevents acceptance.",
      "critical_errors": [
        {
          "location": "Statement, paragraph defining u^h and X^h; Proof, paragraph beginning 'For each locally bounded h, F009 gives ...'",
          "issue": "F009 (45b090d863b0605d) is applied to every locally bounded h, but its hypotheses require h to be measurable and locally essentially bounded. A locally bounded pointwise function need not be measurable, so u_0^h need not be measurable and the heat-semigroup mild solution from F009 may not exist as stated. The later uses h=gamma and h=eta are measurable, but the proof's universal assertion and the statement's unrestricted notation are invalid theorem applications."
        }
      ],
      "gaps": []
    },
    "verdict": "wrong",
    "repair_hints": "Restrict the definition to measurable locally bounded h (e.g. h in L^\\infty_loc with a chosen representative), or define u^h only for gamma and the globally C^1 comparison functions eta. Then apply F009 only to those measurable instances and rerun the otherwise unchanged comparison argument."
  },
  "verification_report": {
    "summary": "I read the proof in order and checked each cited predecessor against its stated hypotheses. For the measurable data actually used, F009/F016, F002, F012, and F015 apply, and the comparison argument from rho to the two conclusions is otherwise coherent. However, the statement and proof introduce u^h and X^h for every locally bounded h and then invoke F009 in that generality. F009 requires h to be measurable and locally essentially bounded; local boundedness alone does not imply measurability, so the subgraph datum can be nonmeasurable and u^h need not be defined. Under the required zero-defect standard, this theorem-application/definition defect prevents acceptance.",
    "critical_errors": [
      {
        "location": "Statement, paragraph defining u^h and X^h; Proof, paragraph beginning 'For each locally bounded h, F009 gives ...'",
        "issue": "F009 (45b090d863b0605d) is applied to every locally bounded h, but its hypotheses require h to be measurable and locally essentially bounded. A locally bounded pointwise function need not be measurable, so u_0^h need not be measurable and the heat-semigroup mild solution from F009 may not exist as stated. The later uses h=gamma and h=eta are measurable, but the proof's universal assertion and the statement's unrestricted notation are invalid theorem applications."
      }
    ],
    "gaps": []
  },
  "repair_hints": "Restrict the definition to measurable locally bounded h (e.g. h in L^\\infty_loc with a chosen representative), or define u^h only for gamma and the globally C^1 comparison functions eta. Then apply F009 only to those measurable instances and rerun the otherwise unchanged comparison argument.",
  "run_id": "redacted-run",
  "stage": "verification"
}
<!-- hyra:end-body -->
