# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-0fc156bf284e44de)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "The displayed algebra and the use of supplied predecessor 034b93da08a72c39 were reviewed; the field estimates and spectral bookkeeping are internally consistent. Acceptance is nevertheless barred because the theorem statement incorporates the occurrence-promise problems by reference rather than defining them: Occ* is defined only via Occ(K0) in C009, and the target typed occurrence conventions are likewise not fully specified. Since no gaps are allowed, the verdict is wrong.",
      "critical_errors": [],
      "gaps": [
        {
          "location": "Statement, definitions of Occ^*(K_0)(P_G) and Occ_{1,2}(P_G)",
          "issue": "Hard Prohibition P6: statement is not self-contained; the reader cannot determine the hypotheses from the statement alone. Occ^* is defined only by an external reference to C009; the source input tuple, construction of K_x, source qubit count n, repetition/orientation encoding, and the target YES/NO predicates are not specified in the statement or supplied trusted definitions."
        }
      ]
    },
    "verdict": "wrong",
    "repair_hints": "Rewrite the statement to inline the full occurrence-promise definitions: specify source instances as their actual tuple of unary size, occurrence lists and thresholds; define K_x explicitly from K_0 occurrences; state how repetitions, orientations and isolates are represented; specify the target typed instance and its YES/NO predicates; and remove dependence on C009. Then resubmit the statement for verification."
  },
  "verification_report": {
    "summary": "The displayed algebra and the use of supplied predecessor 034b93da08a72c39 were reviewed; the field estimates and spectral bookkeeping are internally consistent. Acceptance is nevertheless barred because the theorem statement incorporates the occurrence-promise problems by reference rather than defining them: Occ* is defined only via Occ(K0) in C009, and the target typed occurrence conventions are likewise not fully specified. Since no gaps are allowed, the verdict is wrong.",
    "critical_errors": [],
    "gaps": [
      {
        "location": "Statement, definitions of Occ^*(K_0)(P_G) and Occ_{1,2}(P_G)",
        "issue": "Hard Prohibition P6: statement is not self-contained; the reader cannot determine the hypotheses from the statement alone. Occ^* is defined only by an external reference to C009; the source input tuple, construction of K_x, source qubit count n, repetition/orientation encoding, and the target YES/NO predicates are not specified in the statement or supplied trusted definitions."
      }
    ]
  },
  "repair_hints": "Rewrite the statement to inline the full occurrence-promise definitions: specify source instances as their actual tuple of unary size, occurrence lists and thresholds; define K_x explicitly from K_0 occurrences; state how repetitions, orientations and isolates are represented; specify the target typed instance and its YES/NO predicates; and remove dependence on C009. Then resubmit the statement for verification.",
  "run_id": "redacted-run",
  "stage": "verification"
}
<!-- hyra:end-body -->
