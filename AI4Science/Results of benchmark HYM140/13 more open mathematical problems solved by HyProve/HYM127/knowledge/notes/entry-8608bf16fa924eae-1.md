# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-8608bf16fa924eae)

<!-- hyra:body -->
{
  "accepted": true,
  "applied": true,
  "fact_id": "836b126b6bd6c200",
  "action": "revoke",
  "replacement_id": null,
  "revoked": [
    "836b126b6bd6c200"
  ],
  "verdict": "correct",
  "stage": "applied",
  "request_id": "redacted-run",
  "run_id": "redacted-run",
  "raw_verification": {
    "verification_report": {
      "summary": "Checked the review argument against the challenged proof and the actual cited version arXiv:1006.3368v2. Yoshida Definition 2.2 defines an instance (V,P,w) where P is a set of constraints, each described as a language predicate applied to a variable sequence, with one weight assigned to each set element; the language also has a maximum weight parameter. The challenged statement expressly allows labelled parallel constraint occurrences with the same predicate and the same ordered tuple. In the main branch k>=2,q>=2 the proof deletes isolates and applies Theorem 3.1 directly to I^circ with unit weights, asserting that Yoshida total weight is m and using a separate LP distribution mu_C for each occurrence. For an admissible target instance, for example q=k=D=2 with two identical occurrences on variables (1,2), the F008 hypotheses hold but the written proof supplies no conversion of that labelled multiset into a Yoshida instance: it neither merges the parallel pair into a single weighted constraint with weight 2 and weight bound at least 2 (or multiplicity at most D in general), nor gives another encoding respecting the oracle and LP variables. Thus a hypothesis needed for Theorem 3.1, and subsequently for the occurrence-wise port-query and symmetrization construction, is not established for all instances promised by F008. This is a material proof gap rather than a stylistic omission or a refutation of the statement. The review argument is therefore established and warrants withdrawal of certification.",
      "critical_errors": [],
      "gaps": []
    },
    "verdict": "correct",
    "repair_hints": ""
  },
  "verification_report": {
    "summary": "Checked the review argument against the challenged proof and the actual cited version arXiv:1006.3368v2. Yoshida Definition 2.2 defines an instance (V,P,w) where P is a set of constraints, each described as a language predicate applied to a variable sequence, with one weight assigned to each set element; the language also has a maximum weight parameter. The challenged statement expressly allows labelled parallel constraint occurrences with the same predicate and the same ordered tuple. In the main branch k>=2,q>=2 the proof deletes isolates and applies Theorem 3.1 directly to I^circ with unit weights, asserting that Yoshida total weight is m and using a separate LP distribution mu_C for each occurrence. For an admissible target instance, for example q=k=D=2 with two identical occurrences on variables (1,2), the F008 hypotheses hold but the written proof supplies no conversion of that labelled multiset into a Yoshida instance: it neither merges the parallel pair into a single weighted constraint with weight 2 and weight bound at least 2 (or multiplicity at most D in general), nor gives another encoding respecting the oracle and LP variables. Thus a hypothesis needed for Theorem 3.1, and subsequently for the occurrence-wise port-query and symmetrization construction, is not established for all instances promised by F008. This is a material proof gap rather than a stylistic omission or a refutation of the statement. The review argument is therefore established and warrants withdrawal of certification.",
    "critical_errors": [],
    "gaps": []
  },
  "repair_hints": ""
}
<!-- hyra:end-body -->
