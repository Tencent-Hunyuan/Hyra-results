# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-64edbbbed12a4e2d)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "The formal spectral estimates were checked in order. The fibre decomposition, the value E_0=-2R, the variational upper bound E_1-E_0\u003c=R-(5/2)L, and the positive-definiteness proof giving m>-49/20 are valid; together they establish the displayed nonexistence assertion by a strict contradiction at the boundary R=4L/5. However, the submitted statement also asserts an 'Equivalently' formulation involving the C016 port test and a closing non-refutation claim about C016/C006. The trusted snapshot contains no definitions of these tests, P_G, or the relevant bit-length restrictions, and the proof's final paragraph merely declares the displayed inequalities to be exactly those requirements. Acceptance must cover the whole statement, so this missing self-contained definition and derivation is a gap under P6.",
      "critical_errors": [],
      "gaps": [
        {
          "location": "Statement, paragraph beginning 'Equivalently, ...' and following sentence; Proof, final paragraph",
          "issue": "Hard Prohibition P6: statement is not self-contained; the reader cannot determine the hypotheses from the statement alone. The C016 port test, C006, P_G, allowed bit-length bound, target/A-list specialization, and the precise assertion that this is not a refutation are not defined in the statement or the trusted premise snapshot. The proof does not derive this equivalence; it merely asserts it."
        }
      ]
    },
    "verdict": "wrong",
    "repair_hints": "Either restrict the fact statement to the fully proved displayed-inequality theorem and keep the C016/C006 interpretation as non-factual context, or provide a complete self-contained definition of the port tests, including C016/C006, P_G, bit-length bounds, A-list quantification and their exact quantifiers, then explicitly demonstrate that in this instance the port conditions reduce to the two displayed inequalities with no extra admissible choice left unchecked. Remove the final equivalence paragraph unless those missing definitions and implications are established from trusted evidence."
  },
  "verification_report": {
    "summary": "The formal spectral estimates were checked in order. The fibre decomposition, the value E_0=-2R, the variational upper bound E_1-E_0\u003c=R-(5/2)L, and the positive-definiteness proof giving m>-49/20 are valid; together they establish the displayed nonexistence assertion by a strict contradiction at the boundary R=4L/5. However, the submitted statement also asserts an 'Equivalently' formulation involving the C016 port test and a closing non-refutation claim about C016/C006. The trusted snapshot contains no definitions of these tests, P_G, or the relevant bit-length restrictions, and the proof's final paragraph merely declares the displayed inequalities to be exactly those requirements. Acceptance must cover the whole statement, so this missing self-contained definition and derivation is a gap under P6.",
    "critical_errors": [],
    "gaps": [
      {
        "location": "Statement, paragraph beginning 'Equivalently, ...' and following sentence; Proof, final paragraph",
        "issue": "Hard Prohibition P6: statement is not self-contained; the reader cannot determine the hypotheses from the statement alone. The C016 port test, C006, P_G, allowed bit-length bound, target/A-list specialization, and the precise assertion that this is not a refutation are not defined in the statement or the trusted premise snapshot. The proof does not derive this equivalence; it merely asserts it."
      }
    ]
  },
  "repair_hints": "Either restrict the fact statement to the fully proved displayed-inequality theorem and keep the C016/C006 interpretation as non-factual context, or provide a complete self-contained definition of the port tests, including C016/C006, P_G, bit-length bounds, A-list quantification and their exact quantifiers, then explicitly demonstrate that in this instance the port conditions reduce to the two displayed inequalities with no extra admissible choice left unchecked. Remove the final equivalence paragraph unless those missing definitions and implications are established from trusted evidence.",
  "run_id": "redacted-run",
  "stage": "verification"
}
<!-- hyra:end-body -->
