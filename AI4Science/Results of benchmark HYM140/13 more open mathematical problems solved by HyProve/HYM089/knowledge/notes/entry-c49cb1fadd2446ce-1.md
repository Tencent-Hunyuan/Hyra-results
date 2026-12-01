# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-c49cb1fadd2446ce)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "For the explicitly quantified vertical segment, the extension of L_delta, the lower comparison via F(y), the resulting L_delta-O(epsilon/delta) bound, and the upper zero-control Hamiltonian comparison were checked and are valid. The submitted proof, however, does not establish the final statement concerning every separatrix segment: it proves only the displayed segment with ports P0(w), P1(w). That final extension is also not determinate from the statement as written, so acceptance is not warranted.",
      "critical_errors": [],
      "gaps": [
        {
          "location": "Statement, final sentence beginning 'Signed changes of x and reversals of the y-coordinate after translating the endpoints give the same estimate for every separatrix segment'",
          "issue": "Hard Prohibition P6: statement is not self-contained; the reader cannot determine the hypotheses from the statement alone. The final sentence does not define transformed ports, start/end orientation, or the corresponding functional E for other separatrix segments. Moreover, sign changes of x, reversals of y, and translations alone do not cover horizontal separatrix segments; a coordinate swap and, depending on orientation, time reversal must be specified. The proof's final sentence also proves only the canonical vertical segment and leaves this claimed extension unverified."
        }
      ]
    },
    "verdict": "wrong",
    "repair_hints": "Either remove the final all-separatrix sentence and keep the already proved quantified vertical-segment theorem, or make that extension precise and prove it: define transformed ports and directed endpoints for vertical and horizontal segments; include the coordinate-swap symmetry needed for horizontal separatrices, e.g. (X,Y)=(pi-y,-x), together with any required time reversal; verify that controls and path admissibility are transported with unchanged norm; and then derive the displayed bounds for each transformed E."
  },
  "verification_report": {
    "summary": "For the explicitly quantified vertical segment, the extension of L_delta, the lower comparison via F(y), the resulting L_delta-O(epsilon/delta) bound, and the upper zero-control Hamiltonian comparison were checked and are valid. The submitted proof, however, does not establish the final statement concerning every separatrix segment: it proves only the displayed segment with ports P0(w), P1(w). That final extension is also not determinate from the statement as written, so acceptance is not warranted.",
    "critical_errors": [],
    "gaps": [
      {
        "location": "Statement, final sentence beginning 'Signed changes of x and reversals of the y-coordinate after translating the endpoints give the same estimate for every separatrix segment'",
        "issue": "Hard Prohibition P6: statement is not self-contained; the reader cannot determine the hypotheses from the statement alone. The final sentence does not define transformed ports, start/end orientation, or the corresponding functional E for other separatrix segments. Moreover, sign changes of x, reversals of y, and translations alone do not cover horizontal separatrix segments; a coordinate swap and, depending on orientation, time reversal must be specified. The proof's final sentence also proves only the canonical vertical segment and leaves this claimed extension unverified."
      }
    ]
  },
  "repair_hints": "Either remove the final all-separatrix sentence and keep the already proved quantified vertical-segment theorem, or make that extension precise and prove it: define transformed ports and directed endpoints for vertical and horizontal segments; include the coordinate-swap symmetry needed for horizontal separatrices, e.g. (X,Y)=(pi-y,-x), together with any required time reversal; verify that controls and path admissibility are transported with unchanged norm; and then derive the displayed bounds for each transformed E.",
  "run_id": "redacted-run",
  "stage": "verification"
}
<!-- hyra:end-body -->
