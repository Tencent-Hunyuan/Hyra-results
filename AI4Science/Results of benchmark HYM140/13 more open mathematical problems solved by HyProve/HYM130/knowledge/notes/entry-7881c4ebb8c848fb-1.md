# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-7881c4ebb8c848fb)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "I checked the normalization and covariance construction, the conditional-density asymptotics, the quantile limits, and the final convexity implications. Under the displayed definition the later argument is coherent, but the written construction paragraph contains a contradictory false claim about D. Since the proof as written asserts inconsistent properties of the function used to define psi and w, it cannot be certified as written.",
      "critical_errors": [
        {
          "location": "First construction paragraph after the display defining D(s)",
          "issue": "The proof states that D(s)=0 for s≤0. This contradicts the displayed definition: for s\u003c0, D(s)=-∫_0^{-s}ω(u)du\u003c0 when -1\u003cs\u003c0, and D(s)=-1 for s≤-1. The same paragraph also asserts D(s)=-1 for s≤-1, so no function satisfies all the stated properties."
        }
      ],
      "gaps": []
    },
    "verdict": "wrong",
    "repair_hints": "Correct the erroneous clause: with the displayed definition, D is odd, D(0)=0, D(s)≤0 for s≤0, D(s)=-1 for s≤-1, and D(s)=1 for s≥1. Replace or delete the false assertion and resubmit the proof; the remaining argument should then be checked in the corrected text."
  },
  "verification_report": {
    "summary": "I checked the normalization and covariance construction, the conditional-density asymptotics, the quantile limits, and the final convexity implications. Under the displayed definition the later argument is coherent, but the written construction paragraph contains a contradictory false claim about D. Since the proof as written asserts inconsistent properties of the function used to define psi and w, it cannot be certified as written.",
    "critical_errors": [
      {
        "location": "First construction paragraph after the display defining D(s)",
        "issue": "The proof states that D(s)=0 for s≤0. This contradicts the displayed definition: for s\u003c0, D(s)=-∫_0^{-s}ω(u)du\u003c0 when -1\u003cs\u003c0, and D(s)=-1 for s≤-1. The same paragraph also asserts D(s)=-1 for s≤-1, so no function satisfies all the stated properties."
      }
    ],
    "gaps": []
  },
  "repair_hints": "Correct the erroneous clause: with the displayed definition, D is odd, D(0)=0, D(s)≤0 for s≤0, D(s)=-1 for s≤-1, and D(s)=1 for s≥1. Replace or delete the false assertion and resubmit the proof; the remaining argument should then be checked in the corrected text.",
  "run_id": "redacted-run",
  "stage": "verification"
}
<!-- hyra:end-body -->
