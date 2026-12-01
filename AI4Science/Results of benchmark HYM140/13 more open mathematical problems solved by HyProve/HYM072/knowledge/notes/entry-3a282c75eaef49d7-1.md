# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-3a282c75eaef49d7)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "I checked the F001 reduction hypotheses, the BG theorem and gate against arXiv:1612.05602v1, and the explicit bit-model simulation. The high-level route is coherent, but the proof as written contains a false arithmetic step in its decisive error propagation. Under the required zero-error/zero-gap rule, the candidate cannot be certified; the displayed defect is readily repairable and does not by itself refute the conjecture.",
      "critical_errors": [
        {
          "location": "Section 4, display (13)",
          "issue": "The three displayed error contributions are delta/32, delta/16, and delta/128. Their sum is (4+8+1)delta/128 = 13delta/128, not 11delta/128 as asserted. Thus the proof literally derives a bound it has not established. The corrected constant 13/128 is still less than 1/8, so the intended conclusion survives after repairing this equality."
        }
      ],
      "gaps": [
        {
          "location": "Section 3, summary of algorithm B and the following denominator induction",
          "issue": "The proof describes B as always updating alpha_{k+1}=alpha_k p_k/p_{k+1}. That update is undefined when an empirical frequency is zero. BG's printed algorithm has a return-0 guard before this division; this proof should explicitly include that guard (as it does for the line-4 test) and include those return paths in the fair-bit transcript simulation and in the final Pi=0 reject branch."
        }
      ]
    },
    "verdict": "wrong",
    "repair_hints": "Correct the error addition in (13): delta/32+delta/16+delta/128=13delta/128, and then note 13/128\u003c1/8 (or enlarge Theta/decrease subroutine errors to obtain the written constant). Also spell out BG's zero-frequency return guard and the line-4 return, so every possible coin transcript is handled before dividing by p_{k+1}; propagate those Pi=0 returns explicitly through the bounded fair-bit simulation. Recheck all constants after the correction. No predecessor defect is established by this report."
  },
  "verification_report": {
    "summary": "I checked the F001 reduction hypotheses, the BG theorem and gate against arXiv:1612.05602v1, and the explicit bit-model simulation. The high-level route is coherent, but the proof as written contains a false arithmetic step in its decisive error propagation. Under the required zero-error/zero-gap rule, the candidate cannot be certified; the displayed defect is readily repairable and does not by itself refute the conjecture.",
    "critical_errors": [
      {
        "location": "Section 4, display (13)",
        "issue": "The three displayed error contributions are delta/32, delta/16, and delta/128. Their sum is (4+8+1)delta/128 = 13delta/128, not 11delta/128 as asserted. Thus the proof literally derives a bound it has not established. The corrected constant 13/128 is still less than 1/8, so the intended conclusion survives after repairing this equality."
      }
    ],
    "gaps": [
      {
        "location": "Section 3, summary of algorithm B and the following denominator induction",
        "issue": "The proof describes B as always updating alpha_{k+1}=alpha_k p_k/p_{k+1}. That update is undefined when an empirical frequency is zero. BG's printed algorithm has a return-0 guard before this division; this proof should explicitly include that guard (as it does for the line-4 test) and include those return paths in the fair-bit transcript simulation and in the final Pi=0 reject branch."
      }
    ]
  },
  "repair_hints": "Correct the error addition in (13): delta/32+delta/16+delta/128=13delta/128, and then note 13/128\u003c1/8 (or enlarge Theta/decrease subroutine errors to obtain the written constant). Also spell out BG's zero-frequency return guard and the line-4 return, so every possible coin transcript is handled before dividing by p_{k+1}; propagate those Pi=0 returns explicitly through the bounded fair-bit simulation. Recheck all constants after the correction. No predecessor defect is established by this report.",
  "run_id": "redacted-run",
  "stage": "verification"
}
<!-- hyra:end-body -->
