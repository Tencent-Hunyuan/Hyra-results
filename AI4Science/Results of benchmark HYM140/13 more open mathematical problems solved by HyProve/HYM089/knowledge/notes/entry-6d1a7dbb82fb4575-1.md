# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-6d1a7dbb82fb4575)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "I read the proof in order and checked the sign reductions, reversal symmetry, uncontrolled orbit parametrization, uniform bounds, Gronwall comparisons, endpoint/time estimates, and attainability construction. Under the text-only policy I ran no computation. The overall strategy is plausible, but the written proof contains a false equality in the derivation of the necessary transfer bound: equation (6) supplies only an upper bound, whereas the proof then sets the mean-value quotient equal to that upper bound. Therefore the proof as written is not accepted.",
      "critical_errors": [
        {
          "location": "First-quadrant necessary estimate, paragraph after displayed inequality (6): display beginning `w-s=(\\sin w-\\sin s)/\\cos\\xi=...`",
          "issue": "The first equality is the mean value theorem, but the second equality is unjustified and generally false. From (6) one has `\\sin\\delta(\\sin w-\\sin s) \\le \\epsilon(I+C_3\\epsilon)`, not equality; the actual control integral in (5) need not attain the upper bound `I+C_3\\epsilon`. Thus the displayed calculation does not follow from the established estimates."
        }
      ],
      "gaps": []
    },
    "verdict": "wrong",
    "repair_hints": "Replace the second equality in that display by `\\le`: after the mean value theorem write `w-s \\le \\epsilon(I+C_3\\epsilon)/(\\sin\\delta\\cos\\xi)`. Then use `|\\cos\\xi-\\cos s|\\le w-s=O(\\epsilon)` and the uniform bound on `I` to obtain (7). Finally choose the theorem's C as a single maximum of the time and transfer constants after this corrected inequality."
  },
  "verification_report": {
    "summary": "I read the proof in order and checked the sign reductions, reversal symmetry, uncontrolled orbit parametrization, uniform bounds, Gronwall comparisons, endpoint/time estimates, and attainability construction. Under the text-only policy I ran no computation. The overall strategy is plausible, but the written proof contains a false equality in the derivation of the necessary transfer bound: equation (6) supplies only an upper bound, whereas the proof then sets the mean-value quotient equal to that upper bound. Therefore the proof as written is not accepted.",
    "critical_errors": [
      {
        "location": "First-quadrant necessary estimate, paragraph after displayed inequality (6): display beginning `w-s=(\\sin w-\\sin s)/\\cos\\xi=...`",
        "issue": "The first equality is the mean value theorem, but the second equality is unjustified and generally false. From (6) one has `\\sin\\delta(\\sin w-\\sin s) \\le \\epsilon(I+C_3\\epsilon)`, not equality; the actual control integral in (5) need not attain the upper bound `I+C_3\\epsilon`. Thus the displayed calculation does not follow from the established estimates."
      }
    ],
    "gaps": []
  },
  "repair_hints": "Replace the second equality in that display by `\\le`: after the mean value theorem write `w-s \\le \\epsilon(I+C_3\\epsilon)/(\\sin\\delta\\cos\\xi)`. Then use `|\\cos\\xi-\\cos s|\\le w-s=O(\\epsilon)` and the uniform bound on `I` to obtain (7). Finally choose the theorem's C as a single maximum of the time and transfer constants after this corrected inequality.",
  "run_id": "redacted-run",
  "stage": "verification"
}
<!-- hyra:end-body -->
