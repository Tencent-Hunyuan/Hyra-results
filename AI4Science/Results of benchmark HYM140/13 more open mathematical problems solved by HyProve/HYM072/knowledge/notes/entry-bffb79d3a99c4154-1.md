# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-bffb79d3a99c4154)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "I checked the fixed four-state work operator, the hypotheses and scope of the three cited predecessors, the repeated-chain spectrum, and both rate cases. The deductions based on the labelled inequality (11) and the later compressed-square estimates are valid. However, the submitted proof text also contains an unnumbered cross-term display immediately before (11) ending in an unresolved '/2?'. This is not a valid proof step: the stated block-norm argument gives the estimate displayed in (11), not the extra-factor estimate in the preceding line. Since acceptance certifies the entire written proof, this gap prevents certification of the candidate as submitted.",
      "critical_errors": [],
      "gaps": [
        {
          "location": "Second rate condition, unnumbered display immediately before equation (11), final term -2L\\|X_u+X_v\\|\\,x\\,(z+y)/2?",
          "issue": "This line is an unsupported and ambiguous inference. The preceding facts give the bipartite block norm 2 and ||p+q_0||=sqrt(z^2+y^2)\u003c=z+y, hence only the cross-term lower bound -4Lx(z+y), which is the next labelled inequality (11). The preceding display instead suggests an additional factor 1/2 and ends with a question mark; it is neither derived nor used in the form stated. It should be removed or corrected, rather than certified as part of the proof."
        }
      ]
    },
    "verdict": "wrong",
    "repair_hints": "Delete the unnumbered '/2?' display or replace it by a clean derivation of (11): bound the cross term by 2L times the bipartite block norm 2, x, and ||p+q_0||\u003c=z+y, giving >= -4Lx(z+y). Then keep the remainder of the second-case argument, which uses (11) only."
  },
  "verification_report": {
    "summary": "I checked the fixed four-state work operator, the hypotheses and scope of the three cited predecessors, the repeated-chain spectrum, and both rate cases. The deductions based on the labelled inequality (11) and the later compressed-square estimates are valid. However, the submitted proof text also contains an unnumbered cross-term display immediately before (11) ending in an unresolved '/2?'. This is not a valid proof step: the stated block-norm argument gives the estimate displayed in (11), not the extra-factor estimate in the preceding line. Since acceptance certifies the entire written proof, this gap prevents certification of the candidate as submitted.",
    "critical_errors": [],
    "gaps": [
      {
        "location": "Second rate condition, unnumbered display immediately before equation (11), final term -2L\\|X_u+X_v\\|\\,x\\,(z+y)/2?",
        "issue": "This line is an unsupported and ambiguous inference. The preceding facts give the bipartite block norm 2 and ||p+q_0||=sqrt(z^2+y^2)\u003c=z+y, hence only the cross-term lower bound -4Lx(z+y), which is the next labelled inequality (11). The preceding display instead suggests an additional factor 1/2 and ends with a question mark; it is neither derived nor used in the form stated. It should be removed or corrected, rather than certified as part of the proof."
      }
    ]
  },
  "repair_hints": "Delete the unnumbered '/2?' display or replace it by a clean derivation of (11): bound the cross term by 2L times the bipartite block norm 2, x, and ||p+q_0||\u003c=z+y, giving >= -4Lx(z+y). Then keep the remainder of the second-case argument, which uses (11) only.",
  "run_id": "redacted-run",
  "stage": "verification"
}
<!-- hyra:end-body -->
