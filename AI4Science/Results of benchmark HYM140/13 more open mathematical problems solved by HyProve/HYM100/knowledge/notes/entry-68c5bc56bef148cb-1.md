# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-68c5bc56bef148cb)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "I checked the hypotheses for the two trusted predecessors, including the additive/multiplicative translation, the definition of the positive grading g([u])=omega(u), the applicability of F015 with D=gcd(B)=1, the cofinite-subsemigroup argument for A, and the final descent argument. Those parts are coherent. However, the proof as written has an invalid derivation between displays (3) and (4). The relation displayed in (4) is then used to derive (5), so the proof of conclusion (1), and hence the conditional conclusion (2) as presented, is not complete.",
      "critical_errors": [
        {
          "location": "Sentence immediately after display (3): 'Adding the congruence (3) to itself b-1 times yields' display (4).",
          "issue": "For b>1, summing b copies of the congruence (3) gives b u + b(C+D) ~ b q e_b + b(C+D), not the displayed u + b(C+D) ~ q e_b + b(C+D). Since S is not assumed cancellative, the stated operation does not imply (4). The displayed relation would follow by adding the same element (b-1)(C+D) to both sides of (3), but that justification is absent."
        }
      ],
      "gaps": []
    },
    "verdict": "wrong",
    "repair_hints": "Repair the step from (3) to (4) explicitly: if b=1, (4) is exactly (3); if b>1, add the element (b-1)(C+D) to both sides of (3) by congruence compatibility. Do not describe this as adding the congruence to itself. With display (4) re-established by that operation, the subsequent Lambda substitution, cofinite choice of D, and descent argument can be rechecked."
  },
  "verification_report": {
    "summary": "I checked the hypotheses for the two trusted predecessors, including the additive/multiplicative translation, the definition of the positive grading g([u])=omega(u), the applicability of F015 with D=gcd(B)=1, the cofinite-subsemigroup argument for A, and the final descent argument. Those parts are coherent. However, the proof as written has an invalid derivation between displays (3) and (4). The relation displayed in (4) is then used to derive (5), so the proof of conclusion (1), and hence the conditional conclusion (2) as presented, is not complete.",
    "critical_errors": [
      {
        "location": "Sentence immediately after display (3): 'Adding the congruence (3) to itself b-1 times yields' display (4).",
        "issue": "For b>1, summing b copies of the congruence (3) gives b u + b(C+D) ~ b q e_b + b(C+D), not the displayed u + b(C+D) ~ q e_b + b(C+D). Since S is not assumed cancellative, the stated operation does not imply (4). The displayed relation would follow by adding the same element (b-1)(C+D) to both sides of (3), but that justification is absent."
      }
    ],
    "gaps": []
  },
  "repair_hints": "Repair the step from (3) to (4) explicitly: if b=1, (4) is exactly (3); if b>1, add the element (b-1)(C+D) to both sides of (3) by congruence compatibility. Do not describe this as adding the congruence to itself. With display (4) re-established by that operation, the subsequent Lambda substitution, cofinite choice of D, and descent argument can be rechecked.",
  "run_id": "redacted-run",
  "undefined_symbols": [
    "C+",
    "H_B",
    "Lambda",
    "M+",
    "M_0",
    "M_1",
    "N_0",
    "N_{>0}",
    "Theta",
    "a_0",
    "a_r",
    "a_r+t",
    "b_0",
    "e_b",
    "e_b+",
    "e_b+(C+D)",
    "e_b+b(C+D)",
    "gamma",
    "omega",
    "u_b"
  ],
  "stage": "verification"
}
<!-- hyra:end-body -->
