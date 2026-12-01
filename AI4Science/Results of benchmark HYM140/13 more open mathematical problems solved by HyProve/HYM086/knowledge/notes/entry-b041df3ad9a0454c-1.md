# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-b041df3ad9a0454c)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "The proof was read in order. The overall strategy is coherent, but the written proof contains an invalid Cauchy estimate for the terminal constant in Step 1, and the collar estimates depend on Step 1. The defect is repairable and is not evidence that the theorem is false, but the submitted proof as written is not fully verified.",
      "critical_errors": [
        {
          "location": "Step 1, paragraph estimating v(R)-bar v_R",
          "issue": "After the identity for v(R)-bar v_R, the displayed chain |v(R)-bar v_R|^2 \u003c= ∫_{R/2}^R |v'|^2 dr \u003c= (4/R^2)(∫_{R/2}^R r^2|v'|^2 dr)(R/2) is not a valid Cauchy estimate as written. Cauchy on the displayed identity gives an extra factor ||2(r-R/2)/R||_{L^2}^2 = R/6 before ∫|v'|^2, so the first inequality needs R\u003c=6; the second displayed comparison inserts the factor R/2 on the wrong side and would require R>=2. Step 1 is stated for arbitrary R>0, and Step 2 may choose a small collar radius, so this derivation is unjustified."
        }
      ],
      "gaps": []
    },
    "verdict": "wrong",
    "repair_hints": "Replace the faulty chain by a direct weighted Cauchy estimate: write v(R)-bar v_R = ∫_{R/2}^R [2(r-R/2)/(Rr)] [r v'(r)] dr. Then |v(R)-bar v_R|^2 \u003c= [4/R^2 ∫_{R/2}^R ((r-R/2)^2/r^2) dr] ∫_{R/2}^R r^2|v'|^2 dr \u003c= (2/R)∫_{R/2}^R r^2|v'|^2 dr, since (r-R/2)^2/r^2 \u003c= 1. Multiplying by ∫_0^R r^a dr gives the required constant-term bound in Step 1 with the same type of constant; then Step 2 and the later arguments can be reused with that correction."
  },
  "verification_report": {
    "summary": "The proof was read in order. The overall strategy is coherent, but the written proof contains an invalid Cauchy estimate for the terminal constant in Step 1, and the collar estimates depend on Step 1. The defect is repairable and is not evidence that the theorem is false, but the submitted proof as written is not fully verified.",
    "critical_errors": [
      {
        "location": "Step 1, paragraph estimating v(R)-bar v_R",
        "issue": "After the identity for v(R)-bar v_R, the displayed chain |v(R)-bar v_R|^2 \u003c= ∫_{R/2}^R |v'|^2 dr \u003c= (4/R^2)(∫_{R/2}^R r^2|v'|^2 dr)(R/2) is not a valid Cauchy estimate as written. Cauchy on the displayed identity gives an extra factor ||2(r-R/2)/R||_{L^2}^2 = R/6 before ∫|v'|^2, so the first inequality needs R\u003c=6; the second displayed comparison inserts the factor R/2 on the wrong side and would require R>=2. Step 1 is stated for arbitrary R>0, and Step 2 may choose a small collar radius, so this derivation is unjustified."
      }
    ],
    "gaps": []
  },
  "repair_hints": "Replace the faulty chain by a direct weighted Cauchy estimate: write v(R)-bar v_R = ∫_{R/2}^R [2(r-R/2)/(Rr)] [r v'(r)] dr. Then |v(R)-bar v_R|^2 \u003c= [4/R^2 ∫_{R/2}^R ((r-R/2)^2/r^2) dr] ∫_{R/2}^R r^2|v'|^2 dr \u003c= (2/R)∫_{R/2}^R r^2|v'|^2 dr, since (r-R/2)^2/r^2 \u003c= 1. Multiplying by ∫_0^R r^a dr gives the required constant-term bound in Step 1 with the same type of constant; then Step 2 and the later arguments can be reused with that correction.",
  "run_id": "redacted-run",
  "stage": "verification"
}
<!-- hyra:end-body -->
