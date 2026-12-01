# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-d07ab43a7e884aad)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "correct",
  "raw_verification": {
    "verification_report": {
      "summary": "The proof verifies the statement. The predecessor b1d8ac14914af444 is applicable: A≥2 implies its hypotheses A>0 and A>1, and the stated periodic solution on R^2 descends to T^2; changing a representative only adds a time-independent 2πp·k to G, so quotient limits and limsups are unchanged. The elementary estimates were checked in order: r^{-1}-1=u/[r(1+r)] with r≥3/4 gives 0≤r^{-1}-1≤u, and L-M=-log(1-z/2) with z=1-r gives 0≤L-M≤z≤u. These imply -2u≤J_A-2L≤2uL; since L=log(2A)>1 for A≥2, this yields (1) and the stated O(A^{-2}log A) consequence. The denominator argument correctly combines the trusted limsup bound with the assumed positive x-independent limit to obtain 0\u003cHbar(p,A)≤AπS/J_A; all reciprocal and multiplication steps preserve the stated direction, hence B_A(p)≥J_A-2log A. The remaining inequalities follow from the lower remainder estimate and log A≥log2>1/2. Uniformity is valid because no p-dependent constant appears.",
      "critical_errors": [],
      "gaps": []
    },
    "verdict": "correct",
    "repair_hints": ""
  },
  "verification_report": {
    "summary": "The proof verifies the statement. The predecessor b1d8ac14914af444 is applicable: A≥2 implies its hypotheses A>0 and A>1, and the stated periodic solution on R^2 descends to T^2; changing a representative only adds a time-independent 2πp·k to G, so quotient limits and limsups are unchanged. The elementary estimates were checked in order: r^{-1}-1=u/[r(1+r)] with r≥3/4 gives 0≤r^{-1}-1≤u, and L-M=-log(1-z/2) with z=1-r gives 0≤L-M≤z≤u. These imply -2u≤J_A-2L≤2uL; since L=log(2A)>1 for A≥2, this yields (1) and the stated O(A^{-2}log A) consequence. The denominator argument correctly combines the trusted limsup bound with the assumed positive x-independent limit to obtain 0\u003cHbar(p,A)≤AπS/J_A; all reciprocal and multiplication steps preserve the stated direction, hence B_A(p)≥J_A-2log A. The remaining inequalities follow from the lower remainder estimate and log A≥log2>1/2. Uniformity is valid because no p-dependent constant appears.",
    "critical_errors": [],
    "gaps": []
  },
  "repair_hints": "",
  "run_id": "redacted-run",
  "stage": "publication",
  "error": "ValueError: unknown_or_revoked_predecessor: b1d8ac14914af444",
  "write_error": "ValueError: unknown_or_revoked_predecessor: b1d8ac14914af444"
}
<!-- hyra:end-body -->
