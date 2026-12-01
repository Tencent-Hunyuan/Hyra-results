# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-f522d6d098ac4ca6)

<!-- hyra:body -->
{
  "accepted": false,
  "applied": false,
  "fact_id": "05f29d5480889c26",
  "action": "revoke",
  "replacement_id": null,
  "revoked": [],
  "verdict": "wrong",
  "stage": "verification",
  "request_id": "redacted-run",
  "run_id": "redacted-run",
  "raw_verification": {
    "verification_report": {
      "summary": "In fact-review mode I read the complete instructions field in bounded byte ranges and compared the revoke argument with the supplied challenged record, without using mathematical computation. The revoke argument's sole finding says the stored proof ends after the transformed positive problem and omits the implication for u=-v. The actual challenged proof contains an explicit final paragraph beginning 'Finally, with u_i=-v_i...' which uses the identities Delta_pu_i=-Delta_pv_i and |u_i|^{p-2}u_i=-v_i^{p-1} and concludes that the u_i are distinct negative solutions. Therefore the review argument has not established a concrete defect or material gap in the actual stored proof; it misstates the stored text. No nested fact_reviews are issued.",
      "critical_errors": [
        {
          "location": "Review argument, findings.summary and findings.gaps[0], concerning the end of range part-0001",
          "issue": "The review alleges that after proving v1 and v2 distinct the stored proof stops, never sets u_i=-v_i, and never uses the oddness/homogeneity sign-change identities. The supplied challenged record directly contradicts this: its proof continues with 'Finally, with u_i=-v_i, the identities Delta_pu_i=-Delta_pv_i ... and |u_i|^{p-2}u_i=-v_i^{p-1} show that each u_i solves the original Dirichlet problem at lambda_*. The two solutions are distinct negative solutions.' Thus the only asserted basis for revoke is a misquotation/misreading, not an error in the fact's proof."
        }
      ],
      "gaps": []
    },
    "verdict": "wrong",
    "repair_hints": "Do not revoke on the alleged absent final paragraph; compare the review to the exact stored text. To make a revoke case, identify and justify a specific invalid inference in the existing proof as written, for example by showing precisely why the displayed final sign-change identities fail to yield the weak equation and inherited Dirichlet, negativity and distinctness properties. Otherwise leave the certification unchanged."
  },
  "verification_report": {
    "summary": "In fact-review mode I read the complete instructions field in bounded byte ranges and compared the revoke argument with the supplied challenged record, without using mathematical computation. The revoke argument's sole finding says the stored proof ends after the transformed positive problem and omits the implication for u=-v. The actual challenged proof contains an explicit final paragraph beginning 'Finally, with u_i=-v_i...' which uses the identities Delta_pu_i=-Delta_pv_i and |u_i|^{p-2}u_i=-v_i^{p-1} and concludes that the u_i are distinct negative solutions. Therefore the review argument has not established a concrete defect or material gap in the actual stored proof; it misstates the stored text. No nested fact_reviews are issued.",
    "critical_errors": [
      {
        "location": "Review argument, findings.summary and findings.gaps[0], concerning the end of range part-0001",
        "issue": "The review alleges that after proving v1 and v2 distinct the stored proof stops, never sets u_i=-v_i, and never uses the oddness/homogeneity sign-change identities. The supplied challenged record directly contradicts this: its proof continues with 'Finally, with u_i=-v_i, the identities Delta_pu_i=-Delta_pv_i ... and |u_i|^{p-2}u_i=-v_i^{p-1} show that each u_i solves the original Dirichlet problem at lambda_*. The two solutions are distinct negative solutions.' Thus the only asserted basis for revoke is a misquotation/misreading, not an error in the fact's proof."
      }
    ],
    "gaps": []
  },
  "repair_hints": "Do not revoke on the alleged absent final paragraph; compare the review to the exact stored text. To make a revoke case, identify and justify a specific invalid inference in the existing proof as written, for example by showing precisely why the displayed final sign-change identities fail to yield the weak equation and inherited Dirichlet, negativity and distinctness properties. Otherwise leave the certification unchanged."
}
<!-- hyra:end-body -->
