# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-590bcec587cd4b44)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "I audited the front calculation, graph regularity, the applications of F009, F028, F059, F014 and F062, the two-sided vertical-derivative comparison, Gaussian estimates, moving-level comparisons, and the final Omega_1 lower bound. The global strategy is coherent, but the submitted proof is not accepted as written: it contains a false Gaussian asymptotic expansion, and two upper-comparison steps cite the tagged lower bound (V) rather than the separate displayed upper comparison. These defects must be corrected before certification.",
      "critical_errors": [
        {
          "location": "Choice of the moving level, paragraph beginning 'By F009, 0\u003clambda_t\u003c1', displayed asymptotic for log g_t(z_t+1)",
          "issue": "The assertion log g_t(z_t+1)=-(t^5+1)^2/(4t)-(1/2)log(4 pi t)=-t^9/4+O(t) is false. Since (t^5+1)^2/(4t)=t^9/4+t^4/2+1/(4t), the omitted term -t^4/2 is not O(t). The desired limit can be recovered from the preceding exact formula, but the displayed inference is mathematically incorrect as written."
        },
        {
          "location": "Choice of the moving level and sharper lower-bound paragraphs, sentences 'Using (V)' and 'again by (V)' to derive lambda_t \u003c= exp(Lambda t) H_t(...)",
          "issue": "Equation (V) is the lower bound u^theta(t) >= S(t)u_0^theta and therefore does not justify the stated upper bound. The required inequality u^theta(t) \u003c= exp(Lambda t)S(t)u_0^theta was displayed unnumbered immediately before (V), but the proof cites the wrong tagged equation at both uses."
        }
      ],
      "gaps": []
    },
    "verdict": "wrong",
    "repair_hints": "Correct the Gaussian expansion to -t^9/4 - t^4/2 + O(log t+1/t), or simply use the exact displayed formula (or (t^5+1)^2 >= t^{10}) to prove lambda_t -> 0. Retag or explicitly cite the preceding F059 upper comparison u^theta(t) \u003c= exp(Lambda t)S(t)u_0^theta at the two places where the proof currently cites the lower bound (V). After these local fixes, recheck the finitely many 'for large t' thresholds; the remaining estimates appear valid."
  },
  "verification_report": {
    "summary": "I audited the front calculation, graph regularity, the applications of F009, F028, F059, F014 and F062, the two-sided vertical-derivative comparison, Gaussian estimates, moving-level comparisons, and the final Omega_1 lower bound. The global strategy is coherent, but the submitted proof is not accepted as written: it contains a false Gaussian asymptotic expansion, and two upper-comparison steps cite the tagged lower bound (V) rather than the separate displayed upper comparison. These defects must be corrected before certification.",
    "critical_errors": [
      {
        "location": "Choice of the moving level, paragraph beginning 'By F009, 0\u003clambda_t\u003c1', displayed asymptotic for log g_t(z_t+1)",
        "issue": "The assertion log g_t(z_t+1)=-(t^5+1)^2/(4t)-(1/2)log(4 pi t)=-t^9/4+O(t) is false. Since (t^5+1)^2/(4t)=t^9/4+t^4/2+1/(4t), the omitted term -t^4/2 is not O(t). The desired limit can be recovered from the preceding exact formula, but the displayed inference is mathematically incorrect as written."
      },
      {
        "location": "Choice of the moving level and sharper lower-bound paragraphs, sentences 'Using (V)' and 'again by (V)' to derive lambda_t \u003c= exp(Lambda t) H_t(...)",
        "issue": "Equation (V) is the lower bound u^theta(t) >= S(t)u_0^theta and therefore does not justify the stated upper bound. The required inequality u^theta(t) \u003c= exp(Lambda t)S(t)u_0^theta was displayed unnumbered immediately before (V), but the proof cites the wrong tagged equation at both uses."
      }
    ],
    "gaps": []
  },
  "repair_hints": "Correct the Gaussian expansion to -t^9/4 - t^4/2 + O(log t+1/t), or simply use the exact displayed formula (or (t^5+1)^2 >= t^{10}) to prove lambda_t -> 0. Retag or explicitly cite the preceding F059 upper comparison u^theta(t) \u003c= exp(Lambda t)S(t)u_0^theta at the two places where the proof currently cites the lower bound (V). After these local fixes, recheck the finitely many 'for large t' thresholds; the remaining estimates appear valid.",
  "run_id": "redacted-run",
  "stage": "verification"
}
<!-- hyra:end-body -->
