# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-3ccece544ecf4bbe)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "The active predecessor hypotheses match the setting. The constant choices, truncation admissibility, and strict decrease step are logically coherent. However, the displayed derivation of the top-coefficient bound contains an algebraic equality that is false as written; the later t-estimate uses a different expression from the one displayed. Since that estimate is essential for (4), the proof as submitted is not accepted.",
      "critical_errors": [
        {
          "location": "Estimate of |a_{n-k}| for 1 \u003c= k \u003c L, displayed chain immediately before the paragraph beginning 'Since n/N \u003c= 1/alpha'",
          "issue": "Using binom(n,k) \u003c= (en/k)^k and rho^{N-k} gives exp(N log rho + k log(en/(k rho))). The proof instead displays exp(N log rho + k log(en*k/(k rho))) and then asserts equality with exp(N log rho + N t log(en/(t N rho))). With t=k/N, en*k/(k rho)=en/rho, so the asserted equality is false. The subsequent bound by exp(N log rho + N t log(e/(alpha t rho))) requires the corrected form with en/(k rho)=e(n/N)/(t rho), not the displayed en*k/(k rho). Thus the derivation of (4) is not justified by the written chain."
        }
      ],
      "gaps": []
    },
    "verdict": "wrong",
    "repair_hints": "Replace the erroneous displayed expression by binom(n,k) rho^{N-k} \u003c= exp(N log rho + k log(en/(k rho))) = exp(N log rho + N t log(en/(t N rho))). Then the existing monotonicity argument for h(t) establishes (4); recheck the remaining chain after this correction."
  },
  "verification_report": {
    "summary": "The active predecessor hypotheses match the setting. The constant choices, truncation admissibility, and strict decrease step are logically coherent. However, the displayed derivation of the top-coefficient bound contains an algebraic equality that is false as written; the later t-estimate uses a different expression from the one displayed. Since that estimate is essential for (4), the proof as submitted is not accepted.",
    "critical_errors": [
      {
        "location": "Estimate of |a_{n-k}| for 1 \u003c= k \u003c L, displayed chain immediately before the paragraph beginning 'Since n/N \u003c= 1/alpha'",
        "issue": "Using binom(n,k) \u003c= (en/k)^k and rho^{N-k} gives exp(N log rho + k log(en/(k rho))). The proof instead displays exp(N log rho + k log(en*k/(k rho))) and then asserts equality with exp(N log rho + N t log(en/(t N rho))). With t=k/N, en*k/(k rho)=en/rho, so the asserted equality is false. The subsequent bound by exp(N log rho + N t log(e/(alpha t rho))) requires the corrected form with en/(k rho)=e(n/N)/(t rho), not the displayed en*k/(k rho). Thus the derivation of (4) is not justified by the written chain."
      }
    ],
    "gaps": []
  },
  "repair_hints": "Replace the erroneous displayed expression by binom(n,k) rho^{N-k} \u003c= exp(N log rho + k log(en/(k rho))) = exp(N log rho + N t log(en/(t N rho))). Then the existing monotonicity argument for h(t) establishes (4); recheck the remaining chain after this correction.",
  "run_id": "redacted-run",
  "stage": "verification"
}
<!-- hyra:end-body -->
