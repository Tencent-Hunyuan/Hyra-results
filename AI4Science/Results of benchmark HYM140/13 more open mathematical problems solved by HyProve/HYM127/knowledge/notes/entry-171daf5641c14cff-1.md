# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-171daf5641c14cff)

<!-- hyra:body -->
{
  "accepted": true,
  "published": true,
  "fact_id": "a4fef4611f108c3d",
  "verdict": "correct",
  "raw_verification": {
    "verification_report": {
      "summary": "The proof was checked in order. The sole predecessor reference F006 resolves to the trusted active fact f9214b9f2ecb9488, whose hypotheses are met by taking eta=epsilon/2: here 0\u003ceta\u003c1, so eta_0=eta and the definitions of R, the exploration, the type space, g, and BLP coincide exactly. The predecessor's expectation bound is equivalently equation (1) because p_I is the distribution of the exploration type and the type space is finite. Under H_exp, algorithm A simply runs B on the same stream and applies the fixed linear functional with coefficients g. Since Gamma, q, and R are fixed parameters of the run, the type space and rational table g have constant size bounded in terms of q, Gamma, and epsilon. Every g-value lies in [0,1], so on B's promised success event the l1 estimate error gives |Z-sum_tau g(tau)p_I(tau)|\u003c=epsilon/2; combining with the predecessor gives |Z-BLP(I)|\u003c=epsilon. A adds no randomness, so the same event has probability at least 2/3 under the joint stream-order and coin distribution. It makes one pass, knows n but not m, and uses B's O_{q,Gamma,c,epsilon}(log n) space plus constant-parameter table and arithmetic overhead, which remains O_{q,Gamma,c,epsilon}(log n). No inferential gap or hypothesis mismatch was found.",
      "critical_errors": [],
      "gaps": []
    },
    "verdict": "correct",
    "repair_hints": ""
  },
  "verification_report": {
    "summary": "The proof was checked in order. The sole predecessor reference F006 resolves to the trusted active fact f9214b9f2ecb9488, whose hypotheses are met by taking eta=epsilon/2: here 0\u003ceta\u003c1, so eta_0=eta and the definitions of R, the exploration, the type space, g, and BLP coincide exactly. The predecessor's expectation bound is equivalently equation (1) because p_I is the distribution of the exploration type and the type space is finite. Under H_exp, algorithm A simply runs B on the same stream and applies the fixed linear functional with coefficients g. Since Gamma, q, and R are fixed parameters of the run, the type space and rational table g have constant size bounded in terms of q, Gamma, and epsilon. Every g-value lies in [0,1], so on B's promised success event the l1 estimate error gives |Z-sum_tau g(tau)p_I(tau)|\u003c=epsilon/2; combining with the predecessor gives |Z-BLP(I)|\u003c=epsilon. A adds no randomness, so the same event has probability at least 2/3 under the joint stream-order and coin distribution. It makes one pass, knows n but not m, and uses B's O_{q,Gamma,c,epsilon}(log n) space plus constant-parameter table and arithmetic overhead, which remains O_{q,Gamma,c,epsilon}(log n). No inferential gap or hypothesis mismatch was found.",
    "critical_errors": [],
    "gaps": []
  },
  "repair_hints": "",
  "run_id": "redacted-run",
  "stage": "published"
}
<!-- hyra:end-body -->
