# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-d061ebc429fe4f68)

<!-- hyra:body -->
{
  "accepted": true,
  "published": true,
  "fact_id": "e6f642d962684a8b",
  "verdict": "correct",
  "raw_verification": {
    "verification_report": {
      "summary": "I checked the construction and the proof in written order. The single-constraint optimizer G_f is well defined, concave, and Lipschitz in the one-coordinate marginals with the stated bound. The lifting argument gives BLP(Phi) \u003c= BLP(Reg_D(Phi)) for every realization. For fixed clone marginals, optimization decouples across copied constraints, and Jensen gives the fixed-alpha expectation upper bound. For permutations, conditioning on previously revealed values and comparing two possible next values by the corresponding swap changes only two copied constraints, so the normalized objective has bounded differences 2/(Dm); the displayed Azuma-Hoeffding exponent follows. The l_1-net controls the maximizer with error eta/6, and the chosen D gives a bad event of probability at most eta/3. Outside it the regularized optimum is at most L(Phi)+eta/2; on it the trivial bound 1 applies, yielding expectation at most L(Phi)+5eta/6 \u003c L(Phi)+eta. The integer D depends only on q, k, and eta. I found no critical errors or gaps.",
      "critical_errors": [],
      "gaps": []
    },
    "verdict": "correct",
    "repair_hints": ""
  },
  "verification_report": {
    "summary": "I checked the construction and the proof in written order. The single-constraint optimizer G_f is well defined, concave, and Lipschitz in the one-coordinate marginals with the stated bound. The lifting argument gives BLP(Phi) \u003c= BLP(Reg_D(Phi)) for every realization. For fixed clone marginals, optimization decouples across copied constraints, and Jensen gives the fixed-alpha expectation upper bound. For permutations, conditioning on previously revealed values and comparing two possible next values by the corresponding swap changes only two copied constraints, so the normalized objective has bounded differences 2/(Dm); the displayed Azuma-Hoeffding exponent follows. The l_1-net controls the maximizer with error eta/6, and the chosen D gives a bad event of probability at most eta/3. Outside it the regularized optimum is at most L(Phi)+eta/2; on it the trivial bound 1 applies, yielding expectation at most L(Phi)+5eta/6 \u003c L(Phi)+eta. The integer D depends only on q, k, and eta. I found no critical errors or gaps.",
    "critical_errors": [],
    "gaps": []
  },
  "repair_hints": "",
  "run_id": "redacted-run",
  "stage": "published"
}
<!-- hyra:end-body -->
