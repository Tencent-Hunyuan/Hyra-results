# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-9d7526c5f8aa4dfa)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "I checked the cited predecessor hypotheses. The normalization argument is coherent only after adding the unstated relation that f is a branch of P^{1/m}: Q=mΛ is a positive integer because mΛ=ms_{k0}, Qr_k=ms_k, normalized exterior group sums are exactly σ(a)/Λ, so predecessor d9e34eaf19a4fa44 gives strict inequality for g if any root is exterior, and predecessor 8be9c257b9664d17 transfers strictness to f=g^Λ with λ=Λ, M=mΛ and predecessor-Q=m. The all-boundary case would then be predecessor 932db1f149371e6c. However, the submitted statement never states f^m=P; it calls f an analytic branch of the single-valued polynomial P. Thus the exact candidate statement is not self-contained, and acceptance as written is not possible.",
      "critical_errors": [],
      "gaps": [
        {
          "location": "Statement, final quantifier 'for every analytic branch f of P(z)=... on D'",
          "issue": "Hard Prohibition P6: statement is not self-contained; the reader cannot determine the hypotheses from the statement alone. Since ms_k are integers, P as written is single-valued; the proof requires the absent condition that f be an analytic branch of P^{1/m}, equivalently f^m=P."
        }
      ]
    },
    "verdict": "wrong",
    "repair_hints": "State explicitly that f is an analytic branch of P^{1/m} on D, or equivalently that f is analytic and f^m=P on D. With that correction the displayed predecessor chain appears otherwise to match the hypotheses; resubmit the corrected self-contained statement rather than relying on the current shorthand."
  },
  "verification_report": {
    "summary": "I checked the cited predecessor hypotheses. The normalization argument is coherent only after adding the unstated relation that f is a branch of P^{1/m}: Q=mΛ is a positive integer because mΛ=ms_{k0}, Qr_k=ms_k, normalized exterior group sums are exactly σ(a)/Λ, so predecessor d9e34eaf19a4fa44 gives strict inequality for g if any root is exterior, and predecessor 8be9c257b9664d17 transfers strictness to f=g^Λ with λ=Λ, M=mΛ and predecessor-Q=m. The all-boundary case would then be predecessor 932db1f149371e6c. However, the submitted statement never states f^m=P; it calls f an analytic branch of the single-valued polynomial P. Thus the exact candidate statement is not self-contained, and acceptance as written is not possible.",
    "critical_errors": [],
    "gaps": [
      {
        "location": "Statement, final quantifier 'for every analytic branch f of P(z)=... on D'",
        "issue": "Hard Prohibition P6: statement is not self-contained; the reader cannot determine the hypotheses from the statement alone. Since ms_k are integers, P as written is single-valued; the proof requires the absent condition that f be an analytic branch of P^{1/m}, equivalently f^m=P."
      }
    ]
  },
  "repair_hints": "State explicitly that f is an analytic branch of P^{1/m} on D, or equivalently that f is analytic and f^m=P on D. With that correction the displayed predecessor chain appears otherwise to match the hypotheses; resubmit the corrected self-contained statement rather than relying on the current shorthand.",
  "run_id": "redacted-run",
  "undefined_symbols": [
    "L_k",
    "Lambda",
    "Mt_k",
    "Nr_k",
    "Nr_kL_k(z)",
    "Ns_k",
    "Ns_kL_k(z)",
    "P(z)",
    "Qr_k",
    "a_1",
    "a_N",
    "a_k",
    "gamma",
    "k_0",
    "ms_k",
    "ms_{k_0}",
    "r_k",
    "s_1",
    "s_N",
    "s_k",
    "s_{k_0}",
    "t_k"
  ],
  "stage": "verification"
}
<!-- hyra:end-body -->
