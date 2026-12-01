# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-e0417dad5b8a444c)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "The hypotheses of the trusted predecessors F009 (`45b090d863b0605d`) and `93103f8f6e0a6c1f` match the present setting. The mild restart, first- and second-spatial-derivative formulas, right-derivative lemma, and a.e. initial-trace argument are adequate for each fixed C^1 reaction f. The proof does not, however, establish the quantitative uniformity demanded in assertion 3. Its Hessian and time-derivative bounds are obtained from an estimate of f'(u) times grad u and therefore use Lambda = sup_[0,1] |f'|, while assertion 3 permits dependence only on N, tau, T, and sup_[0,1] |f|. No argument removes Lambda, so acceptance is not possible under the zero-gaps rule.",
      "critical_errors": [],
      "gaps": [
        {
          "location": "Equations (4), (9), (11), and (13), supporting assertion 3",
          "issue": "Equation (4) controls F_j = partial_j f(u) by Lambda C_T a^(-1/2), with Lambda = sup_[0,1] |f'|. Equations (8)-(13) then bound the Hessian and u_t using M = sup_s ||F_j(s)||_infty, so every displayed constant C_{tau,T} resulting from this argument depends on Lambda as well as on the permitted data. The proof supplies no separate estimate making these norms, or the final derivative norms, bounded solely in terms of N, tau, T, and M_f = sup_[0,1] |f|. This dependency cannot merely be renamed: the admissible reactions f_k(s) = sin(k pi s) all have M_f = 1 and f_k(0) = f_k(1) = 0, but have Lambda = k pi. Thus the written argument establishes assertion 3 only with an additional dependence on sup|f'|, not with its stated dependence."
        }
      ]
    },
    "verdict": "wrong",
    "repair_hints": "Either prove a replacement estimate for sup_{a \u003c= s \u003c= T} ||f'(u(s)) partial_j u(s)||_infty, the Hessian, and u_t whose constants use only N, tau, T, and sup|f| (the present Duhamel argument does not do so), or weaken assertion 3 to allow dependence on sup_[0,1] |f'| as well."
  },
  "verification_report": {
    "summary": "The hypotheses of the trusted predecessors F009 (`45b090d863b0605d`) and `93103f8f6e0a6c1f` match the present setting. The mild restart, first- and second-spatial-derivative formulas, right-derivative lemma, and a.e. initial-trace argument are adequate for each fixed C^1 reaction f. The proof does not, however, establish the quantitative uniformity demanded in assertion 3. Its Hessian and time-derivative bounds are obtained from an estimate of f'(u) times grad u and therefore use Lambda = sup_[0,1] |f'|, while assertion 3 permits dependence only on N, tau, T, and sup_[0,1] |f|. No argument removes Lambda, so acceptance is not possible under the zero-gaps rule.",
    "critical_errors": [],
    "gaps": [
      {
        "location": "Equations (4), (9), (11), and (13), supporting assertion 3",
        "issue": "Equation (4) controls F_j = partial_j f(u) by Lambda C_T a^(-1/2), with Lambda = sup_[0,1] |f'|. Equations (8)-(13) then bound the Hessian and u_t using M = sup_s ||F_j(s)||_infty, so every displayed constant C_{tau,T} resulting from this argument depends on Lambda as well as on the permitted data. The proof supplies no separate estimate making these norms, or the final derivative norms, bounded solely in terms of N, tau, T, and M_f = sup_[0,1] |f|. This dependency cannot merely be renamed: the admissible reactions f_k(s) = sin(k pi s) all have M_f = 1 and f_k(0) = f_k(1) = 0, but have Lambda = k pi. Thus the written argument establishes assertion 3 only with an additional dependence on sup|f'|, not with its stated dependence."
      }
    ]
  },
  "repair_hints": "Either prove a replacement estimate for sup_{a \u003c= s \u003c= T} ||f'(u(s)) partial_j u(s)||_infty, the Hessian, and u_t whose constants use only N, tau, T, and sup|f| (the present Duhamel argument does not do so), or weaken assertion 3 to allow dependence on sup_[0,1] |f'| as well.",
  "run_id": "redacted-run",
  "stage": "verification"
}
<!-- hyra:end-body -->
