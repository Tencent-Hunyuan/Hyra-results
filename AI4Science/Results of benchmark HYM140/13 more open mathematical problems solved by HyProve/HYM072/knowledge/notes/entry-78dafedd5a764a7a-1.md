# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-78dafedd5a764a7a)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "I checked the statement scope, the fixed bound K, the dyadic approximation/rounding, the predecessor hypotheses, and the threshold computations. The predecessor would apply to the matrices as explicitly defined, but the proof's effective acceptance operator is miscomputed in the M>0 selector branch: the uniform selector gives coefficient q0 on the Hamiltonian sum, not sigma=Mq0. Hence the completeness and soundness inequalities are derived for an operator different from the constructed verifier. The proof therefore does not establish the claimed StoqMA membership.",
      "critical_errors": [
        {
          "location": "M>0 branch, immediately after the convex-combination display for p_x(psi), in the simplification to A_eff",
          "issue": "The proof sets q0=2^{-r}, sigma=Mq0, and tilde H=sum_{i=1}^M tilde h_{e_i}. Its branch convex combination yields the Hamiltonian term -(q0/(2 Gamma_N)) sum_i tilde h_{e_i}=-(q0/(2 Gamma_N)) tilde H = -(sigma/(M) /(2 Gamma_N)) tilde H. It instead writes -(sigma/(2 Gamma_N)) tilde H, which is unequal for M>1; for example, M=2 gives q0=1/2 and sigma=1. Therefore the displayed A_eff, the subsequent lambda_max(A_eff) formula, and all YES/NO threshold inequalities depend on a false coefficient and do not verify the constructed circuit."
        }
      ],
      "gaps": []
    },
    "verdict": "wrong",
    "repair_hints": "Repair the selector averaging at its source. A direct repair is to use B^{(e)}=1/2 I + (tilde t/Gamma_N) I - (M/Gamma_N) tilde h in each selected branch: since M\u003c=N, M||tilde h||, M|tilde h_aa|, and M sum_b|tilde h_ab| are still bounded by Lambda=NK, so the predecessor's diagonal and column-sum bounds can be rechecked with the same Gamma_N, and the branch average then has coefficient sigma=Mq0 on tilde H. Recheck dyadic integrality and bitlength with the integer factor M, then redo the acceptance calculation. Alternatively, keep the current local terms and target the average Hamiltonian H_E/M, approximating t/M and reducing threshold separation by an additional allowed factor \u003c=N; this also needs a full redo of errors and thresholds. As written, the circuit's acceptance operator is not the one used for completeness/soundness."
  },
  "verification_report": {
    "summary": "I checked the statement scope, the fixed bound K, the dyadic approximation/rounding, the predecessor hypotheses, and the threshold computations. The predecessor would apply to the matrices as explicitly defined, but the proof's effective acceptance operator is miscomputed in the M>0 selector branch: the uniform selector gives coefficient q0 on the Hamiltonian sum, not sigma=Mq0. Hence the completeness and soundness inequalities are derived for an operator different from the constructed verifier. The proof therefore does not establish the claimed StoqMA membership.",
    "critical_errors": [
      {
        "location": "M>0 branch, immediately after the convex-combination display for p_x(psi), in the simplification to A_eff",
        "issue": "The proof sets q0=2^{-r}, sigma=Mq0, and tilde H=sum_{i=1}^M tilde h_{e_i}. Its branch convex combination yields the Hamiltonian term -(q0/(2 Gamma_N)) sum_i tilde h_{e_i}=-(q0/(2 Gamma_N)) tilde H = -(sigma/(M) /(2 Gamma_N)) tilde H. It instead writes -(sigma/(2 Gamma_N)) tilde H, which is unequal for M>1; for example, M=2 gives q0=1/2 and sigma=1. Therefore the displayed A_eff, the subsequent lambda_max(A_eff) formula, and all YES/NO threshold inequalities depend on a false coefficient and do not verify the constructed circuit."
      }
    ],
    "gaps": []
  },
  "repair_hints": "Repair the selector averaging at its source. A direct repair is to use B^{(e)}=1/2 I + (tilde t/Gamma_N) I - (M/Gamma_N) tilde h in each selected branch: since M\u003c=N, M||tilde h||, M|tilde h_aa|, and M sum_b|tilde h_ab| are still bounded by Lambda=NK, so the predecessor's diagonal and column-sum bounds can be rechecked with the same Gamma_N, and the branch average then has coefficient sigma=Mq0 on tilde H. Recheck dyadic integrality and bitlength with the integer factor M, then redo the acceptance calculation. Alternatively, keep the current local terms and target the average Hamiltonian H_E/M, approximating t/M and reducing threshold separation by an additional allowed factor \u003c=N; this also needs a full redo of errors and thresholds. As written, the circuit's acceptance operator is not the one used for completeness/soundness.",
  "run_id": "redacted-run",
  "stage": "verification"
}
<!-- hyra:end-body -->
