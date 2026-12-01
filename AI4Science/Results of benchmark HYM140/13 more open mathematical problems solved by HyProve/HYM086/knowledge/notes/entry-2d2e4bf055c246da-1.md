# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-2d2e4bf055c246da)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "I audited the construction in written order. The nearby shooting estimates, flat-insertion comparison, terminal-root selection by the intermediate value theorem, and final use of predecessor 3196d2962f10a2ab are otherwise coherent. However, the verification of predecessor hypothesis 3 is not justified as written: it invokes a global initial-slope linearization of the unperturbed shooting trajectory and then uses the coefficient Z_{alpha_l}^{p-2} on [0,1], although those unperturbed trajectories need not be nonnegative. Hence the asserted uniform convergence used to obtain Y_{l,-}(a_l)>0 and K_{l,-}(a_l)!=0 is not established.",
      "critical_errors": [
        {
          "location": "Step 5, paragraph beginning 'For hypothesis 3, let Y_{alpha_l},K_{alpha_l} be the initial-slope linearization of the unperturbed Z_{alpha_l} on [0,1]'",
          "issue": "The proof states that the coefficients Z_{alpha_l}^{p-2} converge uniformly to z_*^{p-2} and concludes global convergence of Y_{alpha_l},K_{alpha_l} to Y_*,K_*. But Z_{alpha_l} is the unperturbed f_0 shooting trajectory, not the positive inserted solution on all of [0,1]. Step 2 itself proves T_0(alpha_*+r)\u003c0 for arbitrarily small r>0, so nearby unperturbed trajectories need not be nonnegative; the IVT-selected alpha_l is not shown to lie below alpha_* or to keep Z_{alpha_l} nonnegative. For general real p>2 the expression Z_{alpha_l}^{p-2} is therefore not a real coefficient on [0,1], and the needed stability argument for predecessor hypothesis 3 is missing."
        }
      ],
      "gaps": []
    },
    "verdict": "wrong",
    "repair_hints": "Repair Step 5 by using the actual derivative Phi'(Z)=(p-1)|Z|^{p-2} for the unperturbed linearized equation, then re-prove Y_{alpha_l}->Y_* and K_{alpha_l}->K_* uniformly with |Z_{alpha_l}|^{p-2} and L^1 convergence of |R_{alpha_l}|^{-nu}. Alternatively, avoid defining the unperturbed linearization on [0,1] and prove directly that Y_{l,-}(a_l)->Y_*(xi) and K_{l,-}(a_l)->K_*(xi), comparing on the moving intervals [0,a_l] with a careful uniform treatment of the endpoint singularities. This must be done uniformly for the roots alpha_l actually chosen by the intermediate value argument."
  },
  "verification_report": {
    "summary": "I audited the construction in written order. The nearby shooting estimates, flat-insertion comparison, terminal-root selection by the intermediate value theorem, and final use of predecessor 3196d2962f10a2ab are otherwise coherent. However, the verification of predecessor hypothesis 3 is not justified as written: it invokes a global initial-slope linearization of the unperturbed shooting trajectory and then uses the coefficient Z_{alpha_l}^{p-2} on [0,1], although those unperturbed trajectories need not be nonnegative. Hence the asserted uniform convergence used to obtain Y_{l,-}(a_l)>0 and K_{l,-}(a_l)!=0 is not established.",
    "critical_errors": [
      {
        "location": "Step 5, paragraph beginning 'For hypothesis 3, let Y_{alpha_l},K_{alpha_l} be the initial-slope linearization of the unperturbed Z_{alpha_l} on [0,1]'",
        "issue": "The proof states that the coefficients Z_{alpha_l}^{p-2} converge uniformly to z_*^{p-2} and concludes global convergence of Y_{alpha_l},K_{alpha_l} to Y_*,K_*. But Z_{alpha_l} is the unperturbed f_0 shooting trajectory, not the positive inserted solution on all of [0,1]. Step 2 itself proves T_0(alpha_*+r)\u003c0 for arbitrarily small r>0, so nearby unperturbed trajectories need not be nonnegative; the IVT-selected alpha_l is not shown to lie below alpha_* or to keep Z_{alpha_l} nonnegative. For general real p>2 the expression Z_{alpha_l}^{p-2} is therefore not a real coefficient on [0,1], and the needed stability argument for predecessor hypothesis 3 is missing."
      }
    ],
    "gaps": []
  },
  "repair_hints": "Repair Step 5 by using the actual derivative Phi'(Z)=(p-1)|Z|^{p-2} for the unperturbed linearized equation, then re-prove Y_{alpha_l}->Y_* and K_{alpha_l}->K_* uniformly with |Z_{alpha_l}|^{p-2} and L^1 convergence of |R_{alpha_l}|^{-nu}. Alternatively, avoid defining the unperturbed linearization on [0,1] and prove directly that Y_{l,-}(a_l)->Y_*(xi) and K_{l,-}(a_l)->K_*(xi), comparing on the moving intervals [0,a_l] with a careful uniform treatment of the endpoint singularities. This must be done uniformly for the roots alpha_l actually chosen by the intermediate value argument.",
  "run_id": "redacted-run",
  "stage": "verification"
}
<!-- hyra:end-body -->
