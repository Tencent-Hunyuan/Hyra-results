# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-f41bad35324d44cf)

<!-- hyra:body -->
{
  "accepted": true,
  "published": true,
  "fact_id": "8826298a3e089ad9",
  "verdict": "correct",
  "raw_verification": {
    "verification_report": {
      "summary": "Checked the conditional implication from AxLoc in written order. The turn bound is an application of trusted F031 once epsilon/delta -> 0 satisfies epsilon \u003c m_delta*delta. The edge-time bound follows directly in the stated F022 coordinates by integrating Phi_epsilon, including the reversed longitudinal inequality for signed edges. Alternation, reward saturation and the cell rules force all vertical edges to be signed with +e_1 increments, so the signed threshold pairs every mu_j with a neighbor and AM-GM gives the product bound. The resulting duration estimate expands with error exponents 2r, 1-r and gamma_sig to T >= (p dot D / pi)(2L + C_sq - K0 A^(-gamma0)). For arbitrary kappa > 0, AxLoc supplies a cycle whose rescaled rate is at least A^(-1)h_A(e)-kappa; applying the uniform duration bound and letting kappa -> 0 gives h_A(e) \u003c= A*pi/(2L + C_sq - K0 A^(-gamma0)), hence B_A(e) >= C_sq - K0 A^(-gamma0). This is exactly the e-endpoint one-sided hypothesis in F037 part 5, which yields the stated uniform common-C_sq conclusion. The F031 and F022 hypotheses were checked against the supplied trusted statements, and F037 was applied with C=b=C_sq.",
      "critical_errors": [],
      "gaps": []
    },
    "verdict": "correct",
    "repair_hints": ""
  },
  "verification_report": {
    "summary": "Checked the conditional implication from AxLoc in written order. The turn bound is an application of trusted F031 once epsilon/delta -> 0 satisfies epsilon \u003c m_delta*delta. The edge-time bound follows directly in the stated F022 coordinates by integrating Phi_epsilon, including the reversed longitudinal inequality for signed edges. Alternation, reward saturation and the cell rules force all vertical edges to be signed with +e_1 increments, so the signed threshold pairs every mu_j with a neighbor and AM-GM gives the product bound. The resulting duration estimate expands with error exponents 2r, 1-r and gamma_sig to T >= (p dot D / pi)(2L + C_sq - K0 A^(-gamma0)). For arbitrary kappa > 0, AxLoc supplies a cycle whose rescaled rate is at least A^(-1)h_A(e)-kappa; applying the uniform duration bound and letting kappa -> 0 gives h_A(e) \u003c= A*pi/(2L + C_sq - K0 A^(-gamma0)), hence B_A(e) >= C_sq - K0 A^(-gamma0). This is exactly the e-endpoint one-sided hypothesis in F037 part 5, which yields the stated uniform common-C_sq conclusion. The F031 and F022 hypotheses were checked against the supplied trusted statements, and F037 was applied with C=b=C_sq.",
    "critical_errors": [],
    "gaps": []
  },
  "repair_hints": "",
  "run_id": "redacted-run",
  "stage": "published"
}
<!-- hyra:end-body -->
