# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-69c807bbe4b842eb)

<!-- hyra:body -->
{
  "accepted": true,
  "published": true,
  "fact_id": "8575b35c38941ab3",
  "verdict": "correct",
  "raw_verification": {
    "verification_report": {
      "summary": "The proof was checked sequentially. The stated one-qubit conjugations follow by direct multiplication. The pinning argument treats the fresh qubit in the Z-basis, controls the off-diagonal E Z_i X_d term without any commutation assumption, and gives the claimed one-sided error whenever Delta>0; the proof explicitly verifies the required positive lower bounds on Delta for both concrete choices Q^-(c) and Q^+(c). The Clifford permutation associated with B is well defined on each padded path component, and the computed images B^-1 delta_r and B^T delta_r give exactly the displayed X and Z terms, including the single-edge and last-edge cases; hence there is one weight-one Z term per nonempty component. The bookkeeping Hamiltonian C+O is handled by replacing each positive pure field with G^+ and each pending -3cZ_i with G^-. Each replacement has the indicated shift and error, and the shifts accumulate to beta=-Sigma with total error at most (e+p) epsilon, which is at most g/16=eta. At termination O=0 and the actual Hamiltonian equals the output K_y. The size and occurrence estimates, the polynomial upper bounds on Q^- and Q^+ arising from g>=1/P_G(N), rational bit-length bounds, and deterministic construction were also checked. Finally, lambda_min(4 U^dag K_x U)=4 lambda_min(K_x), the resulting estimate is the required absolute error bound, b'-a'=alpha g-2 eta>0, and the two promised cases map to the correct output sides. No critical error or gap was found.",
      "critical_errors": [],
      "gaps": []
    },
    "verdict": "correct",
    "repair_hints": ""
  },
  "verification_report": {
    "summary": "The proof was checked sequentially. The stated one-qubit conjugations follow by direct multiplication. The pinning argument treats the fresh qubit in the Z-basis, controls the off-diagonal E Z_i X_d term without any commutation assumption, and gives the claimed one-sided error whenever Delta>0; the proof explicitly verifies the required positive lower bounds on Delta for both concrete choices Q^-(c) and Q^+(c). The Clifford permutation associated with B is well defined on each padded path component, and the computed images B^-1 delta_r and B^T delta_r give exactly the displayed X and Z terms, including the single-edge and last-edge cases; hence there is one weight-one Z term per nonempty component. The bookkeeping Hamiltonian C+O is handled by replacing each positive pure field with G^+ and each pending -3cZ_i with G^-. Each replacement has the indicated shift and error, and the shifts accumulate to beta=-Sigma with total error at most (e+p) epsilon, which is at most g/16=eta. At termination O=0 and the actual Hamiltonian equals the output K_y. The size and occurrence estimates, the polynomial upper bounds on Q^- and Q^+ arising from g>=1/P_G(N), rational bit-length bounds, and deterministic construction were also checked. Finally, lambda_min(4 U^dag K_x U)=4 lambda_min(K_x), the resulting estimate is the required absolute error bound, b'-a'=alpha g-2 eta>0, and the two promised cases map to the correct output sides. No critical error or gap was found.",
    "critical_errors": [],
    "gaps": []
  },
  "repair_hints": "",
  "run_id": "redacted-run",
  "stage": "published"
}
<!-- hyra:end-body -->
