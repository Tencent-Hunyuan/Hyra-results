# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-8dce58b15df54fff)

<!-- hyra:body -->
{
  "accepted": true,
  "published": true,
  "fact_id": "a757a5a03c8c115a",
  "verdict": "correct",
  "raw_verification": {
    "verification_report": {
      "summary": "Sequential audit. First, norm(C)>0 follows from \u003c0^n|C|0^n> = (3/4)sum_i a_i + sum_{i\u003cj} c_ij >0. For both specially chosen perturbations, the triangle bound gives norm at most 3 norm(C)/2, hence within the permitted radius, and the target shift has ground value 0; in the maximally entangled case the groundspace is one-dimensional. The perturbation Y_rho yields the expectation inequality Tr((H-beta I-C) Gamma)>=0 for every density Gamma on W tensor E tensor A, and product choices in E imply H-beta I-C is positive semidefinite on W tensor A. The perturbation Y_Psi then forces a ground state Gamma to have pure W E marginal Psi and to annihilate Q=H-beta I-C. Positivity and a pure marginal give Gamma=|Psi>\u003cPsi| tensor tau; for a unit eta in supp tau, Psi tensor eta lies in ker(Q tensor I_E). Expanding Psi and using orthogonality of the E-basis gives Q(|x> tensor eta)=0 for every computational x, hence by linearity Q(|psi> tensor eta)=0 for all work psi. Thus the partial compression of H over eta equals beta I+C. The displayed h_star Pauli expansion is checked directly from the matrix and the off-diagonal block -X tensor |0>\u003c0|. Termwise compression shows fresh edges produce only scalars or one-work-qubit terms. A direct work edge (i,j), and only that ordered edge, contributes coefficient -1/2 to X_i Z_j, so comparison with the target, which has no such terms, removes every direct work edge. With those absent, no edge can contribute Z_i Z_j, while the hypothesis gives some c_ij>0 on the target. This contradiction completes the claimed no-go. I found no critical errors or gaps.",
      "critical_errors": [],
      "gaps": []
    },
    "verdict": "correct",
    "repair_hints": ""
  },
  "verification_report": {
    "summary": "Sequential audit. First, norm(C)>0 follows from \u003c0^n|C|0^n> = (3/4)sum_i a_i + sum_{i\u003cj} c_ij >0. For both specially chosen perturbations, the triangle bound gives norm at most 3 norm(C)/2, hence within the permitted radius, and the target shift has ground value 0; in the maximally entangled case the groundspace is one-dimensional. The perturbation Y_rho yields the expectation inequality Tr((H-beta I-C) Gamma)>=0 for every density Gamma on W tensor E tensor A, and product choices in E imply H-beta I-C is positive semidefinite on W tensor A. The perturbation Y_Psi then forces a ground state Gamma to have pure W E marginal Psi and to annihilate Q=H-beta I-C. Positivity and a pure marginal give Gamma=|Psi>\u003cPsi| tensor tau; for a unit eta in supp tau, Psi tensor eta lies in ker(Q tensor I_E). Expanding Psi and using orthogonality of the E-basis gives Q(|x> tensor eta)=0 for every computational x, hence by linearity Q(|psi> tensor eta)=0 for all work psi. Thus the partial compression of H over eta equals beta I+C. The displayed h_star Pauli expansion is checked directly from the matrix and the off-diagonal block -X tensor |0>\u003c0|. Termwise compression shows fresh edges produce only scalars or one-work-qubit terms. A direct work edge (i,j), and only that ordered edge, contributes coefficient -1/2 to X_i Z_j, so comparison with the target, which has no such terms, removes every direct work edge. With those absent, no edge can contribute Z_i Z_j, while the hypothesis gives some c_ij>0 on the target. This contradiction completes the claimed no-go. I found no critical errors or gaps.",
    "critical_errors": [],
    "gaps": []
  },
  "repair_hints": "",
  "run_id": "redacted-run",
  "stage": "published"
}
<!-- hyra:end-body -->
