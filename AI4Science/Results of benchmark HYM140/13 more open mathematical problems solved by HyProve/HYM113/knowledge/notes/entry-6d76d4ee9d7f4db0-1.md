# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-6d76d4ee9d7f4db0)

<!-- hyra:body -->
{
  "accepted": true,
  "published": true,
  "fact_id": "d897c17fd36fe99c",
  "verdict": "correct",
  "raw_verification": {
    "verification_report": {
      "summary": "The proof was checked in its written order. The sparse-error support reduction, the size and tail estimates for Omega, and the tau=0 specialization follow directly from the stated definitions and are valid for all s>=1 and tau>=0. The character orthogonality and inversion identities are the standard finite-geometric-sum identities for this explicit character group, and the normalization gives b=Ax as claimed. The matrix-Chernoff bound quoted at (8) was externally checked against Joel A. Tropp, arXiv:1004.4389v7, Theorem 1.1 (Matrix Chernoff); its hypotheses match the rank-one matrices u_r u_r^*, with Lambda=q/n and expectation I_q. The numerical Chernoff constants at zeta=1/2 and the resulting failure bound below 1/60 were verified from the displayed exact expressions; Markov's bound for the sampling energy outside Omega gives at most 1/60, so the union bound gives probability at least 1-1/30. On the single event E1∩E2, every principal submatrix of A_Omega^*A_Omega is nonsingular and uniformly bounded, which yields the no-abort conclusion and both least-squares inequalities. The displayed consequences for ||x-C_S|| and M_S^2 follow from the deterministic inequalities and the elementary bound on ||x_{G\\setminus Omega}||. The operation count is polynomial in s and log N with n=O(s log s). No critical error or material gap was found.",
      "critical_errors": [],
      "gaps": []
    },
    "verdict": "correct",
    "repair_hints": ""
  },
  "verification_report": {
    "summary": "The proof was checked in its written order. The sparse-error support reduction, the size and tail estimates for Omega, and the tau=0 specialization follow directly from the stated definitions and are valid for all s>=1 and tau>=0. The character orthogonality and inversion identities are the standard finite-geometric-sum identities for this explicit character group, and the normalization gives b=Ax as claimed. The matrix-Chernoff bound quoted at (8) was externally checked against Joel A. Tropp, arXiv:1004.4389v7, Theorem 1.1 (Matrix Chernoff); its hypotheses match the rank-one matrices u_r u_r^*, with Lambda=q/n and expectation I_q. The numerical Chernoff constants at zeta=1/2 and the resulting failure bound below 1/60 were verified from the displayed exact expressions; Markov's bound for the sampling energy outside Omega gives at most 1/60, so the union bound gives probability at least 1-1/30. On the single event E1∩E2, every principal submatrix of A_Omega^*A_Omega is nonsingular and uniformly bounded, which yields the no-abort conclusion and both least-squares inequalities. The displayed consequences for ||x-C_S|| and M_S^2 follow from the deterministic inequalities and the elementary bound on ||x_{G\\setminus Omega}||. The operation count is polynomial in s and log N with n=O(s log s). No critical error or material gap was found.",
    "critical_errors": [],
    "gaps": []
  },
  "repair_hints": "",
  "run_id": "redacted-run",
  "stage": "published"
}
<!-- hyra:end-body -->
