# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-89a94a8cebc84c1c)

<!-- hyra:body -->
{
  "accepted": true,
  "published": true,
  "fact_id": "85ea3148bb93b830",
  "verdict": "correct",
  "raw_verification": {
    "verification_report": {
      "summary": "The proof was checked sequentially. In the Q=0 case, P=I makes GP=0 give G=0, PVP=0 give V=0, and PCP=PVSVP give C=0, hence H_K=T=D. For Q nonzero, Hermiticity and GP=0 give the stated block form, and QGQ>=Q gives S=QSQ, 0\u003c=S\u003c=Q, and norm(S)\u003c=1. The Schur-complement congruence is correct: with B_lambda invertible, the displayed block triangular congruence diagonalizes H_K-lambda I to diag(Phi(lambda),B_lambda), preserving positive definiteness and singularity. The Q-block estimate gives B_lambda>0 for every lambda\u003c=L; in fact K^3/2>L under the assumed lower bounds on K, so the boundary lambda=L is also covered. The Neumann expansion factorization is valid because norm(K^-3 S(R-lambda))\u003c=5 Lambda/K\u003c=1/2. The expansion was checked term by term: the j=0 term cancels K PCP using PCP=PV S V P; the j=1 term from K^2 QVQ equals PV S V S V P; the remaining j=1 terms, j=2 term, and tail obey the displayed bounds, summing to at most rho=1000 Lambda^5/K, with rho\u003c=1/10. The estimates norm(T)\u003c=2 Lambda^3 and K>=10^4 Lambda^5 imply lambda_0+-3rho lie in [-L,L] and L+lambda_0-rho>0. Positive-definiteness excludes all eigenvalues below lambda_0-3rho, including below -L. Continuity of Phi on the interval from lambda_0-3rho to lambda_0+3rho, together with Phi(lambda_0-3rho)>0 and a negative quadratic form at lambda_0+3rho, yields a singular Phi(lambda_*) and hence an eigenvalue of H_K at some lambda_*\u003c=lambda_0+3rho. Thus the two-sided bound follows with constant 3rho=3000 Lambda^5/K. No unverified predecessor or external theorem is used; the Schur-complement and Neumann-series steps are justified in the proof itself.",
      "critical_errors": [],
      "gaps": []
    },
    "verdict": "correct",
    "repair_hints": ""
  },
  "verification_report": {
    "summary": "The proof was checked sequentially. In the Q=0 case, P=I makes GP=0 give G=0, PVP=0 give V=0, and PCP=PVSVP give C=0, hence H_K=T=D. For Q nonzero, Hermiticity and GP=0 give the stated block form, and QGQ>=Q gives S=QSQ, 0\u003c=S\u003c=Q, and norm(S)\u003c=1. The Schur-complement congruence is correct: with B_lambda invertible, the displayed block triangular congruence diagonalizes H_K-lambda I to diag(Phi(lambda),B_lambda), preserving positive definiteness and singularity. The Q-block estimate gives B_lambda>0 for every lambda\u003c=L; in fact K^3/2>L under the assumed lower bounds on K, so the boundary lambda=L is also covered. The Neumann expansion factorization is valid because norm(K^-3 S(R-lambda))\u003c=5 Lambda/K\u003c=1/2. The expansion was checked term by term: the j=0 term cancels K PCP using PCP=PV S V P; the j=1 term from K^2 QVQ equals PV S V S V P; the remaining j=1 terms, j=2 term, and tail obey the displayed bounds, summing to at most rho=1000 Lambda^5/K, with rho\u003c=1/10. The estimates norm(T)\u003c=2 Lambda^3 and K>=10^4 Lambda^5 imply lambda_0+-3rho lie in [-L,L] and L+lambda_0-rho>0. Positive-definiteness excludes all eigenvalues below lambda_0-3rho, including below -L. Continuity of Phi on the interval from lambda_0-3rho to lambda_0+3rho, together with Phi(lambda_0-3rho)>0 and a negative quadratic form at lambda_0+3rho, yields a singular Phi(lambda_*) and hence an eigenvalue of H_K at some lambda_*\u003c=lambda_0+3rho. Thus the two-sided bound follows with constant 3rho=3000 Lambda^5/K. No unverified predecessor or external theorem is used; the Schur-complement and Neumann-series steps are justified in the proof itself.",
    "critical_errors": [],
    "gaps": []
  },
  "repair_hints": "",
  "run_id": "redacted-run",
  "stage": "published"
}
<!-- hyra:end-body -->
