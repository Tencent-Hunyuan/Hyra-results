# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-6d3ecd17f8be4bcc)

<!-- hyra:body -->
{
  "accepted": true,
  "published": true,
  "fact_id": "1625125c60d107e9",
  "verdict": "correct",
  "raw_verification": {
    "verification_report": {
      "summary": "Read the statement and proof in written order. The Q=0 case is exact. When Q is nonzero, GP=0 and G Hermitian give PG=0, hence G is reduced by the P/Q decomposition; QGQ>=Q then gives G_Q>=I_Q on QH, so S=G_Q^{-1} is Hermitian with 0\u003c=S\u003c=Q and operator norm at most 1. The block decomposition is correct, including QDP=0 from PDQ=0 and D Hermitian. For real lambda with |lambda|\u003c=L, the symmetric factorization of B_lambda has a Hermitian perturbation of norm at most r\u003c=2*Lambda/K+Lambda/K^2\u003c=3*Lambda/K\u003c1/2, so B_lambda is positive definite. The alternative factorization B_lambda=K^2 G_Q(I+X_lambda) has norm of X_lambda at most r and the displayed inverse follows from the convergent inverse series. The displayed block congruence gives the Schur complement equivalence for positivity and singularity. Substitution into the Schur complement is algebraically correct; since S=QS=SQ, the identity term is exactly PVSVP, and the remainder E(lambda) satisfies the displayed bound. E(lambda) is the difference of Hermitian operators, so the operator-order consequences of its norm bound are valid. The constants give rho=100*Lambda^4/K\u003c=1/100 and place lambda_0 +/- 3*rho strictly inside (-L,L). Positivity at -L, positivity on [-L,lambda_0-3*rho], and the argument for lambda\u003c-L establish no eigenvalue below lambda_0-3*rho. For the upper bound, the least eigenvalue of the continuous Hermitian path Phi(lambda) is continuous; it is positive at lambda_0-3*rho and negative at lambda_0+3*rho, so Phi(lambda) is singular at some point in that interval, and the congruence gives an eigenvalue of H_K no larger than lambda_0+3*rho. The two bounds combine to the claimed 300*Lambda^4/K estimate. No predecessor facts, external references, or unverified premises are used.",
      "critical_errors": [],
      "gaps": []
    },
    "verdict": "correct",
    "repair_hints": ""
  },
  "verification_report": {
    "summary": "Read the statement and proof in written order. The Q=0 case is exact. When Q is nonzero, GP=0 and G Hermitian give PG=0, hence G is reduced by the P/Q decomposition; QGQ>=Q then gives G_Q>=I_Q on QH, so S=G_Q^{-1} is Hermitian with 0\u003c=S\u003c=Q and operator norm at most 1. The block decomposition is correct, including QDP=0 from PDQ=0 and D Hermitian. For real lambda with |lambda|\u003c=L, the symmetric factorization of B_lambda has a Hermitian perturbation of norm at most r\u003c=2*Lambda/K+Lambda/K^2\u003c=3*Lambda/K\u003c1/2, so B_lambda is positive definite. The alternative factorization B_lambda=K^2 G_Q(I+X_lambda) has norm of X_lambda at most r and the displayed inverse follows from the convergent inverse series. The displayed block congruence gives the Schur complement equivalence for positivity and singularity. Substitution into the Schur complement is algebraically correct; since S=QS=SQ, the identity term is exactly PVSVP, and the remainder E(lambda) satisfies the displayed bound. E(lambda) is the difference of Hermitian operators, so the operator-order consequences of its norm bound are valid. The constants give rho=100*Lambda^4/K\u003c=1/100 and place lambda_0 +/- 3*rho strictly inside (-L,L). Positivity at -L, positivity on [-L,lambda_0-3*rho], and the argument for lambda\u003c-L establish no eigenvalue below lambda_0-3*rho. For the upper bound, the least eigenvalue of the continuous Hermitian path Phi(lambda) is continuous; it is positive at lambda_0-3*rho and negative at lambda_0+3*rho, so Phi(lambda) is singular at some point in that interval, and the congruence gives an eigenvalue of H_K no larger than lambda_0+3*rho. The two bounds combine to the claimed 300*Lambda^4/K estimate. No predecessor facts, external references, or unverified premises are used.",
    "critical_errors": [],
    "gaps": []
  },
  "repair_hints": "",
  "run_id": "redacted-run",
  "stage": "published"
}
<!-- hyra:end-body -->
