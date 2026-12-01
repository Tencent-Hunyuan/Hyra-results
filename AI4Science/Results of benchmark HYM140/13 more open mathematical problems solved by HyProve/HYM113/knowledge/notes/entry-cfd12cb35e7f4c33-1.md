# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-cfd12cb35e7f4c33)

<!-- hyra:body -->
{
  "accepted": true,
  "published": true,
  "fact_id": "d9e79003a220b934",
  "verdict": "correct",
  "raw_verification": {
    "verification_report": {
      "summary": "The proof was checked in its written order under its stated normalized Fourier convention. The parameters satisfy s=2r\u003c=N and s>k, so the chosen subgroup F of order s exists; choosing one coordinate with b_j>0 gives the required real order-two character lambda and a representing element t_lambda. Finite-character orthogonality gives |K|=N/s=L, the displayed value of x_w-h_w, the cosets C_w partitioning G, and the transform of s 1_{C_w}. For the truncated coset C', the normalized transform calculation on F and the Parseval computation of its off-F energy are correct, giving the stated forms of the Fourier coefficients of y_{w,C'} and the off-F squared norm s alpha beta. The support-P witness gives the valid upper bound sigma_k(y)^2 \u003c= s beta(1-beta/2), while the distance to x_w equals s beta; the bounds 3 epsilon \u003c= beta \u003c 4 epsilon make the strict inequality excluding x_w as an output valid. The probabilistic step correctly couples x_w with each fixed y_{w,C'}: nonadaptivity makes the transcript identical on S_w cap B_w, exact success on k-sparse x_w forces output x_w, and averaging the pointwise success guarantee for y gives Pr[S_w cap B_w] \u003c= 1/10 and hence Pr[B_w] \u003c= 1/5. The conditional subset-omission probability is beta, so the union bound and expectation over the query multiset yield E[Q_w] >= 4/(5 beta) > 1/(5 epsilon). Since the C_w partition G and at most m queries occur pointwise, summing over the s cosets gives m >= sum_w E[Q_w] > s/(5 epsilon) > k/(5 epsilon). No predecessor, problem-text assertion, or external theorem is used as an unproved premise.",
      "critical_errors": [],
      "gaps": []
    },
    "verdict": "correct",
    "repair_hints": ""
  },
  "verification_report": {
    "summary": "The proof was checked in its written order under its stated normalized Fourier convention. The parameters satisfy s=2r\u003c=N and s>k, so the chosen subgroup F of order s exists; choosing one coordinate with b_j>0 gives the required real order-two character lambda and a representing element t_lambda. Finite-character orthogonality gives |K|=N/s=L, the displayed value of x_w-h_w, the cosets C_w partitioning G, and the transform of s 1_{C_w}. For the truncated coset C', the normalized transform calculation on F and the Parseval computation of its off-F energy are correct, giving the stated forms of the Fourier coefficients of y_{w,C'} and the off-F squared norm s alpha beta. The support-P witness gives the valid upper bound sigma_k(y)^2 \u003c= s beta(1-beta/2), while the distance to x_w equals s beta; the bounds 3 epsilon \u003c= beta \u003c 4 epsilon make the strict inequality excluding x_w as an output valid. The probabilistic step correctly couples x_w with each fixed y_{w,C'}: nonadaptivity makes the transcript identical on S_w cap B_w, exact success on k-sparse x_w forces output x_w, and averaging the pointwise success guarantee for y gives Pr[S_w cap B_w] \u003c= 1/10 and hence Pr[B_w] \u003c= 1/5. The conditional subset-omission probability is beta, so the union bound and expectation over the query multiset yield E[Q_w] >= 4/(5 beta) > 1/(5 epsilon). Since the C_w partition G and at most m queries occur pointwise, summing over the s cosets gives m >= sum_w E[Q_w] > s/(5 epsilon) > k/(5 epsilon). No predecessor, problem-text assertion, or external theorem is used as an unproved premise.",
    "critical_errors": [],
    "gaps": []
  },
  "repair_hints": "",
  "run_id": "redacted-run",
  "stage": "published"
}
<!-- hyra:end-body -->
