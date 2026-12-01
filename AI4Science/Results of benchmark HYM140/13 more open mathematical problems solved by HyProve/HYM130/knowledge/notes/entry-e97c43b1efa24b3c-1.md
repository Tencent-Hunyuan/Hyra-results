# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-e97c43b1efa24b3c)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "I audited the proof in its written order. The cutoff properties, smoothness, evenness and permutation invariance are valid; the Hessian computation for each F_{n,i} with 2 C_n s_n = 1 and the log-sum-exp second derivative establish convexity. The constructed measure is normalized by W_n >= |x|^2/2; symmetry gives covariance sigma_n^2 I_n and whitening gives a member of P_n^infty. I checked the one-dimensional estimates, including the author's explicit correction to display (5): z_n >= Z_B >= 2e^{-1/2} and z_n \u003c 3 are elementary and are the inequalities used below. The tail and annulus bounds, truncated Gaussian moment, Chebyshev bound, event mass nu_n(E_n) > epsilon, covariance lower bound sigma_n > 1/4, axial gradient bound, and section-pairing argument are all justified with the stated constants. The remaining issue is not a failure of the construction but of the submitted statement: the final conclusion uses d_n(c), which is not defined in the statement or the supplied definitions.",
      "critical_errors": [],
      "gaps": [
        {
          "location": "Statement, final sentence: In particular d_n(c) >= n^2/2000",
          "issue": "Hard Prohibition P6: statement is not self-contained; the reader cannot determine the hypotheses from the statement alone. The notation d_n(c) is not defined in the submitted statement or supplied definitions."
        }
      ]
    },
    "verdict": "wrong",
    "repair_hints": "Define d_n(c) explicitly in the statement before the final conclusion, with the intended supremum/infimum over P_n^infty and symmetric convex Borel sets of mass at least c (for example, d_n(c) = sup_{mu in P_n^infty} inf_{A=-A, A convex Borel, mu(A)>=c} sup_{x in A} ||grad V_mu(x)||_2). Then note that the constructed mu_n belongs to the outer supremum, so the proved property of mu_n gives the claimed lower bound for every c in [c_0,1). Alternatively remove the final in-particular sentence if only the constructed-measure assertion is to be published."
  },
  "verification_report": {
    "summary": "I audited the proof in its written order. The cutoff properties, smoothness, evenness and permutation invariance are valid; the Hessian computation for each F_{n,i} with 2 C_n s_n = 1 and the log-sum-exp second derivative establish convexity. The constructed measure is normalized by W_n >= |x|^2/2; symmetry gives covariance sigma_n^2 I_n and whitening gives a member of P_n^infty. I checked the one-dimensional estimates, including the author's explicit correction to display (5): z_n >= Z_B >= 2e^{-1/2} and z_n \u003c 3 are elementary and are the inequalities used below. The tail and annulus bounds, truncated Gaussian moment, Chebyshev bound, event mass nu_n(E_n) > epsilon, covariance lower bound sigma_n > 1/4, axial gradient bound, and section-pairing argument are all justified with the stated constants. The remaining issue is not a failure of the construction but of the submitted statement: the final conclusion uses d_n(c), which is not defined in the statement or the supplied definitions.",
    "critical_errors": [],
    "gaps": [
      {
        "location": "Statement, final sentence: In particular d_n(c) >= n^2/2000",
        "issue": "Hard Prohibition P6: statement is not self-contained; the reader cannot determine the hypotheses from the statement alone. The notation d_n(c) is not defined in the submitted statement or supplied definitions."
      }
    ]
  },
  "repair_hints": "Define d_n(c) explicitly in the statement before the final conclusion, with the intended supremum/infimum over P_n^infty and symmetric convex Borel sets of mass at least c (for example, d_n(c) = sup_{mu in P_n^infty} inf_{A=-A, A convex Borel, mu(A)>=c} sup_{x in A} ||grad V_mu(x)||_2). Then note that the constructed mu_n belongs to the outer supremum, so the proved property of mu_n gives the claimed lower bound for every c in [c_0,1). Alternatively remove the final in-particular sentence if only the constructed-measure assertion is to be published.",
  "run_id": "redacted-run",
  "stage": "verification"
}
<!-- hyra:end-body -->
