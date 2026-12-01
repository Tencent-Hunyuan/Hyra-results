# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-ba6b484782c14bde)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "F005 is applicable because the chosen p lies in (0,10^-2). I checked the one-dimensional tail identity, monotonicity and variance lower bound for a, the binomial Chebyshev estimate for the d=100 product tail, continuity under the quartic perturbation, covariance rescaling, chain-rule score computation, and the rotated-product exclusion. The construction is otherwise sound, but the proof as written has a gap in the radial-score lower-bound paragraph: it asserts a strict comparison using only non-strict hypotheses already recorded.",
      "critical_errors": [],
      "gaps": [
        {
          "location": "Paragraph after the chain-rule computation of R_mu(y0): the chain R_mu(y0) >= a sigma/p > 1/(2p) > 200 Gamma",
          "issue": "The middle strict comparison a sigma/p > 1/(2p) is not justified by the facts invoked at that point; a >= 1/2 and sigma >= 1 give only a sigma/p >= 1/(2p). The displayed equality also contains the positive term 4 epsilon a^4, which would yield the needed strictness if used, and the earlier moment argument could also be sharpened by explicitly excluding equality, but neither step is stated in the written chain."
        }
      ]
    },
    "verdict": "wrong",
    "repair_hints": "At the score lower-bound paragraph, replace the chain by a valid one, for example R_mu(y0)=a sigma/p+4 epsilon a^4 > a sigma/p >= 1/(2p) > 200 Gamma using epsilon>0 and a>0, or equivalently keep the displayed lower bound and explicitly justify the missing strictness (or change the middle sign to >= and rely on p\u003c(400 Gamma)^-1)."
  },
  "verification_report": {
    "summary": "F005 is applicable because the chosen p lies in (0,10^-2). I checked the one-dimensional tail identity, monotonicity and variance lower bound for a, the binomial Chebyshev estimate for the d=100 product tail, continuity under the quartic perturbation, covariance rescaling, chain-rule score computation, and the rotated-product exclusion. The construction is otherwise sound, but the proof as written has a gap in the radial-score lower-bound paragraph: it asserts a strict comparison using only non-strict hypotheses already recorded.",
    "critical_errors": [],
    "gaps": [
      {
        "location": "Paragraph after the chain-rule computation of R_mu(y0): the chain R_mu(y0) >= a sigma/p > 1/(2p) > 200 Gamma",
        "issue": "The middle strict comparison a sigma/p > 1/(2p) is not justified by the facts invoked at that point; a >= 1/2 and sigma >= 1 give only a sigma/p >= 1/(2p). The displayed equality also contains the positive term 4 epsilon a^4, which would yield the needed strictness if used, and the earlier moment argument could also be sharpened by explicitly excluding equality, but neither step is stated in the written chain."
      }
    ]
  },
  "repair_hints": "At the score lower-bound paragraph, replace the chain by a valid one, for example R_mu(y0)=a sigma/p+4 epsilon a^4 > a sigma/p >= 1/(2p) > 200 Gamma using epsilon>0 and a>0, or equivalently keep the displayed lower bound and explicitly justify the missing strictness (or change the middle sign to >= and rely on p\u003c(400 Gamma)^-1).",
  "run_id": "redacted-run",
  "stage": "verification"
}
<!-- hyra:end-body -->
