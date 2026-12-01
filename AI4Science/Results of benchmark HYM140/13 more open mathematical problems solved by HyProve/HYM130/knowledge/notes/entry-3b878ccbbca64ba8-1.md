# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-3b878ccbbca64ba8)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "I checked the cutoff construction, convexity argument, one-dimensional tail estimates, covariance lower bound, sparse midpoint gradient estimate, and the selector/fiber mass argument. The main construction is coherent, but the whitening paragraph contains a concrete change-of-variables error. Since the proof as written asserts a false identity for the whitened potential, it cannot be accepted as exact proof text; the subsequently stated gradient identity would follow from the corrected identity.",
      "critical_errors": [
        {
          "location": "Whitening paragraph beginning 'Let D_n=sigma_n^{-1}I_n and mu_n=(D_n)_#nu_n'",
          "issue": "For D_n=sigma_n^{-1}I_n, the pushforward density is sigma_n^n Z_n^{-1} exp(-W_n(sigma_n x)) dx, so V_n(D_n y)=W_n(y)+log Z_n-n log sigma_n. The proof instead states V_n(D_n y)=W_n(y)+log Z_n+n log sigma_n, reversing the Jacobian sign. This displayed identity is false and is used to justify the whitened gradient relation."
        }
      ],
      "gaps": []
    },
    "verdict": "wrong",
    "repair_hints": "Replace the whitening identity by V_n(D_n y)=W_n(y)+log Z_n-n log sigma_n. The gradient identity nabla V_n(D_n y)=sigma_n nabla W_n(y) is then immediate, and the later argument is unchanged. Re-submit with this exact normalization line corrected."
  },
  "verification_report": {
    "summary": "I checked the cutoff construction, convexity argument, one-dimensional tail estimates, covariance lower bound, sparse midpoint gradient estimate, and the selector/fiber mass argument. The main construction is coherent, but the whitening paragraph contains a concrete change-of-variables error. Since the proof as written asserts a false identity for the whitened potential, it cannot be accepted as exact proof text; the subsequently stated gradient identity would follow from the corrected identity.",
    "critical_errors": [
      {
        "location": "Whitening paragraph beginning 'Let D_n=sigma_n^{-1}I_n and mu_n=(D_n)_#nu_n'",
        "issue": "For D_n=sigma_n^{-1}I_n, the pushforward density is sigma_n^n Z_n^{-1} exp(-W_n(sigma_n x)) dx, so V_n(D_n y)=W_n(y)+log Z_n-n log sigma_n. The proof instead states V_n(D_n y)=W_n(y)+log Z_n+n log sigma_n, reversing the Jacobian sign. This displayed identity is false and is used to justify the whitened gradient relation."
      }
    ],
    "gaps": []
  },
  "repair_hints": "Replace the whitening identity by V_n(D_n y)=W_n(y)+log Z_n-n log sigma_n. The gradient identity nabla V_n(D_n y)=sigma_n nabla W_n(y) is then immediate, and the later argument is unchanged. Re-submit with this exact normalization line corrected.",
  "run_id": "redacted-run",
  "stage": "verification"
}
<!-- hyra:end-body -->
