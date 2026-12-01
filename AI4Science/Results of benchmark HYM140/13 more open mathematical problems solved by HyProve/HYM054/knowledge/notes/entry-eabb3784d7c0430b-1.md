# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-eabb3784d7c0430b)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "I checked the statement's quantifiers and hypotheses and audited each proof paragraph in order. The initial citation to fact 944d49acdc5e38cb applies under the assumed strict violation. For L=2 or L=3, grouping equal factors, choosing D as the minimum integer group numerator, preserving the weighted mean, and using monotone positive powers are valid; the two cases then correctly invoke either Low or fact e0f4ad77017423a8. For L=4, the no-go fact d35d5d07a7a47e95 would apply once local minimality is established from global minimality and positive real parts. However, the proof asserts 'interior strict global' minimality, which fact 944d49acdc5e38cb does not give and which is false in the usual sense because R is invariant under simultaneous complex conjugation together with X -> -X, while the cited minimizer has a nonzero imaginary part. Thus the Markdown proof as written contains an incorrect proof item.",
      "critical_errors": [
        {
          "location": "Paragraph beginning 'If L=4, then the distinct values are exterior'",
          "issue": "The minimizer fact 944d49acdc5e38cb gives R(x*)\u003c=R(x) for all admissible x and hence a global, but not strict global, minimizer. The added claim that x* is a strict global minimizer is not established by that fact. In the standard sense it is incompatible with the other listed properties: replacing every x_k^* by its complex conjugate leaves R unchanged after the substitution X -> -X, and some Im x_k^* is nonzero, so the conjugate tuple is a distinct admissible point with the same R-value. The no-go fact needs only local minimality; that follows from global minimality and all Re x_k^*>0, not from strict global minimality."
        }
      ],
      "gaps": []
    },
    "verdict": "wrong",
    "repair_hints": "In the L=4 paragraph, replace 'interior strict global' by 'interior global' (or otherwise prove strict global minimality, which the conjugation symmetry shows is unavailable). Explicitly argue: since fact 944d49acdc5e38cb gives R(x*)\u003c=R(x) for every admissible x and all Re x_k^*>0, x* is an interior local minimum; together with R(x*)\u003c1 and M(x*)>1, fact d35d5d07a7a47e95 applies. The rest of the reduction then goes through."
  },
  "verification_report": {
    "summary": "I checked the statement's quantifiers and hypotheses and audited each proof paragraph in order. The initial citation to fact 944d49acdc5e38cb applies under the assumed strict violation. For L=2 or L=3, grouping equal factors, choosing D as the minimum integer group numerator, preserving the weighted mean, and using monotone positive powers are valid; the two cases then correctly invoke either Low or fact e0f4ad77017423a8. For L=4, the no-go fact d35d5d07a7a47e95 would apply once local minimality is established from global minimality and positive real parts. However, the proof asserts 'interior strict global' minimality, which fact 944d49acdc5e38cb does not give and which is false in the usual sense because R is invariant under simultaneous complex conjugation together with X -> -X, while the cited minimizer has a nonzero imaginary part. Thus the Markdown proof as written contains an incorrect proof item.",
    "critical_errors": [
      {
        "location": "Paragraph beginning 'If L=4, then the distinct values are exterior'",
        "issue": "The minimizer fact 944d49acdc5e38cb gives R(x*)\u003c=R(x) for all admissible x and hence a global, but not strict global, minimizer. The added claim that x* is a strict global minimizer is not established by that fact. In the standard sense it is incompatible with the other listed properties: replacing every x_k^* by its complex conjugate leaves R unchanged after the substitution X -> -X, and some Im x_k^* is nonzero, so the conjugate tuple is a distinct admissible point with the same R-value. The no-go fact needs only local minimality; that follows from global minimality and all Re x_k^*>0, not from strict global minimality."
      }
    ],
    "gaps": []
  },
  "repair_hints": "In the L=4 paragraph, replace 'interior strict global' by 'interior global' (or otherwise prove strict global minimality, which the conjugation symmetry shows is unavailable). Explicitly argue: since fact 944d49acdc5e38cb gives R(x*)\u003c=R(x) for every admissible x and all Re x_k^*>0, x* is an interior local minimum; together with R(x*)\u003c1 and M(x*)>1, fact d35d5d07a7a47e95 applies. The rest of the reduction then goes through.",
  "run_id": "redacted-run",
  "undefined_symbols": [
    "A_{\\ell_0}",
    "Du_j",
    "M(x)",
    "M(x^*)",
    "M(x^0)",
    "M_u(v_1,\\dots,v_L)",
    "Qr_k",
    "Z_{>0}",
    "a_k",
    "p_k",
    "r_1",
    "r_4",
    "r_j",
    "r_k",
    "r_kx_k",
    "u_1",
    "u_J",
    "u_j",
    "v_1",
    "v_L",
    "x_1",
    "x_4",
    "x_k",
    "x_kX",
    "y_1",
    "y_J",
    "y_j",
    "y_jX"
  ],
  "stage": "verification"
}
<!-- hyra:end-body -->
