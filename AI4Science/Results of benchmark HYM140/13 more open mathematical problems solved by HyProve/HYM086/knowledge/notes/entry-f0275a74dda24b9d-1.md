# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-f0275a74dda24b9d)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "I checked the affine reduction and the applicability of the supplied F018/F020/F002 hypotheses. The shooting estimates are made for the epsilon-rescaled system, but the submitted proof never identifies that system with the Dirichlet problem. System (2) has forcing epsilon*f; if Z were the positive unscaled profile -u, the forcing term would be f. The intended normalization is Z=-epsilon^{1/(p-1)}u, but this is not stated and the weak equivalence in both directions is not verified. Consequently F020 is applied to shooting curves not shown to be normalized negative solutions, and the assertions that weak solutions correspond to zeros of T and vice versa lack proof. This prevents certification of the submitted proof; it is not a finding that the theorem itself is false.",
      "critical_errors": [
        {
          "location": "Unit-interval argument, display (12), where the proof says F020 gives alpha_n -> alpha_* and Z_n -> c*phi",
          "issue": "F020 is a statement about weak solutions u, namely epsilon^{1/(p-1)}u -> -A^{1/(p-1)}phi in C^1. At this point Z_n has only been introduced as a solution of the auxiliary shooting IVP (2); no displayed relation Z_n=-epsilon_n^{1/(p-1)}u_n has been given. Thus the hypotheses of F020 have not been established for Z_n, and the conclusion (12) is an unsupported theorem application. The same omission affects the later sentence that every weak solution has a shooting slope in I_0."
        }
      ],
      "gaps": [
        {
          "location": "Unit-interval argument, immediately before display (2), and the final paragraph 'Each weak solution corresponds to a zero of T'",
          "issue": "The proof passes from the Dirichlet problem to the shooting pair (Z,R) without defining the change of variable. Equation (2) with R'=-lambda*Phi(Z)+epsilon*f is not obtained from Z=-u; it is obtained from Z=-epsilon^{1/(p-1)}u and R=Phi(Z'). The converse construction u=-epsilon^{-1/(p-1)}Z for a zero T(alpha,epsilon)=0, including the weak formulation and boundary conditions, is also not checked. Hence the bridge between zeros of T and weak solutions of the original problem is missing."
        }
      ]
    },
    "verdict": "wrong",
    "repair_hints": "After setting lambda=lambda_1+epsilon on (0,1), explicitly introduce the normalized negative unknown Z=-epsilon^{1/(p-1)}u and R=Phi(Z'). Verify by direct differentiation that the Dirichlet problem is equivalent to (2), with u(0)=u(1)=0 equivalent to Z(0)=0 and T(alpha,epsilon)=Z(1)=0, and conversely define u=-epsilon^{-1/(p-1)}Z from each zero. Then identify alpha=Z'(0), apply F020 to these normalized profiles to get alpha_n -> alpha_*, and redo the localization/counting argument using this stated equivalence."
  },
  "verification_report": {
    "summary": "I checked the affine reduction and the applicability of the supplied F018/F020/F002 hypotheses. The shooting estimates are made for the epsilon-rescaled system, but the submitted proof never identifies that system with the Dirichlet problem. System (2) has forcing epsilon*f; if Z were the positive unscaled profile -u, the forcing term would be f. The intended normalization is Z=-epsilon^{1/(p-1)}u, but this is not stated and the weak equivalence in both directions is not verified. Consequently F020 is applied to shooting curves not shown to be normalized negative solutions, and the assertions that weak solutions correspond to zeros of T and vice versa lack proof. This prevents certification of the submitted proof; it is not a finding that the theorem itself is false.",
    "critical_errors": [
      {
        "location": "Unit-interval argument, display (12), where the proof says F020 gives alpha_n -> alpha_* and Z_n -> c*phi",
        "issue": "F020 is a statement about weak solutions u, namely epsilon^{1/(p-1)}u -> -A^{1/(p-1)}phi in C^1. At this point Z_n has only been introduced as a solution of the auxiliary shooting IVP (2); no displayed relation Z_n=-epsilon_n^{1/(p-1)}u_n has been given. Thus the hypotheses of F020 have not been established for Z_n, and the conclusion (12) is an unsupported theorem application. The same omission affects the later sentence that every weak solution has a shooting slope in I_0."
      }
    ],
    "gaps": [
      {
        "location": "Unit-interval argument, immediately before display (2), and the final paragraph 'Each weak solution corresponds to a zero of T'",
        "issue": "The proof passes from the Dirichlet problem to the shooting pair (Z,R) without defining the change of variable. Equation (2) with R'=-lambda*Phi(Z)+epsilon*f is not obtained from Z=-u; it is obtained from Z=-epsilon^{1/(p-1)}u and R=Phi(Z'). The converse construction u=-epsilon^{-1/(p-1)}Z for a zero T(alpha,epsilon)=0, including the weak formulation and boundary conditions, is also not checked. Hence the bridge between zeros of T and weak solutions of the original problem is missing."
      }
    ]
  },
  "repair_hints": "After setting lambda=lambda_1+epsilon on (0,1), explicitly introduce the normalized negative unknown Z=-epsilon^{1/(p-1)}u and R=Phi(Z'). Verify by direct differentiation that the Dirichlet problem is equivalent to (2), with u(0)=u(1)=0 equivalent to Z(0)=0 and T(alpha,epsilon)=Z(1)=0, and conversely define u=-epsilon^{-1/(p-1)}Z from each zero. Then identify alpha=Z'(0), apply F020 to these normalized profiles to get alpha_n -> alpha_*, and redo the localization/counting argument using this stated equivalence.",
  "run_id": "redacted-run",
  "stage": "verification"
}
<!-- hyra:end-body -->
