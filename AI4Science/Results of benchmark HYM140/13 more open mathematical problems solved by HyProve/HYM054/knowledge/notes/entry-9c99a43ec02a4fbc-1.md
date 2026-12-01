# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-9c99a43ec02a4fbc)

<!-- hyra:body -->
{
  "accepted": true,
  "published": true,
  "fact_id": "01263b61988d1128",
  "verdict": "correct",
  "raw_verification": {
    "verification_report": {
      "summary": "The proof was checked sequentially against the two service-supplied predecessors. The applications of predecessor 27e55a11f8532ea3 are valid for U with m=M, c=exp(M gamma), s_j=t_j and for V with m=Q, c=exp(Q lambda gamma), s_j=lambda t_j; all hypotheses, including s_j>=1 and integrality after multiplication by the denominator, hold. Predecessor 66a4f567e7bd327b then supplies the radial derivative boundary values for both functions. The interior identity V'=lambda exp((lambda-1)H)U' is correctly derived. At non-root boundary points the asserted radial passage is justified by the established radial limits; at a circle root, the U-exponent S_zeta is at least 1, so for lambda>1 the V-exponent lambda S_zeta is >1 and predecessor 66a4f567e7bd327b gives G_V(zeta)=0 while G_U(zeta) is finite. Thus the pointwise derivative bound holds for every boundary point, and the supremum gives the asserted derivative norm inequality. The equality of boundary moduli gives the norm identity, and the predecessor modulus formula gives ||U||_T>0, so the strict transfer follows from multiplication by the positive factor lambda||U||_T^{lambda-1}; the lambda=1 case is the identity V=U. The branch-independence note agrees with the predecessor branch formulas. No external reference or computation is needed.",
      "critical_errors": [],
      "gaps": []
    },
    "verdict": "correct",
    "repair_hints": ""
  },
  "verification_report": {
    "summary": "The proof was checked sequentially against the two service-supplied predecessors. The applications of predecessor 27e55a11f8532ea3 are valid for U with m=M, c=exp(M gamma), s_j=t_j and for V with m=Q, c=exp(Q lambda gamma), s_j=lambda t_j; all hypotheses, including s_j>=1 and integrality after multiplication by the denominator, hold. Predecessor 66a4f567e7bd327b then supplies the radial derivative boundary values for both functions. The interior identity V'=lambda exp((lambda-1)H)U' is correctly derived. At non-root boundary points the asserted radial passage is justified by the established radial limits; at a circle root, the U-exponent S_zeta is at least 1, so for lambda>1 the V-exponent lambda S_zeta is >1 and predecessor 66a4f567e7bd327b gives G_V(zeta)=0 while G_U(zeta) is finite. Thus the pointwise derivative bound holds for every boundary point, and the supremum gives the asserted derivative norm inequality. The equality of boundary moduli gives the norm identity, and the predecessor modulus formula gives ||U||_T>0, so the strict transfer follows from multiplication by the positive factor lambda||U||_T^{lambda-1}; the lambda=1 case is the identity V=U. The branch-independence note agrees with the predecessor branch formulas. No external reference or computation is needed.",
    "critical_errors": [],
    "gaps": []
  },
  "repair_hints": "",
  "run_id": "redacted-run",
  "undefined_symbols": [
    "F_U",
    "F_U(\\zeta)",
    "F_V",
    "F_V(\\zeta)",
    "G_U",
    "G_U(\\zeta)",
    "G_V",
    "G_V(\\zeta)",
    "H(r\\zeta)",
    "H(z)",
    "L_j",
    "L_j(z)",
    "Mt_j",
    "Nt_jL_j(z)",
    "U(r\\zeta)",
    "U(z)",
    "V(z)",
    "Z_{>0}",
    "a_1",
    "a_N",
    "a_j",
    "gamma",
    "t_1",
    "t_N",
    "t_j",
    "t_jL_j(z)"
  ],
  "stage": "published"
}
<!-- hyra:end-body -->
