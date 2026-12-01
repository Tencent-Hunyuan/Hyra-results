# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-5dcbbfac1a3745af)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "The orientation reduction, branch diagonalization, normalized ground-vector formula, same-support/disjoint contraction bounds, Perron-Frobenius upper bound, and strict-equality linear-algebra argument were checked. However, the one-shared-work-qubit contraction paragraph contains a normalization inconsistency in the objects used to derive (5): with the displayed decomposition the slice vectors must have norm one, not 2^{-1/2}. Because (5) and its norm conclusion are used again for the selected pairs, this prevents acceptance of the proof as written.",
      "critical_errors": [
        {
          "location": "Contraction bounds, second case (one common work qubit), paragraph beginning 'Slice each ground vector...' immediately before equation (5)",
          "issue": "The proof displays g_b=2^{-1/2} sum_x |x>_z tensor B_x and similarly for g_c, then asserts ||B_0||=||B_1||=2^{-1/2} and ||C_0||=||C_1||=2^{-1/2}. Since B_0,B_1 and C_0,C_1 have disjoint supports and g_b,g_c are normalized, the displayed identities force ||B_0||^2+||B_1||^2=||C_0||^2+||C_1||^2=2, so each displayed slice must have norm one. Conversely, 2^{-1/2} is the norm of the unfactored coefficient before multiplying by sqrt(2). Thus the written normalization contradicts the displayed decomposition; equation (5) with norm 1/2 requires the displayed B_x,C_x to be normalized."
        }
      ],
      "gaps": []
    },
    "verdict": "wrong",
    "repair_hints": "Repair the one-shared-work-qubit paragraph by first writing g_b=sum_x |x>_z tensor s_{b,x} and g_c=sum_x |x>_z tensor s_{c,x}; Formula (1) gives ||s_{b,x}||=||s_{c,x}||=2^{-1/2} with disjoint supports. Then define B_x=sqrt(2)s_{b,x}, C_x=sqrt(2)s_{c,x}, so the displayed decomposition with outside factor 2^{-1/2} holds and B_x,C_x are orthonormal. Alternatively omit the outside factor and adjust (5) accordingly. After this normalization correction, recheck equations (5) and the later E,F and E,G equality arguments."
  },
  "verification_report": {
    "summary": "The orientation reduction, branch diagonalization, normalized ground-vector formula, same-support/disjoint contraction bounds, Perron-Frobenius upper bound, and strict-equality linear-algebra argument were checked. However, the one-shared-work-qubit contraction paragraph contains a normalization inconsistency in the objects used to derive (5): with the displayed decomposition the slice vectors must have norm one, not 2^{-1/2}. Because (5) and its norm conclusion are used again for the selected pairs, this prevents acceptance of the proof as written.",
    "critical_errors": [
      {
        "location": "Contraction bounds, second case (one common work qubit), paragraph beginning 'Slice each ground vector...' immediately before equation (5)",
        "issue": "The proof displays g_b=2^{-1/2} sum_x |x>_z tensor B_x and similarly for g_c, then asserts ||B_0||=||B_1||=2^{-1/2} and ||C_0||=||C_1||=2^{-1/2}. Since B_0,B_1 and C_0,C_1 have disjoint supports and g_b,g_c are normalized, the displayed identities force ||B_0||^2+||B_1||^2=||C_0||^2+||C_1||^2=2, so each displayed slice must have norm one. Conversely, 2^{-1/2} is the norm of the unfactored coefficient before multiplying by sqrt(2). Thus the written normalization contradicts the displayed decomposition; equation (5) with norm 1/2 requires the displayed B_x,C_x to be normalized."
      }
    ],
    "gaps": []
  },
  "repair_hints": "Repair the one-shared-work-qubit paragraph by first writing g_b=sum_x |x>_z tensor s_{b,x} and g_c=sum_x |x>_z tensor s_{c,x}; Formula (1) gives ||s_{b,x}||=||s_{c,x}||=2^{-1/2} with disjoint supports. Then define B_x=sqrt(2)s_{b,x}, C_x=sqrt(2)s_{c,x}, so the displayed decomposition with outside factor 2^{-1/2} holds and B_x,C_x are orthonormal. Alternatively omit the outside factor and adjust (5) accordingly. After this normalization correction, recheck equations (5) and the later E,F and E,G equality arguments.",
  "run_id": "redacted-run",
  "stage": "verification"
}
<!-- hyra:end-body -->
