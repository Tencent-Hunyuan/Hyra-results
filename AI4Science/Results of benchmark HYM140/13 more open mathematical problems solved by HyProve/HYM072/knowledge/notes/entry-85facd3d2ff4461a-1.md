# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-85facd3d2ff4461a)

<!-- hyra:body -->
{
  "accepted": true,
  "published": true,
  "fact_id": "21f3f811b8cbbf8b",
  "verdict": "correct",
  "raw_verification": {
    "verification_report": {
      "summary": "The statement is self-contained and the proof was checked in order. Stage 1 correctly merges repeated typed occurrences: the displayed counts give exactly the same Hamiltonian up to isolated padding, M\u003c=N and N_y>=N give all weight bounds for V=1+X, and U>=T with U nondecreasing gives the required gap at output length. The fallback instance is valid for F033. The cited predecessor hypotheses were checked directly: V and U are nonnegative-coefficient integer polynomials positive on positive integers, so F033 applies with (V,U); F030 gives exactly S_B and S_G; F061 applies with rational R_B=1+S_B and R_G=1+S_G and gives exactly K_B and K_G; and F001 applies with h_T=K_0 and J=3 since XX and ZZ commute and have eigenvalues in {+1,-1}, so ||K_0||\u003c=3 (indeed ||K_0||=3). The conversion of K^+ instances to F001 source instances preserves the Hamiltonian by swap symmetry and isolated padding, and the checked inequalities w_e\u003c=K_B(L_z)\u003c=K_B(N') and B_0-A_0>=1/K_G(L_z)>=1/K_G(N') make it promised. Finally, F001 gives B_1-A_1>=3/(4K_G(N')), while L_w>=N' and the choice P=2(1+K_G) give 1/P(L_w)\u003c=1/[2(1+K_G(N'))]\u003c=3/[4K_G(N')]; hence the output is in Occ(K_0;P). Composition preserves YES and NO, and all transformations are polynomial-time. No critical errors or gaps were found.",
      "critical_errors": [],
      "gaps": []
    },
    "verdict": "correct",
    "repair_hints": ""
  },
  "verification_report": {
    "summary": "The statement is self-contained and the proof was checked in order. Stage 1 correctly merges repeated typed occurrences: the displayed counts give exactly the same Hamiltonian up to isolated padding, M\u003c=N and N_y>=N give all weight bounds for V=1+X, and U>=T with U nondecreasing gives the required gap at output length. The fallback instance is valid for F033. The cited predecessor hypotheses were checked directly: V and U are nonnegative-coefficient integer polynomials positive on positive integers, so F033 applies with (V,U); F030 gives exactly S_B and S_G; F061 applies with rational R_B=1+S_B and R_G=1+S_G and gives exactly K_B and K_G; and F001 applies with h_T=K_0 and J=3 since XX and ZZ commute and have eigenvalues in {+1,-1}, so ||K_0||\u003c=3 (indeed ||K_0||=3). The conversion of K^+ instances to F001 source instances preserves the Hamiltonian by swap symmetry and isolated padding, and the checked inequalities w_e\u003c=K_B(L_z)\u003c=K_B(N') and B_0-A_0>=1/K_G(L_z)>=1/K_G(N') make it promised. Finally, F001 gives B_1-A_1>=3/(4K_G(N')), while L_w>=N' and the choice P=2(1+K_G) give 1/P(L_w)\u003c=1/[2(1+K_G(N'))]\u003c=3/[4K_G(N')]; hence the output is in Occ(K_0;P). Composition preserves YES and NO, and all transformations are polynomial-time. No critical errors or gaps were found.",
    "critical_errors": [],
    "gaps": []
  },
  "repair_hints": "",
  "run_id": "redacted-run",
  "stage": "published"
}
<!-- hyra:end-body -->
