# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-a8df1c0ec2e74119)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "The proof was read in order and the applications of facts dba3406f181d7583, 14dfd48bd4783752, b392bb38522f9128, 84a0604fd1f7a30d, 8895860aff650c12 and e9219d0f79980add were checked against their displayed hypotheses. The BNF choice, Diophantine actions, perturbation bounds, smallness inequalities, KAM graphs and rescaled functions p_k,q_k do satisfy the hypotheses of ca273bb362627ff4. The final step, however, overstates that predecessor: ca273bb362627ff4 returns only V(U_alpha) subset H_alpha(U_alpha) and a map T_alpha:U_alpha -> U_alpha, together with invariant compact bodies. It does not return equality V(U_alpha)=H_alpha(U_alpha), nor surjectivity of T_alpha on U_alpha. These are explicit requirements in clause 1 of the candidate statement, so the proof has not established the full target.",
      "critical_errors": [],
      "gaps": [
        {
          "location": "Final paragraph: application of fact ca273bb362627ff4, especially 'It also gives V(U_alpha)=H_alpha(U_alpha), the self-map T_alpha:U_alpha -> U_alpha'",
          "issue": "The supplied statement of ca273bb362627ff4 has conclusion H_alpha|_{U_alpha} an analytic diffeomorphism onto its image and V(U_alpha) subset H_alpha(U_alpha); the induced T_alpha is therefore well defined as a map into U_alpha, but no conclusion makes T_alpha(U_alpha)=U_alpha or V(U_alpha)=H_alpha(U_alpha). The candidate target explicitly requires equality and an analytic self-diffeomorphism onto U_alpha, as well as agreement with every sufficiently small branch neighbourhood. Thus the cited fact does not imply the asserted clause 1, and no argument bridging this stronger conclusion is given."
        }
      ]
    },
    "verdict": "wrong",
    "repair_hints": "Supply the missing final construction. One route is: apply ca273bb362627ff4 on a preliminary neighbourhood; choose one of its invariant convex bodies C_N with O_alpha in its interior and replace the domain by U_alpha=int(C_N). Discard finitely many terms so every remaining C_k is contained in this open set, using lambda_k -> 0 and uniform boundedness of the normalized bodies following from gamma_k -> gamma_infty in C^0. Since T_alpha is a homeomorphism on the preliminary neighbourhood and T_alpha(C_N)=C_N, prove T_alpha(int C_N)=int C_N; then V(U_alpha)=H_alpha(U_alpha) and T_alpha is an analytic diffeomorphism U_alpha -> U_alpha. Finally add the uniqueness argument showing that inverse branches of H_alpha on any sufficiently small W containing U_alpha agree on H_alpha(U_alpha). Alternatively, retain the U_alpha from ca273bb362627ff4 and directly prove T_alpha(U_alpha)=U_alpha before using its conclusion."
  },
  "verification_report": {
    "summary": "The proof was read in order and the applications of facts dba3406f181d7583, 14dfd48bd4783752, b392bb38522f9128, 84a0604fd1f7a30d, 8895860aff650c12 and e9219d0f79980add were checked against their displayed hypotheses. The BNF choice, Diophantine actions, perturbation bounds, smallness inequalities, KAM graphs and rescaled functions p_k,q_k do satisfy the hypotheses of ca273bb362627ff4. The final step, however, overstates that predecessor: ca273bb362627ff4 returns only V(U_alpha) subset H_alpha(U_alpha) and a map T_alpha:U_alpha -> U_alpha, together with invariant compact bodies. It does not return equality V(U_alpha)=H_alpha(U_alpha), nor surjectivity of T_alpha on U_alpha. These are explicit requirements in clause 1 of the candidate statement, so the proof has not established the full target.",
    "critical_errors": [],
    "gaps": [
      {
        "location": "Final paragraph: application of fact ca273bb362627ff4, especially 'It also gives V(U_alpha)=H_alpha(U_alpha), the self-map T_alpha:U_alpha -> U_alpha'",
        "issue": "The supplied statement of ca273bb362627ff4 has conclusion H_alpha|_{U_alpha} an analytic diffeomorphism onto its image and V(U_alpha) subset H_alpha(U_alpha); the induced T_alpha is therefore well defined as a map into U_alpha, but no conclusion makes T_alpha(U_alpha)=U_alpha or V(U_alpha)=H_alpha(U_alpha). The candidate target explicitly requires equality and an analytic self-diffeomorphism onto U_alpha, as well as agreement with every sufficiently small branch neighbourhood. Thus the cited fact does not imply the asserted clause 1, and no argument bridging this stronger conclusion is given."
      }
    ]
  },
  "repair_hints": "Supply the missing final construction. One route is: apply ca273bb362627ff4 on a preliminary neighbourhood; choose one of its invariant convex bodies C_N with O_alpha in its interior and replace the domain by U_alpha=int(C_N). Discard finitely many terms so every remaining C_k is contained in this open set, using lambda_k -> 0 and uniform boundedness of the normalized bodies following from gamma_k -> gamma_infty in C^0. Since T_alpha is a homeomorphism on the preliminary neighbourhood and T_alpha(C_N)=C_N, prove T_alpha(int C_N)=int C_N; then V(U_alpha)=H_alpha(U_alpha) and T_alpha is an analytic diffeomorphism U_alpha -> U_alpha. Finally add the uniqueness argument showing that inverse branches of H_alpha on any sufficiently small W containing U_alpha agree on H_alpha(U_alpha). Alternatively, retain the U_alpha from ca273bb362627ff4 and directly prove T_alpha(U_alpha)=U_alpha before using its conclusion.",
  "run_id": "redacted-run",
  "undefined_symbols": [
    "(s,r)",
    "(u,v)",
    "B(\\theta,J)",
    "C_k",
    "D(J_0,2h)",
    "D(J_0,h)",
    "D(J_{0,k},h_k)",
    "Delta",
    "F(\\theta,J)",
    "F_k",
    "F_k(\\Phi_k^*(\\gamma)",
    "F_k(\\Phi_k^*(\\theta)",
    "F_kQ_k",
    "G_k",
    "G_k(\\Phi_k(\\gamma)",
    "I_0",
    "J+",
    "J_0",
    "J_0+2h",
    "J_{0,k}",
    "M+",
    "Omega",
    "P_{\\mathrm{pol}",
    "Q_k",
    "Q_k(\\Phi_k(\\gamma)",
    "Q_k(y,\\theta)",
    "R_0",
    "R_J",
    "R_J(\\theta,J)",
    "R_{0,k}",
    "S_F",
    "S_N",
    "Theta",
    "U_0",
    "V(O_\\alpha)",
    "V(U)",
    "V(U_0)",
    "V(U_\\alpha)",
    "W_0",
    "Xi",
    "alpha",
    "beta",
    "c_1",
    "c_2",
    "c_3",
    "c_k",
    "dS_F",
    "f_I",
    "gamma",
    "h_k",
    "h_kp_k(\\gamma)",
    "h_ky",
    "omega",
    "p_k",
    "p_k(\\gamma)",
    "p_k(\\gamma+\\omega_k)",
    "q_k",
    "q_k(\\gamma)",
    "q_k(\\gamma+\\omega_k)",
    "theta",
    "u_k",
    "u_k(\\gamma)",
    "u_k(\\gamma+\\omega_k)",
    "u_k(\\theta)",
    "v_k",
    "v_k(\\gamma)",
    "v_k(\\gamma+\\omega_k)",
    "v_k(\\theta)"
  ],
  "stage": "verification"
}
<!-- hyra:end-body -->
