# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-bba9a814cfdf4322)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "The fixed-point and derivative computation at O_alpha is correct, and the displayed Jacobian of H_alpha has determinant 1. The one-form computations for V_alpha and H_alpha, the inversion identity for the primitive of H_alpha^{-1}, and the transfer through the centered coordinates and Theta were checked line by line and are algebraically correct. However, the local-domain paragraph unjustifiably asks for the same neighbourhood U_alpha to satisfy V_alpha(U_alpha) subset H_alpha(U_alpha). Since H_alpha is injective on that neighbourhood, this is equivalent to T_alpha(U_alpha) subset U_alpha, a forward-invariance condition which is neither proved nor needed. The inverse-function/continuity argument only immediately gives a weaker statement with a separately chosen diffeomorphism neighbourhood W for H_alpha. Because this omitted distinction is used to define T_alpha and the primitives involving H_alpha^{-1}, the proof as written has a material gap.",
      "critical_errors": [],
      "gaps": [
        {
          "location": "First local-existence paragraph: 'The inverse function theorem and continuity of V_alpha ... give ... V_alpha(U_alpha) subset H_alpha(U_alpha)'",
          "issue": "The stated conclusion does not follow from the cited facts. With H_alpha|_U_alpha injective, V_alpha(U_alpha) subset H_alpha(U_alpha) is equivalent to T_alpha(U_alpha) subset U_alpha, and no such invariant neighbourhood is constructed. The inverse function theorem gives some neighbourhood W on which H_alpha is an analytic diffeomorphism; continuity of V_alpha then allows one to choose U_alpha subset W with V_alpha(U_alpha) subset H_alpha(W), which is the containment needed by the theorem. The stronger containment in H_alpha(U_alpha) is an unproved skipped step."
        }
      ]
    },
    "verdict": "wrong",
    "repair_hints": "Choose first a small simply connected neighbourhood W of O_alpha, contained in the natural domain of H_alpha, on which H_alpha is an analytic diffeomorphism and with H_alpha(W) an open neighbourhood of O_alpha. Then use continuity of V_alpha and V_alpha(O_alpha)=O_alpha to choose a smaller simply connected U_alpha subset W, still inside r>0, such that V_alpha(U_alpha) subset H_alpha(W). Define T_alpha=(H_alpha|_W)^{-1} V_alpha on U_alpha and interpret every occurrence of H_alpha^{-1} in the exactness proof as this inverse branch. With this replacement the displayed one-form calculations verify the rest of the statement; alternatively, explicitly prove the stronger forward-invariance property rather than asserting it."
  },
  "verification_report": {
    "summary": "The fixed-point and derivative computation at O_alpha is correct, and the displayed Jacobian of H_alpha has determinant 1. The one-form computations for V_alpha and H_alpha, the inversion identity for the primitive of H_alpha^{-1}, and the transfer through the centered coordinates and Theta were checked line by line and are algebraically correct. However, the local-domain paragraph unjustifiably asks for the same neighbourhood U_alpha to satisfy V_alpha(U_alpha) subset H_alpha(U_alpha). Since H_alpha is injective on that neighbourhood, this is equivalent to T_alpha(U_alpha) subset U_alpha, a forward-invariance condition which is neither proved nor needed. The inverse-function/continuity argument only immediately gives a weaker statement with a separately chosen diffeomorphism neighbourhood W for H_alpha. Because this omitted distinction is used to define T_alpha and the primitives involving H_alpha^{-1}, the proof as written has a material gap.",
    "critical_errors": [],
    "gaps": [
      {
        "location": "First local-existence paragraph: 'The inverse function theorem and continuity of V_alpha ... give ... V_alpha(U_alpha) subset H_alpha(U_alpha)'",
        "issue": "The stated conclusion does not follow from the cited facts. With H_alpha|_U_alpha injective, V_alpha(U_alpha) subset H_alpha(U_alpha) is equivalent to T_alpha(U_alpha) subset U_alpha, and no such invariant neighbourhood is constructed. The inverse function theorem gives some neighbourhood W on which H_alpha is an analytic diffeomorphism; continuity of V_alpha then allows one to choose U_alpha subset W with V_alpha(U_alpha) subset H_alpha(W), which is the containment needed by the theorem. The stronger containment in H_alpha(U_alpha) is an unproved skipped step."
      }
    ]
  },
  "repair_hints": "Choose first a small simply connected neighbourhood W of O_alpha, contained in the natural domain of H_alpha, on which H_alpha is an analytic diffeomorphism and with H_alpha(W) an open neighbourhood of O_alpha. Then use continuity of V_alpha and V_alpha(O_alpha)=O_alpha to choose a smaller simply connected U_alpha subset W, still inside r>0, such that V_alpha(U_alpha) subset H_alpha(W). Define T_alpha=(H_alpha|_W)^{-1} V_alpha on U_alpha and interpret every occurrence of H_alpha^{-1} in the exactness proof as this inverse branch. With this replacement the displayed one-form calculations verify the rest of the statement; alternatively, explicitly prove the stronger forward-invariance property rather than asserting it.",
  "run_id": "redacted-run",
  "undefined_symbols": [
    "(s,r)",
    "(u,v)",
    "A(s,r)",
    "B(u,v)",
    "G(R)",
    "G(r)",
    "G(t)",
    "R_r",
    "R_s",
    "S_c",
    "S_c+B",
    "T_c",
    "Theta",
    "alpha",
    "dS_c",
    "gamma",
    "r_0",
    "r_0+v",
    "z_r",
    "z_s"
  ],
  "stage": "verification"
}
<!-- hyra:end-body -->
