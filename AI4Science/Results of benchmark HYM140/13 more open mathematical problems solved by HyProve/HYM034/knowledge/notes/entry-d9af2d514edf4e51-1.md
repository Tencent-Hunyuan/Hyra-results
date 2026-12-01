# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-d9af2d514edf4e51)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "I checked the cited arXiv source directly, including Theorem B and Section ParameterizationKam. The external theorem has the stated form and constants, and the proposed additional x-strip margin addresses the main extra localization need. Nevertheless the proof as written contains material errors in restating the iterative quantities and does not rigorously verify strict membership in the open action disc where local F must be evaluated. It therefore cannot be accepted as written.",
      "critical_errors": [
        {
          "location": "Paragraph recalling the induction constants, display defining A",
          "issue": "The source iterative lemma defines the scalar entering the quasi-Newton difference equations as A=\\Omega^{-1}\\Omega_+^{-1}(\\varphi_+')^{\\mathsf T}DF(\\varphi)J\\varphi' (in the source notation \\Omu=\\Omega_+^{-1}). The candidate instead writes A=\\Omega^{-1}\\Omega_+(\\varphi_+')^{\\mathsf T}DF(\\varphi)J\\varphi'. With the candidate's J convention, the coefficient of \\varphi_+' in DF(\\varphi)\\Omega^{-1}J\\varphi' is the source expression with \\Omega_+^{-1}, not the displayed one. The initial value happens to agree because \\Omega=\\Omega_+=1, but at later iterates the quoted source difference equations, the reducibility identity, and the estimate for A^{(1)}-A are not justified for the quantity displayed in the proof."
        },
        {
          "location": "Paragraph introducing the iterative lemma hypotheses: sentence defining mu, and the later sentence 'For the initial curve ... so mu^(0)=c'",
          "issue": "The proof first says that mu bounds ||e||_rho+||e'||_rho, whereas the source lemma uses mu as a common bound for ||e||_rho and ||e'||_rho separately. Under the literal sum-bound reading, the later choice mu^(0)=c is not implied by the hypotheses (which only give the component and derivative norms of u and v separately by c), and the recurrence formula for mu^(1) would not necessarily bound the corresponding sum. Thus the constants M0 and M1 used below are not established for the proof as written."
        }
      ],
      "gaps": [
        {
          "location": "Segment localization paragraph: action estimate ending 'Thus every segment point lies in \\mathcal U'",
          "issue": "For the action coordinate the displayed argument gives only |\\varphi_I+s\\Delta\\varphi_I-I_0|\\le R_0, while \\mathcal U requires the strict inequality \u003cR_0. Hypothesis (H2) and the correction estimate are both non-strict, so equality at s=1 is not excluded by the displayed inequalities, yet F and DF are used at the endpoint to define e^{(1)} and A^{(1)}. The earlier assertion that (H1) alone implies \\varphi(\\theta)\\in\\mathcal U has the same strict/non-strict issue for the action coordinate. A strict cumulative margin must be proved before composing the locally defined F with these points."
        }
      ]
    },
    "verdict": "wrong",
    "repair_hints": "Replace the displayed definition of A by the source formula with \\Omega_+^{-1}, or redo the linear quasi-Newton construction for the altered scalar. Define mu explicitly as a common bound for ||e||_rho and ||e'||_rho separately (or recompute every constant using a genuine sum bound). Finally, before invoking the local holomorphic map on \\varphi+s\\Delta\\varphi, prove a strict action-domain margin, e.g. use the cumulative bounds \\sum_{j\\le n} c^*\\mu^{(j)}/(\\gamma^2(\\delta^{(j)})^{2\\nu})\\le 2c^*c/(\\gamma^2\\delta_0^{2\\nu})\\le 2R_0/3\u003cR_0, and similarly clarify the input-curve membership; do not infer membership in the open disc from a non-strict \\le R_0 estimate alone."
  },
  "verification_report": {
    "summary": "I checked the cited arXiv source directly, including Theorem B and Section ParameterizationKam. The external theorem has the stated form and constants, and the proposed additional x-strip margin addresses the main extra localization need. Nevertheless the proof as written contains material errors in restating the iterative quantities and does not rigorously verify strict membership in the open action disc where local F must be evaluated. It therefore cannot be accepted as written.",
    "critical_errors": [
      {
        "location": "Paragraph recalling the induction constants, display defining A",
        "issue": "The source iterative lemma defines the scalar entering the quasi-Newton difference equations as A=\\Omega^{-1}\\Omega_+^{-1}(\\varphi_+')^{\\mathsf T}DF(\\varphi)J\\varphi' (in the source notation \\Omu=\\Omega_+^{-1}). The candidate instead writes A=\\Omega^{-1}\\Omega_+(\\varphi_+')^{\\mathsf T}DF(\\varphi)J\\varphi'. With the candidate's J convention, the coefficient of \\varphi_+' in DF(\\varphi)\\Omega^{-1}J\\varphi' is the source expression with \\Omega_+^{-1}, not the displayed one. The initial value happens to agree because \\Omega=\\Omega_+=1, but at later iterates the quoted source difference equations, the reducibility identity, and the estimate for A^{(1)}-A are not justified for the quantity displayed in the proof."
      },
      {
        "location": "Paragraph introducing the iterative lemma hypotheses: sentence defining mu, and the later sentence 'For the initial curve ... so mu^(0)=c'",
        "issue": "The proof first says that mu bounds ||e||_rho+||e'||_rho, whereas the source lemma uses mu as a common bound for ||e||_rho and ||e'||_rho separately. Under the literal sum-bound reading, the later choice mu^(0)=c is not implied by the hypotheses (which only give the component and derivative norms of u and v separately by c), and the recurrence formula for mu^(1) would not necessarily bound the corresponding sum. Thus the constants M0 and M1 used below are not established for the proof as written."
      }
    ],
    "gaps": [
      {
        "location": "Segment localization paragraph: action estimate ending 'Thus every segment point lies in \\mathcal U'",
        "issue": "For the action coordinate the displayed argument gives only |\\varphi_I+s\\Delta\\varphi_I-I_0|\\le R_0, while \\mathcal U requires the strict inequality \u003cR_0. Hypothesis (H2) and the correction estimate are both non-strict, so equality at s=1 is not excluded by the displayed inequalities, yet F and DF are used at the endpoint to define e^{(1)} and A^{(1)}. The earlier assertion that (H1) alone implies \\varphi(\\theta)\\in\\mathcal U has the same strict/non-strict issue for the action coordinate. A strict cumulative margin must be proved before composing the locally defined F with these points."
      }
    ]
  },
  "repair_hints": "Replace the displayed definition of A by the source formula with \\Omega_+^{-1}, or redo the linear quasi-Newton construction for the altered scalar. Define mu explicitly as a common bound for ||e||_rho and ||e'||_rho separately (or recompute every constant using a genuine sum bound). Finally, before invoking the local holomorphic map on \\varphi+s\\Delta\\varphi, prove a strict action-domain margin, e.g. use the cumulative bounds \\sum_{j\\le n} c^*\\mu^{(j)}/(\\gamma^2(\\delta^{(j)})^{2\\nu})\\le 2c^*c/(\\gamma^2\\delta_0^{2\\nu})\\le 2R_0/3\u003cR_0, and similarly clarify the input-curve membership; do not infer membership in the open disc from a non-strict \\le R_0 estimate alone.",
  "run_id": "redacted-run",
  "undefined_symbols": [
    "B(I)",
    "B(I_0)",
    "C_R(\\nu)",
    "DF(\\varphi(\\theta)",
    "DF(\\varphi)",
    "DF(\\varphi+\\Delta\\varphi)",
    "Delta",
    "F(\\Gamma)",
    "F(\\phi,I)",
    "F(\\pi(x)",
    "F(\\varphi(\\theta)",
    "F(\\varphi)",
    "F(\\varphi+\\Delta\\varphi)",
    "F(\\varphi^*(\\theta)",
    "F_I(\\varphi)",
    "I+",
    "I_0",
    "I_0+R_0",
    "I_0+q",
    "I_0+q(\\theta)",
    "M_0",
    "M_0+",
    "M_1",
    "O(e^2)",
    "Omega",
    "R_0",
    "V(\\varphi(\\theta)",
    "V(\\varphi)",
    "c_1",
    "c_2",
    "c_3",
    "e_I",
    "gamma",
    "omega",
    "p_+",
    "theta",
    "{E}"
  ],
  "stage": "verification"
}
<!-- hyra:end-body -->
