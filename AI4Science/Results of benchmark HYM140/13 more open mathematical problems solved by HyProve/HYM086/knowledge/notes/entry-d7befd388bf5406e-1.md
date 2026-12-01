# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-d7befd388bf5406e)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "I read the full proof in written order. The cutoff lemma, shell reductions, base Hessian identity, first-term comparison and final passage from H to s are internally consistent. However, in the Hessian second-term comparison the proof uses a pointwise estimate for the derivative of phi G^2 that is not implied by the shell hypotheses and is false in general: G may have a simple zero with nonzero gradient. This invalidates the displayed comparison (14), so (15)-(16) and the final coercivity constant are not established. Therefore the proof is not accepted.",
      "critical_errors": [
        {
          "location": "Step 3, Hessian comparison, paragraph beginning \"For the second term in (10)\"; the display involving \\nabla(\\phi G^2) and the following estimates for \\nabla(H_t^2/w_t) and \\nabla(H_t^2/w_t-H_*^2/(c_0\\phi)), leading to (14)",
          "issue": "From (5)-(7) one has \\phi|\\nabla G|\\le C\\vartheta|\\nabla\\phi|, so \\nabla(\\phi G^2)=G^2\\nabla\\phi+2\\phi G\\nabla G can only be bounded pointwise by C(|G|^2+\\vartheta|G|)|\\nabla\\phi|. The claimed bound C G^2|\\nabla\\phi| would require \\nabla G to vanish wherever G vanishes. The shell permits smooth differences G with \\int \\phi^p G=0, a simple zero and nonzero gradient there, so no constant depending only on the fixed data can make that bound valid. Consequently the proof of (14), and hence of (15), (16) and (US-rel), is invalid."
        }
      ],
      "gaps": [
        {
          "location": "Step 3, estimate (14) before lower bound (16)",
          "issue": "The missing ingredient is a uniform quadratic bound for the terms containing \\phi G\\nabla G in the second Hessian term. The argument must show, under the stated assumptions, an estimate of size O(\\vartheta)||H||_\\phi^2 for integrals such as \\int |\\nabla\\phi|^{p-1}\\phi |G||\\nabla G|; no such derivation is supplied."
        }
      ]
    },
    "verdict": "wrong",
    "repair_hints": "Repair the Hessian comparison before (14). Keep the \\phi G\\nabla G contribution, or assume/prove the stronger relative bound \\phi|\\nabla G|\\le C|G||\\nabla\\phi|, which is not part of the statement, and establish a quadratic estimate for the entire second-term difference. In particular a valid proof would need to justify and control terms of the form \\int |\\nabla\\phi|^{p-1}\\phi |G||\\nabla G| by C\\vartheta||H||_\\phi^2, including any needed boundary/regularity argument. Then rederive (14)-(16) and the final implication. As written, the deduction from (7) to (14) is not sound."
  },
  "verification_report": {
    "summary": "I read the full proof in written order. The cutoff lemma, shell reductions, base Hessian identity, first-term comparison and final passage from H to s are internally consistent. However, in the Hessian second-term comparison the proof uses a pointwise estimate for the derivative of phi G^2 that is not implied by the shell hypotheses and is false in general: G may have a simple zero with nonzero gradient. This invalidates the displayed comparison (14), so (15)-(16) and the final coercivity constant are not established. Therefore the proof is not accepted.",
    "critical_errors": [
      {
        "location": "Step 3, Hessian comparison, paragraph beginning \"For the second term in (10)\"; the display involving \\nabla(\\phi G^2) and the following estimates for \\nabla(H_t^2/w_t) and \\nabla(H_t^2/w_t-H_*^2/(c_0\\phi)), leading to (14)",
        "issue": "From (5)-(7) one has \\phi|\\nabla G|\\le C\\vartheta|\\nabla\\phi|, so \\nabla(\\phi G^2)=G^2\\nabla\\phi+2\\phi G\\nabla G can only be bounded pointwise by C(|G|^2+\\vartheta|G|)|\\nabla\\phi|. The claimed bound C G^2|\\nabla\\phi| would require \\nabla G to vanish wherever G vanishes. The shell permits smooth differences G with \\int \\phi^p G=0, a simple zero and nonzero gradient there, so no constant depending only on the fixed data can make that bound valid. Consequently the proof of (14), and hence of (15), (16) and (US-rel), is invalid."
      }
    ],
    "gaps": [
      {
        "location": "Step 3, estimate (14) before lower bound (16)",
        "issue": "The missing ingredient is a uniform quadratic bound for the terms containing \\phi G\\nabla G in the second Hessian term. The argument must show, under the stated assumptions, an estimate of size O(\\vartheta)||H||_\\phi^2 for integrals such as \\int |\\nabla\\phi|^{p-1}\\phi |G||\\nabla G|; no such derivation is supplied."
      }
    ]
  },
  "repair_hints": "Repair the Hessian comparison before (14). Keep the \\phi G\\nabla G contribution, or assume/prove the stronger relative bound \\phi|\\nabla G|\\le C|G||\\nabla\\phi|, which is not part of the statement, and establish a quadratic estimate for the entire second-term difference. In particular a valid proof would need to justify and control terms of the form \\int |\\nabla\\phi|^{p-1}\\phi |G||\\nabla G| by C\\vartheta||H||_\\phi^2, including any needed boundary/regularity argument. Then rederive (14)-(16) and the final implication. As written, the deduction from (7) to (14) is not sound.",
  "run_id": "redacted-run",
  "stage": "verification"
}
<!-- hyra:end-body -->
