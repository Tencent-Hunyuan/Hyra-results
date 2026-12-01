# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-db37889f7f4c4fe0)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "I read the proof in its written order and checked the C^{1,1} collar construction, the contraction/fixed-point step, uniqueness of the nearest point, the Lipschitz estimates, and the chart and Jacobian arguments. Those portions are broadly coherent under the stated smallness choices. However, the written proof contains a substantive invalid inference in the first-variation argument for d, and one displayed rigid-motion identity is inconsistent with the declared convention. The invalid first-variation step leaves the identification ∇d=ν(Y) unproved as written, and hence the downstream W^{2,∞} and p-Laplacian claims are not certified by this proof.",
      "critical_errors": [
        {
          "location": "Paragraph beginning 'We show ∇d=V at every interior point of the collar'; lower estimate after 'Since s=d(x)≤|x-y_h|=|v_h-h|'",
          "issue": "The inference is invalid. Let A=|v_h-h| and u=v_h/|v_h|. The proof has s≤A and, by convexity at v_h, A≥s_h-u·h. These are two lower bounds for A and do not imply s_h-s≥u·h. The needed comparison is missing; the displayed conclusion would require either convexity applied at x-y_h or an upper expansion of A with a quadratic error term. Thus the proof does not establish the lower first variation needed for ∇d=V."
        },
        {
          "location": "Displayed formula immediately before (5): x=θ_j(a)+sQ_j^{-1}ν_j(a)",
          "issue": "With the proof's convention θ_j(y')=q_j+Q_j(y',g_j(y')) and ν(θ_j(a))=Q_jν_j(a), the ambient normal-coordinate identity is x=θ_j(a)+sQ_jν_j(a), not x=θ_j(a)+sQ_j^{-1}ν_j(a). The next line is the correct chart-coordinate formula and later paragraphs use Q_j, but the displayed ambient identity as written is inconsistent and does not directly yield the subsequent ambient identity x=Y+dν(Y)."
        }
      ],
      "gaps": []
    },
    "verdict": "wrong",
    "repair_hints": "Make the rigid-motion convention consistent throughout: with the current definitions replace the Q_j^{-1} in the formula before (5) by Q_j, or redefine the chart convention and update every use. More importantly, repair the lower differentiability estimate. One valid route is to set w_h=x-y_h=v_h-h and write d(x+h)-d(x)=(|w_h+h|-|w_h|)+(|w_h|-s); the second term is nonnegative and convexity at w_h gives d(x+h)-d(x)≥(w_h/|w_h|)·h, whose unit vector tends to ν(y). Alternatively keep v_h but use the upper expansion |v_h-h|≤s_h-(v_h/|v_h|)·h+O(|h|^2/s_h). Then rederive ∇d=V, the W^{2,∞} conclusion, and the boundedness of Δ_p d."
  },
  "verification_report": {
    "summary": "I read the proof in its written order and checked the C^{1,1} collar construction, the contraction/fixed-point step, uniqueness of the nearest point, the Lipschitz estimates, and the chart and Jacobian arguments. Those portions are broadly coherent under the stated smallness choices. However, the written proof contains a substantive invalid inference in the first-variation argument for d, and one displayed rigid-motion identity is inconsistent with the declared convention. The invalid first-variation step leaves the identification ∇d=ν(Y) unproved as written, and hence the downstream W^{2,∞} and p-Laplacian claims are not certified by this proof.",
    "critical_errors": [
      {
        "location": "Paragraph beginning 'We show ∇d=V at every interior point of the collar'; lower estimate after 'Since s=d(x)≤|x-y_h|=|v_h-h|'",
        "issue": "The inference is invalid. Let A=|v_h-h| and u=v_h/|v_h|. The proof has s≤A and, by convexity at v_h, A≥s_h-u·h. These are two lower bounds for A and do not imply s_h-s≥u·h. The needed comparison is missing; the displayed conclusion would require either convexity applied at x-y_h or an upper expansion of A with a quadratic error term. Thus the proof does not establish the lower first variation needed for ∇d=V."
      },
      {
        "location": "Displayed formula immediately before (5): x=θ_j(a)+sQ_j^{-1}ν_j(a)",
        "issue": "With the proof's convention θ_j(y')=q_j+Q_j(y',g_j(y')) and ν(θ_j(a))=Q_jν_j(a), the ambient normal-coordinate identity is x=θ_j(a)+sQ_jν_j(a), not x=θ_j(a)+sQ_j^{-1}ν_j(a). The next line is the correct chart-coordinate formula and later paragraphs use Q_j, but the displayed ambient identity as written is inconsistent and does not directly yield the subsequent ambient identity x=Y+dν(Y)."
      }
    ],
    "gaps": []
  },
  "repair_hints": "Make the rigid-motion convention consistent throughout: with the current definitions replace the Q_j^{-1} in the formula before (5) by Q_j, or redefine the chart convention and update every use. More importantly, repair the lower differentiability estimate. One valid route is to set w_h=x-y_h=v_h-h and write d(x+h)-d(x)=(|w_h+h|-|w_h|)+(|w_h|-s); the second term is nonnegative and convexity at w_h gives d(x+h)-d(x)≥(w_h/|w_h|)·h, whose unit vector tends to ν(y). Alternatively keep v_h but use the upper expansion |v_h-h|≤s_h-(v_h/|v_h|)·h+O(|h|^2/s_h). Then rederive ∇d=V, the W^{2,∞} conclusion, and the boundedness of Δ_p d.",
  "run_id": "redacted-run",
  "stage": "verification"
}
<!-- hyra:end-body -->
