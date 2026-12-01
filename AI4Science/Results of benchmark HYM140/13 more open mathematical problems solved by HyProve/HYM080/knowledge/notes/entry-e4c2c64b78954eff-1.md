# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-e4c2c64b78954eff)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "I checked the statement, the clipped extension, and the Duhamel/quotient reductions. The extension Lipschitz claim and the formal linearization identities are coherent. However the central linear positivity lemma contains a false exponential change of variables: with the stated Q=e^{-Mt}q the coefficient is c-M, not c+M. Therefore the written Picard positivity argument does not prove the lemma. Since the lemma is then used for a>=0, 1-a>=0, the uniqueness argument as written, and w=b-a, the submitted proof is not accepted. The final implication is present; the defect is in the proof of the comparison principle, not necessarily in the theorem.",
      "critical_errors": [
        {
          "location": "Paragraph beginning 'We use the following elementary linear fact', positivity claim for q_t=Delta q+cq with |c|\u003c=M",
          "issue": "The proof sets Q=e^{-Mt}q and then asserts Q_t=Delta Q+(c+M)Q and the corresponding mild formula with coefficient c+M. This is false. Differentiating Q=e^{-Mt}q gives Q_t=e^{-Mt}(q_t-Mq)=Delta Q+(c-M)Q. Since |c|\u003c=M, c-M\u003c=0, so the subsequent nonnegative Picard iteration based on c+M is not justified for the defined Q. The displayed equation would follow from Q=e^{Mt}q instead. This invalidates the written verification of nonnegativity and all comparison conclusions that invoke it."
        }
      ],
      "gaps": []
    },
    "verdict": "wrong",
    "repair_hints": "Correct the homogeneous positivity lemma by using Q=e^{Mt}q (equivalently q=e^{-Mt}Q), for which Q_t=Delta Q+(c+M)Q and the displayed nonnegative Duhamel/Picard iteration applies. Provide the finite-interval convergence estimate explicitly, then redo the applications to a and 1-a and the estimate for w=b-a. Also state the boundedness assumptions on coefficients and source terms in the inhomogeneous Picard lemma."
  },
  "verification_report": {
    "summary": "I checked the statement, the clipped extension, and the Duhamel/quotient reductions. The extension Lipschitz claim and the formal linearization identities are coherent. However the central linear positivity lemma contains a false exponential change of variables: with the stated Q=e^{-Mt}q the coefficient is c-M, not c+M. Therefore the written Picard positivity argument does not prove the lemma. Since the lemma is then used for a>=0, 1-a>=0, the uniqueness argument as written, and w=b-a, the submitted proof is not accepted. The final implication is present; the defect is in the proof of the comparison principle, not necessarily in the theorem.",
    "critical_errors": [
      {
        "location": "Paragraph beginning 'We use the following elementary linear fact', positivity claim for q_t=Delta q+cq with |c|\u003c=M",
        "issue": "The proof sets Q=e^{-Mt}q and then asserts Q_t=Delta Q+(c+M)Q and the corresponding mild formula with coefficient c+M. This is false. Differentiating Q=e^{-Mt}q gives Q_t=e^{-Mt}(q_t-Mq)=Delta Q+(c-M)Q. Since |c|\u003c=M, c-M\u003c=0, so the subsequent nonnegative Picard iteration based on c+M is not justified for the defined Q. The displayed equation would follow from Q=e^{Mt}q instead. This invalidates the written verification of nonnegativity and all comparison conclusions that invoke it."
      }
    ],
    "gaps": []
  },
  "repair_hints": "Correct the homogeneous positivity lemma by using Q=e^{Mt}q (equivalently q=e^{-Mt}Q), for which Q_t=Delta Q+(c+M)Q and the displayed nonnegative Duhamel/Picard iteration applies. Provide the finite-interval convergence estimate explicitly, then redo the applications to a and 1-a and the estimate for w=b-a. Also state the boundedness assumptions on coefficients and source terms in the inhomogeneous Picard lemma.",
  "run_id": "redacted-run",
  "stage": "verification"
}
<!-- hyra:end-body -->
