# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-8afb1eb84f6b4caf)

<!-- hyra:body -->
{
  "accepted": true,
  "published": true,
  "fact_id": "63e801776d7dfa71",
  "verdict": "correct",
  "raw_verification": {
    "verification_report": {
      "summary": "I checked the branch diagonalization in the displayed invertible bit coordinates, including the normalization constant and the signs defining the positive Schmidt coefficients. This validates the three contraction descriptions: same support gives operator norm rho with rho the stated unique largest Schmidt coefficient, one common work qubit gives a partial isometry scaled by 1/2 with the stated slice singular subspaces, and disjoint supports give a rank-one partial isometry. Using a nonnegative top eigenvector gives U^2 \u003c= p^T M p \u003c= theta U. Equality forces p to be a positive theta-eigenvector and every pairwise bound to be sharp. Sharpness for the disjoint pair E,G gives the claimed common-tail factorization, while sharpness for the adjacent pair E,F forces zeta_E to lie in the F-slice range. These conclusions are incompatible: after interpreting the tensor factors by the stated canonical reordering, contraction with G^0 yields the displayed equation in q and F-mediators; evaluating at q=1 on the two disjoint supports forces both projected coefficient vectors to vanish, contradicting the unit norm of the common tail. Hence equality U=theta is impossible and the asserted strict inequality follows from the finite-dimensional attainment of the maximum. I found no critical error or material proof gap.",
      "critical_errors": [],
      "gaps": []
    },
    "verdict": "correct",
    "repair_hints": ""
  },
  "verification_report": {
    "summary": "I checked the branch diagonalization in the displayed invertible bit coordinates, including the normalization constant and the signs defining the positive Schmidt coefficients. This validates the three contraction descriptions: same support gives operator norm rho with rho the stated unique largest Schmidt coefficient, one common work qubit gives a partial isometry scaled by 1/2 with the stated slice singular subspaces, and disjoint supports give a rank-one partial isometry. Using a nonnegative top eigenvector gives U^2 \u003c= p^T M p \u003c= theta U. Equality forces p to be a positive theta-eigenvector and every pairwise bound to be sharp. Sharpness for the disjoint pair E,G gives the claimed common-tail factorization, while sharpness for the adjacent pair E,F forces zeta_E to lie in the F-slice range. These conclusions are incompatible: after interpreting the tensor factors by the stated canonical reordering, contraction with G^0 yields the displayed equation in q and F-mediators; evaluating at q=1 on the two disjoint supports forces both projected coefficient vectors to vanish, contradicting the unit norm of the common tail. Hence equality U=theta is impossible and the asserted strict inequality follows from the finite-dimensional attainment of the maximum. I found no critical error or material proof gap.",
    "critical_errors": [],
    "gaps": []
  },
  "repair_hints": "",
  "run_id": "redacted-run",
  "stage": "published"
}
<!-- hyra:end-body -->
