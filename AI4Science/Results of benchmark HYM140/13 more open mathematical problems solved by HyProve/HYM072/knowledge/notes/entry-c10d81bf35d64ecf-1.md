# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-c10d81bf35d64ecf)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "I checked the algebraic reduction h_xy = gamma I + rho Pi_{0,y} + C_x D_y, the C-port shift, the block argument for E_A/E_B, the ground-state expectation estimate, and the final Z-port estimate. The main strategy is coherent and most displayed identities are correct, but one displayed variational computation is mathematically false. Since that computation is offered as the first proof of epsilon \u003c a, which is then used in the eigenvalue-ratio estimates, the proof cannot be accepted as written under the zero-error/zero-gap rule.",
      "critical_errors": [
        {
          "location": "First spectral bound for G: Rayleigh quotient of the vector (1,tau,tau,0) for the matrix M in (3)",
          "issue": "The displayed quotient is false. Direct multiplication gives quadratic form a + tau^2(d1+d2) - 4a tau and squared norm 1 + 2 tau^2, so the numerator should not be a + 2 tau^2(d1+d2) - 4a tau. Consequently the stated derivation of epsilon \u003c a from this displayed formula is invalid as written."
        }
      ],
      "gaps": []
    },
    "verdict": "wrong",
    "repair_hints": "Correct the variational calculation for (1,tau,tau,0): its Rayleigh quotient is [a + tau^2(d1+d2) - 4a tau]/[1 + 2 tau^2], and positivity for small tau>0 still gives epsilon\u003ca because tau(d1+d2-2a)\u003c4a. Alternatively, after proving the nonnegative ground vector has all coordinates strictly positive, use row 0 of M psi = epsilon psi, (a-epsilon)theta0 = a(theta1+theta2), to get epsilon\u003ca directly. Then restate every later bound that invokes epsilon\u003ca."
  },
  "verification_report": {
    "summary": "I checked the algebraic reduction h_xy = gamma I + rho Pi_{0,y} + C_x D_y, the C-port shift, the block argument for E_A/E_B, the ground-state expectation estimate, and the final Z-port estimate. The main strategy is coherent and most displayed identities are correct, but one displayed variational computation is mathematically false. Since that computation is offered as the first proof of epsilon \u003c a, which is then used in the eigenvalue-ratio estimates, the proof cannot be accepted as written under the zero-error/zero-gap rule.",
    "critical_errors": [
      {
        "location": "First spectral bound for G: Rayleigh quotient of the vector (1,tau,tau,0) for the matrix M in (3)",
        "issue": "The displayed quotient is false. Direct multiplication gives quadratic form a + tau^2(d1+d2) - 4a tau and squared norm 1 + 2 tau^2, so the numerator should not be a + 2 tau^2(d1+d2) - 4a tau. Consequently the stated derivation of epsilon \u003c a from this displayed formula is invalid as written."
      }
    ],
    "gaps": []
  },
  "repair_hints": "Correct the variational calculation for (1,tau,tau,0): its Rayleigh quotient is [a + tau^2(d1+d2) - 4a tau]/[1 + 2 tau^2], and positivity for small tau>0 still gives epsilon\u003ca because tau(d1+d2-2a)\u003c4a. Alternatively, after proving the nonnegative ground vector has all coordinates strictly positive, use row 0 of M psi = epsilon psi, (a-epsilon)theta0 = a(theta1+theta2), to get epsilon\u003ca directly. Then restate every later bound that invokes epsilon\u003ca.",
  "run_id": "redacted-run",
  "stage": "verification"
}
<!-- hyra:end-body -->
