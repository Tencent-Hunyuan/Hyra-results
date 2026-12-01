# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-f8ec5f1cb6bd47da)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "I checked the hypotheses for the active predecessor and followed the candidate proof in order. The affine-periodic representation, periodicity, time Lipschitz bounds, sub/superadditivity, integer-time and real-time limits, and the proposed controllability scheme were all examined. The argument is not accepted because the reverse-reflection paragraph uses the wrong controlled dynamics: it omits the factor A from the drift when proving that the reversed curve is admissible. Since A is arbitrary and positive, the written calculation does not establish the connection time bound required for the uniform spatial spread and hence for lambda = mu.",
      "critical_errors": [
        {
          "location": "Uniform-spread section, in the paragraph constructing the reverse path from the endpoint reached from w=Jz'.",
          "issue": "The candidate writes `Y'(sigma_2-s)=V(Y(sigma_2-s))+alpha(sigma_2-s)=V(Z(s))+alpha(sigma_2-s)` after stating `DJ=-I`. But admissible paths satisfy `dot Y = A V(Y) + alpha`, not `dot Y = V(Y)+alpha`. For general A>0 this displayed equality is false and proves admissibility only for the wrong vector field. The correct computation would carry the factor A using `V(Jx)=V(x)`. Without it, the subsequent concatenation from z to a lattice translate of z', the bound `|R_t(z)-R_t(z')| \u003c= B`, and the comparison forcing `lambda=mu` are not verified as written."
        }
      ],
      "gaps": []
    },
    "verdict": "wrong",
    "repair_hints": "In the reverse-reflection computation, write `Z'(s)=-DJ Y'(sigma_2-s)=Y'(sigma_2-s)=A V(Y(sigma_2-s))+alpha(sigma_2-s)=A V(Z(s))+alpha(sigma_2-s)`, using `V(Jx)=V(x)`; then recheck the duration and reward estimates for the concatenated path and the derivation of `b_t-a_t\u003c=B`, `lambda=mu`, and uniform convergence. With that algebraic correction, the intended argument should be reaudited."
  },
  "verification_report": {
    "summary": "I checked the hypotheses for the active predecessor and followed the candidate proof in order. The affine-periodic representation, periodicity, time Lipschitz bounds, sub/superadditivity, integer-time and real-time limits, and the proposed controllability scheme were all examined. The argument is not accepted because the reverse-reflection paragraph uses the wrong controlled dynamics: it omits the factor A from the drift when proving that the reversed curve is admissible. Since A is arbitrary and positive, the written calculation does not establish the connection time bound required for the uniform spatial spread and hence for lambda = mu.",
    "critical_errors": [
      {
        "location": "Uniform-spread section, in the paragraph constructing the reverse path from the endpoint reached from w=Jz'.",
        "issue": "The candidate writes `Y'(sigma_2-s)=V(Y(sigma_2-s))+alpha(sigma_2-s)=V(Z(s))+alpha(sigma_2-s)` after stating `DJ=-I`. But admissible paths satisfy `dot Y = A V(Y) + alpha`, not `dot Y = V(Y)+alpha`. For general A>0 this displayed equality is false and proves admissibility only for the wrong vector field. The correct computation would carry the factor A using `V(Jx)=V(x)`. Without it, the subsequent concatenation from z to a lattice translate of z', the bound `|R_t(z)-R_t(z')| \u003c= B`, and the comparison forcing `lambda=mu` are not verified as written."
      }
    ],
    "gaps": []
  },
  "repair_hints": "In the reverse-reflection computation, write `Z'(s)=-DJ Y'(sigma_2-s)=Y'(sigma_2-s)=A V(Y(sigma_2-s))+alpha(sigma_2-s)=A V(Z(s))+alpha(sigma_2-s)`, using `V(Jx)=V(x)`; then recheck the duration and reward estimates for the concatenated path and the derivation of `b_t-a_t\u003c=B`, `lambda=mu`, and uniform convergence. With that algebraic correction, the intended argument should be reaudited.",
  "run_id": "redacted-run",
  "stage": "verification"
}
<!-- hyra:end-body -->
