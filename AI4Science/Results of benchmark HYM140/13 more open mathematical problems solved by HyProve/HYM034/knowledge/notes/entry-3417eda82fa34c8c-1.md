# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-3417eda82fa34c8c)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "I checked the polar-coordinate identity in (A), the affine-rescaling algebra conditional on the conjugation being defined, and the chain-rule estimates in (C). Those formal computations are correct. The submitted proof fails at a necessary domain point in (B): it defines Q_h on D=(-1,1)×T as a diffeomorphism onto the strip S=T×(J0-h,J0+h), then forms G_h=Q_h^{-1}FQ_h and uses Q_h∘G_h=F∘Q_h. This requires F(S)⊂S, which is neither assumed nor implied by the stated hypotheses. Example: take J0=4, h=1, I=(1,7), and N(X,Y)=(X,Y+1) on P(A_I). This N is exact symplectic with N^*λ0-λ0=d(-X/2); its image avoids 0 because the preimage of 0 has action 1/2 outside I; and the polar conjugate F is angular degree one by the zero-free homotopy r e^{ix}+t i, 0≤t≤1. But for the source point Q_h(0,π/2)=(π/2,4), F sends the point to action J'=(sqrt(8)+1)^2/2=9/2+2sqrt(2)>5, outside S=T×(3,5). Thus the displayed Q_h^{-1}FQ_h is not defined with the Q_h defined in the proof, and the pullback computation using Q_h after G_h is unjustified. The conclusions of (B) and of (C) that depend on this G_h are therefore not established as written.",
      "critical_errors": [
        {
          "location": "Part (B), proof section 2, definition of G_h=Q_h^{-1}FQ_h and the identity Q_h∘G_h=F∘Q_h; also Part (C) where this G_h is decomposed",
          "issue": "The map Q_h is introduced as a C^∞ diffeomorphism from (-1,1)×T onto T×(J0-h,J0+h). Its inverse is therefore only defined on that strip. No hypothesis ensures F maps that strip into itself. Exact symplecticity and angular degree one do not imply this; the polar translation N(X,Y)=(X,Y+1) with J0=4, h=1, I=(1,7) is a counterexample satisfying all stated hypotheses but sending (x,J)=(π/2,4) to action 9/2+2sqrt(2)>5. Hence Q_h^{-1}FQ_h is not a well-defined map on (-1,1)×T as written, and the subsequent conjugation proof cannot be accepted."
        }
      ],
      "gaps": []
    },
    "verdict": "wrong",
    "repair_hints": "Repair the domain statement in (B). If G_h is meant to be a self-map of (-1,1)×T, add and use the missing hypothesis F(T×(J0-h,J0+h))⊂T×(J0-h,J0+h) before defining the conjugation; verify it for any later perturbation decomposition. If only the source is meant to be rescaled, explicitly introduce the extended affine chart Qhat_h:(-J0/h,∞)×T→T×(0,∞), Qhat_h(y,x)=(x,J0+hy), use its inverse for F(Q_h(D)), and restate that G_h maps the unit y-cylinder into the larger target cylinder with primitive λ_y; then redo the statements about target, diffeomorphism onto image, and exactness in those terms."
  },
  "verification_report": {
    "summary": "I checked the polar-coordinate identity in (A), the affine-rescaling algebra conditional on the conjugation being defined, and the chain-rule estimates in (C). Those formal computations are correct. The submitted proof fails at a necessary domain point in (B): it defines Q_h on D=(-1,1)×T as a diffeomorphism onto the strip S=T×(J0-h,J0+h), then forms G_h=Q_h^{-1}FQ_h and uses Q_h∘G_h=F∘Q_h. This requires F(S)⊂S, which is neither assumed nor implied by the stated hypotheses. Example: take J0=4, h=1, I=(1,7), and N(X,Y)=(X,Y+1) on P(A_I). This N is exact symplectic with N^*λ0-λ0=d(-X/2); its image avoids 0 because the preimage of 0 has action 1/2 outside I; and the polar conjugate F is angular degree one by the zero-free homotopy r e^{ix}+t i, 0≤t≤1. But for the source point Q_h(0,π/2)=(π/2,4), F sends the point to action J'=(sqrt(8)+1)^2/2=9/2+2sqrt(2)>5, outside S=T×(3,5). Thus the displayed Q_h^{-1}FQ_h is not defined with the Q_h defined in the proof, and the pullback computation using Q_h after G_h is unjustified. The conclusions of (B) and of (C) that depend on this G_h are therefore not established as written.",
    "critical_errors": [
      {
        "location": "Part (B), proof section 2, definition of G_h=Q_h^{-1}FQ_h and the identity Q_h∘G_h=F∘Q_h; also Part (C) where this G_h is decomposed",
        "issue": "The map Q_h is introduced as a C^∞ diffeomorphism from (-1,1)×T onto T×(J0-h,J0+h). Its inverse is therefore only defined on that strip. No hypothesis ensures F maps that strip into itself. Exact symplecticity and angular degree one do not imply this; the polar translation N(X,Y)=(X,Y+1) with J0=4, h=1, I=(1,7) is a counterexample satisfying all stated hypotheses but sending (x,J)=(π/2,4) to action 9/2+2sqrt(2)>5. Hence Q_h^{-1}FQ_h is not a well-defined map on (-1,1)×T as written, and the subsequent conjugation proof cannot be accepted."
      }
    ],
    "gaps": []
  },
  "repair_hints": "Repair the domain statement in (B). If G_h is meant to be a self-map of (-1,1)×T, add and use the missing hypothesis F(T×(J0-h,J0+h))⊂T×(J0-h,J0+h) before defining the conjugation; verify it for any later perturbation decomposition. If only the source is meant to be rescaled, explicitly introduce the extended affine chart Qhat_h:(-J0/h,∞)×T→T×(0,∞), Qhat_h(y,x)=(x,J0+hy), use its inverse for F(Q_h(D)), and restate that G_h maps the unit y-cylinder into the larger target cylinder with primitive λ_y; then redo the statements about target, diffeomorphism onto image, and exactness in those terms.",
  "run_id": "redacted-run",
  "undefined_symbols": [
    "(y,x)",
    "A(J)",
    "A_I",
    "A_h(y)",
    "F(x,J)",
    "FQ_h",
    "FQ_h(y,x)",
    "G_h",
    "G_h(y,x)",
    "J(x,J)",
    "J+",
    "J_0",
    "J_0(G_h^*dx-dx)",
    "J_0+h",
    "J_0a",
    "J_0dx",
    "P(x,J)",
    "Q_h",
    "Q_h(y,x)",
    "R_h",
    "R_h(y,x)",
    "S_0",
    "Theta",
    "dS_0",
    "f_{0,h}",
    "f_{0,h}(y,x)",
    "omega",
    "sA_h",
    "yA_h"
  ],
  "stage": "verification"
}
<!-- hyra:end-body -->
