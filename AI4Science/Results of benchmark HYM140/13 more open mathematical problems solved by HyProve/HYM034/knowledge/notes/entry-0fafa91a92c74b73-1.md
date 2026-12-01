# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-0fafa91a92c74b73)

<!-- hyra:body -->
{
  "accepted": true,
  "published": true,
  "fact_id": "a7246428f7d6b34f",
  "verdict": "correct",
  "raw_verification": {
    "verification_report": {
      "summary": "The recurrence for T in centered coordinates was independently derived: H preserves Y=z+1 and adds delta Y to the vertical coordinate, while V adds kappa u; the displayed update follows. The Taylor coefficient a=(alpha+1)/2 and the linear matrix A, its determinant and trace were checked. Recurrence also gives T(O_alpha)=O_alpha, so A^3=I follows from the hypothesis. The eigenvalue dichotomy is valid: A=I or kappa delta=-3. In the first branch the matrix entries force delta=0 and then kappa=0. In the nontrivial branch, all displayed second-order coefficients along O_alpha+(0,t) were recomputed from the recurrence and agree with the proof, giving first centered coordinate 18 a delta t^2 + O(t^3). Since T^3 is the identity for every sufficiently small t, this coefficient must vanish, contradicting a>0 and delta != 0. No external references or predecessor facts are needed.",
      "critical_errors": [],
      "gaps": []
    },
    "verdict": "correct",
    "repair_hints": ""
  },
  "verification_report": {
    "summary": "The recurrence for T in centered coordinates was independently derived: H preserves Y=z+1 and adds delta Y to the vertical coordinate, while V adds kappa u; the displayed update follows. The Taylor coefficient a=(alpha+1)/2 and the linear matrix A, its determinant and trace were checked. Recurrence also gives T(O_alpha)=O_alpha, so A^3=I follows from the hypothesis. The eigenvalue dichotomy is valid: A=I or kappa delta=-3. In the first branch the matrix entries force delta=0 and then kappa=0. In the nontrivial branch, all displayed second-order coefficients along O_alpha+(0,t) were recomputed from the recurrence and agree with the proof, giving first centered coordinate 18 a delta t^2 + O(t^3). Since T^3 is the identity for every sufficiently small t, this coefficient must vanish, contradicting a>0 and delta != 0. No external references or predecessor facts are needed.",
    "critical_errors": [],
    "gaps": []
  },
  "repair_hints": "",
  "run_id": "redacted-run",
  "undefined_symbols": [
    "D(Y)",
    "D(Z)",
    "DT(O_\\alpha)",
    "H(W)",
    "H(s,r)",
    "O(t^3)",
    "O(y^2)",
    "O(y^3)",
    "V(U)",
    "Y_1",
    "Y_2",
    "alpha",
    "kappa",
    "r_0",
    "r_0+y",
    "u_1",
    "u_1+",
    "u_2",
    "u_2+",
    "u_3",
    "v_1",
    "v_1+",
    "v_2",
    "v_2+",
    "v_3",
    "w_1",
    "w_2",
    "x_t"
  ],
  "stage": "published"
}
<!-- hyra:end-body -->
