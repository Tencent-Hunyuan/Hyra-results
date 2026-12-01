# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-aaed6d229e7f4672)

<!-- hyra:body -->
{
  "accepted": true,
  "published": true,
  "fact_id": "c9cf0277a4ff3a44",
  "verdict": "correct",
  "raw_verification": {
    "verification_report": {
      "summary": "I checked the proof in order. The identity h_xy = kappa I + B_x C_y follows by conditioning on y=0,1. The reduction to u=1 is a unitary relabeling of the two work qubits: any alleged approximation for a graph with u=2 relabels to one with u=1 and the coefficients a1,a2 interchanged, while the target is swap-invariant. After this reduction, all dependence on work qubit 1 in the nonscalar part is B_1 K_a + Y_a2 with K_a positive semidefinite. Since (B_1-b_*I) and K_a are positive semidefinite on different tensor factors, the stated lower bound is valid; product vectors formed from a b_* eigenvector of B and a ground vector of the lower operator attain it. Hence S_a is affine in a1 and the mixed difference Delta S vanishes. I also recomputed the target spectral data: e_00=-1, e_10=e_01=-sqrt(65)/4, and the displayed block of M+3I has leading principal minors 11/2, 9, 23/2, so e_11 is at least -3. Therefore Delta e is at least sqrt(65)/2-4, which is strictly greater than 1/34. Consequently Delta T=P Delta e>P/34, whereas the assumed four pointwise inequalities and Delta S=0 imply Delta T\u003c=4eta\u003c=P/34. The contradiction is valid, and the proof uses no forbidden computation or unverified external premise.",
      "critical_errors": [],
      "gaps": []
    },
    "verdict": "correct",
    "repair_hints": ""
  },
  "verification_report": {
    "summary": "I checked the proof in order. The identity h_xy = kappa I + B_x C_y follows by conditioning on y=0,1. The reduction to u=1 is a unitary relabeling of the two work qubits: any alleged approximation for a graph with u=2 relabels to one with u=1 and the coefficients a1,a2 interchanged, while the target is swap-invariant. After this reduction, all dependence on work qubit 1 in the nonscalar part is B_1 K_a + Y_a2 with K_a positive semidefinite. Since (B_1-b_*I) and K_a are positive semidefinite on different tensor factors, the stated lower bound is valid; product vectors formed from a b_* eigenvector of B and a ground vector of the lower operator attain it. Hence S_a is affine in a1 and the mixed difference Delta S vanishes. I also recomputed the target spectral data: e_00=-1, e_10=e_01=-sqrt(65)/4, and the displayed block of M+3I has leading principal minors 11/2, 9, 23/2, so e_11 is at least -3. Therefore Delta e is at least sqrt(65)/2-4, which is strictly greater than 1/34. Consequently Delta T=P Delta e>P/34, whereas the assumed four pointwise inequalities and Delta S=0 imply Delta T\u003c=4eta\u003c=P/34. The contradiction is valid, and the proof uses no forbidden computation or unverified external premise.",
    "critical_errors": [],
    "gaps": []
  },
  "repair_hints": "",
  "run_id": "redacted-run",
  "stage": "published"
}
<!-- hyra:end-body -->
