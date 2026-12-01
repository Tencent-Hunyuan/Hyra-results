# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-1d320bbc3e824ffa)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "I checked the conditional cycle argument in written order. The turn lower bounds from F031/F049, the graph-count forcing all vertical edges to be signed with +e1 displacement, the pairing/AM-GM product bound, the asymptotic expansions, and the final F037 endpoint criterion are coherent. However the proof contains a critical F022 transport error in the signed-edge estimate: after the stated time reversal for an anti-commuting isometry the coordinate trajectory satisfies the displayed forward system, not the reversed vector field used in the proof. Thus (3) is not justified as written.",
      "critical_errors": [
        {
          "location": "Proof, paragraph beginning \"For an edge segment\", signed-edge case leading to (3)",
          "issue": "The proof states that a signed edge has longitudinal ODE \\(\\eta'=-\\cos\\xi\\sin\\eta+\\epsilon a_\\eta\\) with \\(\\eta:\\pi-\\delta\\to\\delta\\). Under the definition of an F022-coordinate this is incompatible with the stated time convention. If \\(\\sigma(g)=+1\\), the transformed equation is \\(\\eta'=\\cos\\xi\\sin\\eta+\\epsilon a_\\eta\\). If \\(\\sigma(g)=-1\\), the definition reverses time, \\(w(t)=g z(e_j-t)\\), and the same displayed forward equation \\(w'=V(w)+\\epsilon\\tilde a\\) holds. The minus-sign equation is the unreversed anti-transport, which is expressly not allowed; therefore the comparison yielding \\(e_j\\ge I_{\\epsilon,\\delta}\\) lacks the stated dynamical premise."
        }
      ],
      "gaps": []
    },
    "verdict": "wrong",
    "repair_hints": "Repair the signed-edge coordinate step before publication. Keep the stated F022 time-reversal convention and redo the edge estimate with the correct forward equation; the desired lower bound can be obtained from \\(\\eta'\\ge-\\sin\\eta-\\epsilon\\) when the signed endpoint order is available. Also reconcile the stated signed-edge order \\(\\pi-\\delta\\to\\delta\\) with the requirement \\(|\\xi|\u003c\\pi/2\\) and the ordered anti-transport in F022, or explicitly change the definition and proof consistently. As written, the edge estimate (3) is not established."
  },
  "verification_report": {
    "summary": "I checked the conditional cycle argument in written order. The turn lower bounds from F031/F049, the graph-count forcing all vertical edges to be signed with +e1 displacement, the pairing/AM-GM product bound, the asymptotic expansions, and the final F037 endpoint criterion are coherent. However the proof contains a critical F022 transport error in the signed-edge estimate: after the stated time reversal for an anti-commuting isometry the coordinate trajectory satisfies the displayed forward system, not the reversed vector field used in the proof. Thus (3) is not justified as written.",
    "critical_errors": [
      {
        "location": "Proof, paragraph beginning \"For an edge segment\", signed-edge case leading to (3)",
        "issue": "The proof states that a signed edge has longitudinal ODE \\(\\eta'=-\\cos\\xi\\sin\\eta+\\epsilon a_\\eta\\) with \\(\\eta:\\pi-\\delta\\to\\delta\\). Under the definition of an F022-coordinate this is incompatible with the stated time convention. If \\(\\sigma(g)=+1\\), the transformed equation is \\(\\eta'=\\cos\\xi\\sin\\eta+\\epsilon a_\\eta\\). If \\(\\sigma(g)=-1\\), the definition reverses time, \\(w(t)=g z(e_j-t)\\), and the same displayed forward equation \\(w'=V(w)+\\epsilon\\tilde a\\) holds. The minus-sign equation is the unreversed anti-transport, which is expressly not allowed; therefore the comparison yielding \\(e_j\\ge I_{\\epsilon,\\delta}\\) lacks the stated dynamical premise."
      }
    ],
    "gaps": []
  },
  "repair_hints": "Repair the signed-edge coordinate step before publication. Keep the stated F022 time-reversal convention and redo the edge estimate with the correct forward equation; the desired lower bound can be obtained from \\(\\eta'\\ge-\\sin\\eta-\\epsilon\\) when the signed endpoint order is available. Also reconcile the stated signed-edge order \\(\\pi-\\delta\\to\\delta\\) with the requirement \\(|\\xi|\u003c\\pi/2\\) and the ordered anti-transport in F022, or explicitly change the definition and proof consistently. As written, the edge estimate (3) is not established.",
  "run_id": "redacted-run",
  "stage": "verification"
}
<!-- hyra:end-body -->
