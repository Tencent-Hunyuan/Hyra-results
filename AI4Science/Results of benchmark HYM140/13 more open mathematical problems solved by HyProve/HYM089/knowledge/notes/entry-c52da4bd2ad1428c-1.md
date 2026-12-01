# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-c52da4bd2ad1428c)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "I checked the F033/F007 reduction, the parameter calibration, the profile estimates, and the final inversion. The reduction and inversion would be valid for a genuine continuous 2pi-periodic subsolution. The submitted proof, however, does not construct such an object on the full torus and also leaves final/auxiliary claims insufficiently specified, so it cannot be accepted.",
      "critical_errors": [
        {
          "location": "Outer data definitions of w, Psi, B and H_out through Assembly and seams; final application of F007",
          "issue": "F007 requires phi_A in C(T^2), period 2pi in both spatial variables, and the cell inequality at every torus point. The construction is only made for the strip 0\u003c=y\u003c=pi (the x=0 chart even uses H_pi(s, pi-y)). If the displayed formulas are read literally for all y, they are not 2pi-periodic: Psi(0)=1 and Psi(2pi)=0, hence B(0)=1 while B(2pi)=1/2 and H_out(x,0) differs from H_out(x,2pi) on most of the outer interval. No periodic extension, matching proof, or viscosity estimate on pi\u003cy\u003c2pi is supplied. Thus the asserted phi_A is not shown to lie in C(T^2), and the F007 conclusion is not available as written."
        }
      ],
      "gaps": [
        {
          "location": "Statement, final sentence beginning \"In particular, C006 holds\"",
          "issue": "Hard Prohibition P6: statement is not self-contained; the reader cannot determine the hypotheses from the statement alone. The final assertion invokes C006, which is neither defined in the statement nor included in the supplied trusted predecessor/definition snapshot; the statement also refers to PROBLEM.md for the effective Hamiltonian. The preceding displayed inequality is self-contained relative to the F033 notation, but the added C006 implication is not checkable from admissible statement evidence."
        },
        {
          "location": "Paragraph deriving (38) and (39) from (37)",
          "issue": "The text only gives upper bounds for G when s>=0 and for F when s\u003c=0, and then says that if any selector is active the relevant integral is bounded below. This does not by itself prove the contrapositive needed outside the region where H_pi is identically B: for example, with s>=0 and y very small, F may be active while only the displayed G bound controls y. One needs an explicit case argument using F+G=I, I/(k Delta)>=1+8 ell, and the constancy of B near y=0,pi to show the complementary selector is also active or H_pi equals B in a neighborhood. The same case split is required for the all-s claim (39) before it is used to match seams and bound the norm term."
        }
      ]
    },
    "verdict": "wrong",
    "repair_hints": "Restate the result without undefined research labels, or define the exact mathematical content of C006 and the effective Hamiltonian used. Define H and phi_A on the whole 2pi x 2pi torus; an even reflection in x2 about 0 and pi is a plausible repair, but the proof must state it, verify the endpoint C1 matching (uniformly in s), and check the reflected cell inequality and periodicity. Finally, supply the missing case proof for (38)-(39), explicitly using F+G=I and I/(k Delta)>=1+8 ell to identify the actual B-regions, then redo the Z^2/X estimate from that justified lower bound on sin y."
  },
  "verification_report": {
    "summary": "I checked the F033/F007 reduction, the parameter calibration, the profile estimates, and the final inversion. The reduction and inversion would be valid for a genuine continuous 2pi-periodic subsolution. The submitted proof, however, does not construct such an object on the full torus and also leaves final/auxiliary claims insufficiently specified, so it cannot be accepted.",
    "critical_errors": [
      {
        "location": "Outer data definitions of w, Psi, B and H_out through Assembly and seams; final application of F007",
        "issue": "F007 requires phi_A in C(T^2), period 2pi in both spatial variables, and the cell inequality at every torus point. The construction is only made for the strip 0\u003c=y\u003c=pi (the x=0 chart even uses H_pi(s, pi-y)). If the displayed formulas are read literally for all y, they are not 2pi-periodic: Psi(0)=1 and Psi(2pi)=0, hence B(0)=1 while B(2pi)=1/2 and H_out(x,0) differs from H_out(x,2pi) on most of the outer interval. No periodic extension, matching proof, or viscosity estimate on pi\u003cy\u003c2pi is supplied. Thus the asserted phi_A is not shown to lie in C(T^2), and the F007 conclusion is not available as written."
      }
    ],
    "gaps": [
      {
        "location": "Statement, final sentence beginning \"In particular, C006 holds\"",
        "issue": "Hard Prohibition P6: statement is not self-contained; the reader cannot determine the hypotheses from the statement alone. The final assertion invokes C006, which is neither defined in the statement nor included in the supplied trusted predecessor/definition snapshot; the statement also refers to PROBLEM.md for the effective Hamiltonian. The preceding displayed inequality is self-contained relative to the F033 notation, but the added C006 implication is not checkable from admissible statement evidence."
      },
      {
        "location": "Paragraph deriving (38) and (39) from (37)",
        "issue": "The text only gives upper bounds for G when s>=0 and for F when s\u003c=0, and then says that if any selector is active the relevant integral is bounded below. This does not by itself prove the contrapositive needed outside the region where H_pi is identically B: for example, with s>=0 and y very small, F may be active while only the displayed G bound controls y. One needs an explicit case argument using F+G=I, I/(k Delta)>=1+8 ell, and the constancy of B near y=0,pi to show the complementary selector is also active or H_pi equals B in a neighborhood. The same case split is required for the all-s claim (39) before it is used to match seams and bound the norm term."
      }
    ]
  },
  "repair_hints": "Restate the result without undefined research labels, or define the exact mathematical content of C006 and the effective Hamiltonian used. Define H and phi_A on the whole 2pi x 2pi torus; an even reflection in x2 about 0 and pi is a plausible repair, but the proof must state it, verify the endpoint C1 matching (uniformly in s), and check the reflected cell inequality and periodicity. Finally, supply the missing case proof for (38)-(39), explicitly using F+G=I and I/(k Delta)>=1+8 ell to identify the actual B-regions, then redo the Z^2/X estimate from that justified lower bound on sin y.",
  "run_id": "redacted-run",
  "stage": "verification"
}
<!-- hyra:end-body -->
