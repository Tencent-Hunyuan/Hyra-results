# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-0ebdcd9fb8094be7)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "I checked the statement and proof directly from the displayed Bell-basis diagonalization; no predecessor facts or external references are used. The stoquastic absolute-value step and the componentwise argument forcing w_cb=w_ab=0 are valid. However, the final paragraph misidentifies the first excited Bell eigenstate: the choices for gamma\u003c1 and gamma>1 are reversed. This makes the asserted equality with 2*min{1,gamma} false for every gamma except gamma=1, so the submitted proof does not establish the claimed uniform bound. This verdict concerns the submitted proof, not a refutation of the proposition.",
      "critical_errors": [
        {
          "location": "Paragraph beginning \"If w_ca in {1,2}, choose Q to be a first excited Bell eigenvector\" and the following displayed gap computation",
          "issue": "From the displayed spectrum, the gap from the ground eigenvalue -1-gamma is 2 for psi^- and 2*gamma for phi^+. Thus for 0\u003cgamma\u003c1, psi^- is not first excited and its gap is not 2*min{1,gamma}=2*gamma; for gamma>1, phi^+ is not first excited and its gap is not 2*min{1,gamma}=2. Consequently the claimed identity w_ca*(lambda_Q(h_gamma)-lambda_min(h_gamma))=w_ca*2*min{1,gamma} is false except at gamma=1. The later inference of the stated upper bound from this particular Q is therefore unjustified."
        }
      ],
      "gaps": []
    },
    "verdict": "wrong",
    "repair_hints": "Swap the final two branch choices (or otherwise select the actual first excited state): use Q=phi^+ for 0\u003cgamma\u003c=1, giving gap 2*gamma, and Q=psi^- for gamma>=1, giving gap 2. Then recompute the energy of Q tensor eta relative to psi^+ tensor eta, and include the direct-sum spectral comparison showing eta is an H_B-ground vector if that fact is used for the penalty."
  },
  "verification_report": {
    "summary": "I checked the statement and proof directly from the displayed Bell-basis diagonalization; no predecessor facts or external references are used. The stoquastic absolute-value step and the componentwise argument forcing w_cb=w_ab=0 are valid. However, the final paragraph misidentifies the first excited Bell eigenstate: the choices for gamma\u003c1 and gamma>1 are reversed. This makes the asserted equality with 2*min{1,gamma} false for every gamma except gamma=1, so the submitted proof does not establish the claimed uniform bound. This verdict concerns the submitted proof, not a refutation of the proposition.",
    "critical_errors": [
      {
        "location": "Paragraph beginning \"If w_ca in {1,2}, choose Q to be a first excited Bell eigenvector\" and the following displayed gap computation",
        "issue": "From the displayed spectrum, the gap from the ground eigenvalue -1-gamma is 2 for psi^- and 2*gamma for phi^+. Thus for 0\u003cgamma\u003c1, psi^- is not first excited and its gap is not 2*min{1,gamma}=2*gamma; for gamma>1, phi^+ is not first excited and its gap is not 2*min{1,gamma}=2. Consequently the claimed identity w_ca*(lambda_Q(h_gamma)-lambda_min(h_gamma))=w_ca*2*min{1,gamma} is false except at gamma=1. The later inference of the stated upper bound from this particular Q is therefore unjustified."
      }
    ],
    "gaps": []
  },
  "repair_hints": "Swap the final two branch choices (or otherwise select the actual first excited state): use Q=phi^+ for 0\u003cgamma\u003c=1, giving gap 2*gamma, and Q=psi^- for gamma>=1, giving gap 2. Then recompute the energy of Q tensor eta relative to psi^+ tensor eta, and include the direct-sum spectral comparison showing eta is an H_B-ground vector if that fact is used for the penalty.",
  "run_id": "redacted-run",
  "stage": "verification"
}
<!-- hyra:end-body -->
