# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-60eef87c4f6d455b)

<!-- hyra:body -->
{
  "accepted": true,
  "applied": true,
  "fact_id": "f097543952de2963",
  "action": "revoke",
  "replacement_id": null,
  "revoked": [
    "f097543952de2963"
  ],
  "verdict": "correct",
  "stage": "applied",
  "request_id": "redacted-run",
  "run_id": "redacted-run",
  "raw_verification": {
    "verification_report": {
      "summary": "I checked the stored proof at lines 141, 231, 280 and 333 against the independent snapshot. The review is established. At line 141 the stated converse is only for a global C^1 pair (Z,R). The IVP trajectories defining T are Caratheodory/Sobolev solutions: Z is C^1 and R is W^{1,1} (indeed W^{1,2}) with the system holding a.e.; because f is only L^2 away from a neighborhood of 1/2, the proof has no basis to conclude that R is C^1. At line 231 the proof nevertheless invokes this converse for an arbitrary terminal root in order to apply predecessor 72683561083bb338, whose hypothesis is that the object is a weak solution. The missing root-to-weak implication is material, since it is used to show every terminal root lies in the interior of I_0 before roots are differentiated and counted. The proposed repair is valid: if Z is C^1, R is W^{1,1}, the equations hold a.e., and both endpoint values of Z vanish, then u=-Z/sqrt(epsilon) is in W^{1,3}_0 and Phi(u')=-R/epsilon; integration by parts for R in W^{1,1} against eta in W^{1,3}_0 gives the weak equation. The K reuse at lines 280 and 333 is a real notation collision, although the primary converse gap already suffices. This supports withdrawal of certification of the stored proof, not refutation of the theorem.",
      "critical_errors": [],
      "gaps": []
    },
    "verdict": "correct",
    "repair_hints": ""
  },
  "verification_report": {
    "summary": "I checked the stored proof at lines 141, 231, 280 and 333 against the independent snapshot. The review is established. At line 141 the stated converse is only for a global C^1 pair (Z,R). The IVP trajectories defining T are Caratheodory/Sobolev solutions: Z is C^1 and R is W^{1,1} (indeed W^{1,2}) with the system holding a.e.; because f is only L^2 away from a neighborhood of 1/2, the proof has no basis to conclude that R is C^1. At line 231 the proof nevertheless invokes this converse for an arbitrary terminal root in order to apply predecessor 72683561083bb338, whose hypothesis is that the object is a weak solution. The missing root-to-weak implication is material, since it is used to show every terminal root lies in the interior of I_0 before roots are differentiated and counted. The proposed repair is valid: if Z is C^1, R is W^{1,1}, the equations hold a.e., and both endpoint values of Z vanish, then u=-Z/sqrt(epsilon) is in W^{1,3}_0 and Phi(u')=-R/epsilon; integration by parts for R in W^{1,1} against eta in W^{1,3}_0 gives the weak equation. The K reuse at lines 280 and 333 is a real notation collision, although the primary converse gap already suffices. This supports withdrawal of certification of the stored proof, not refutation of the theorem.",
    "critical_errors": [],
    "gaps": []
  },
  "repair_hints": ""
}
<!-- hyra:end-body -->
