# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-c747abfcc6ac4728)

<!-- hyra:body -->
{
  "accepted": true,
  "published": true,
  "fact_id": "412a0a672e0237df",
  "verdict": "correct",
  "raw_verification": {
    "verification_report": {
      "summary": "The statement is self-contained. The proof checks that fact 46a1373f447decf1 applies to the present bounded nonempty open set, giving positivity and finiteness of lambda_1. It proves A is finite and positive, tests the eigenfunction equation with phi to show phi is a nonnegative normalized extremal, and then uses fact f4a5d1f9cbb1d679 on the connected domain to identify phi with the eigenfunction phi_1 used in fact 91d8658532d90058. The scaling identity for z is correct, the amplitude hypothesis with sigma=1 and epsilon\u003c1 gives the uniform L^p bound needed for fact 0dacaa38a45374c3, and the resulting L^infinity bound makes the transformed right-hand side uniformly bounded in L^gamma. The assumed uniform Dirichlet p-Poisson C^{1,beta} hypothesis therefore applies with constants independent of epsilon and v. The proof's compactness argument is valid: finite-net diagonalization gives pointwise convergence on a countable dense set, and the fixed Holder bounds promote it to uniform convergence of the functions and their gradients. In the contradiction sequence, the amplitude hypothesis gives b_n to c0 and fact 91d8658532d90058 gives the normalized profiles w_n to phi strongly in W^{1,p}_0, hence z_n=b_n w_n to c0 phi strongly in W^{1,p}_0. A C^1-compact subsequence has uniform limits that are identified in L^p with c0 phi and c0 grad phi; continuity upgrades the identifications to equality on the closure, contradicting the fixed positive C^1 separation. Uniqueness of a continuous extension is the elementary consequence of continuity and equality a.e. on the open domain. Thus the required epsilon-delta conclusion follows for every eta.",
      "critical_errors": [],
      "gaps": []
    },
    "verdict": "correct",
    "repair_hints": ""
  },
  "verification_report": {
    "summary": "The statement is self-contained. The proof checks that fact 46a1373f447decf1 applies to the present bounded nonempty open set, giving positivity and finiteness of lambda_1. It proves A is finite and positive, tests the eigenfunction equation with phi to show phi is a nonnegative normalized extremal, and then uses fact f4a5d1f9cbb1d679 on the connected domain to identify phi with the eigenfunction phi_1 used in fact 91d8658532d90058. The scaling identity for z is correct, the amplitude hypothesis with sigma=1 and epsilon\u003c1 gives the uniform L^p bound needed for fact 0dacaa38a45374c3, and the resulting L^infinity bound makes the transformed right-hand side uniformly bounded in L^gamma. The assumed uniform Dirichlet p-Poisson C^{1,beta} hypothesis therefore applies with constants independent of epsilon and v. The proof's compactness argument is valid: finite-net diagonalization gives pointwise convergence on a countable dense set, and the fixed Holder bounds promote it to uniform convergence of the functions and their gradients. In the contradiction sequence, the amplitude hypothesis gives b_n to c0 and fact 91d8658532d90058 gives the normalized profiles w_n to phi strongly in W^{1,p}_0, hence z_n=b_n w_n to c0 phi strongly in W^{1,p}_0. A C^1-compact subsequence has uniform limits that are identified in L^p with c0 phi and c0 grad phi; continuity upgrades the identifications to equality on the closure, contradicting the fixed positive C^1 separation. Uniqueness of a continuous extension is the elementary consequence of continuity and equality a.e. on the open domain. Thus the required epsilon-delta conclusion follows for every eta.",
    "critical_errors": [],
    "gaps": []
  },
  "repair_hints": "",
  "run_id": "redacted-run",
  "stage": "published"
}
<!-- hyra:end-body -->
