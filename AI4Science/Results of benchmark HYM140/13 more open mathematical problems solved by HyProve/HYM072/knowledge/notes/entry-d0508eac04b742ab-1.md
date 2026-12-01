# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-d0508eac04b742ab)

<!-- hyra:body -->
{
  "accepted": true,
  "published": true,
  "fact_id": "67f731f283bd1471",
  "verdict": "correct",
  "raw_verification": {
    "verification_report": {
      "summary": "The proof was checked sequentially. The decomposition h_xy=gamma I+rho Pi_{0,y}+C_x D_y was verified for the two values of y, with C positive semidefinite, D positive definite, and rho>0. The scalar shift from A to C correctly reduces the two hypotheses to the C-port inequalities for m=(0,0),(1,1). For each work qubit u, the block splitting of H^circ is valid because no edge starts at u; incoming edges give B0=R+rho nu I+K and B1=R+lambda K, so B0-B1=rho nu I+(1-lambda)K with nu>=1 and K>=0, hence the ground space lies in the u=1 block. Applying this for both work qubits gives \u003cPsi|C1+C2|Psi>=1 and therefore S^C_11-S^C_00\u003c=P. The target matrix B=A1+A2+Z1Z2 was independently recomputed; the antisymmetric eigenvalue -1 and the displayed symmetric shift by 49/20 were checked, including the leading minors 99/20, 2071/400, and 1569/8000, giving e>-49/20. Thus T^C_11-T^C_00>(21/20)P. The two approximation inequalities and eta\u003c=P/136 then force S^C_11-S^C_00>88/85 P, contradicting the variational upper bound P. Extra scope assumptions not invoked by the argument are harmless for this conditional statement. No critical error or gap remains.",
      "critical_errors": [],
      "gaps": []
    },
    "verdict": "correct",
    "repair_hints": ""
  },
  "verification_report": {
    "summary": "The proof was checked sequentially. The decomposition h_xy=gamma I+rho Pi_{0,y}+C_x D_y was verified for the two values of y, with C positive semidefinite, D positive definite, and rho>0. The scalar shift from A to C correctly reduces the two hypotheses to the C-port inequalities for m=(0,0),(1,1). For each work qubit u, the block splitting of H^circ is valid because no edge starts at u; incoming edges give B0=R+rho nu I+K and B1=R+lambda K, so B0-B1=rho nu I+(1-lambda)K with nu>=1 and K>=0, hence the ground space lies in the u=1 block. Applying this for both work qubits gives \u003cPsi|C1+C2|Psi>=1 and therefore S^C_11-S^C_00\u003c=P. The target matrix B=A1+A2+Z1Z2 was independently recomputed; the antisymmetric eigenvalue -1 and the displayed symmetric shift by 49/20 were checked, including the leading minors 99/20, 2071/400, and 1569/8000, giving e>-49/20. Thus T^C_11-T^C_00>(21/20)P. The two approximation inequalities and eta\u003c=P/136 then force S^C_11-S^C_00>88/85 P, contradicting the variational upper bound P. Extra scope assumptions not invoked by the argument are harmless for this conditional statement. No critical error or gap remains.",
    "critical_errors": [],
    "gaps": []
  },
  "repair_hints": "",
  "run_id": "redacted-run",
  "stage": "published"
}
<!-- hyra:end-body -->
