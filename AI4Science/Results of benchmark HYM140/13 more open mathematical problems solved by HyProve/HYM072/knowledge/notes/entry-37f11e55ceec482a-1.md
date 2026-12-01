# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-37f11e55ceec482a)

<!-- hyra:body -->
{
  "accepted": true,
  "published": true,
  "fact_id": "0875ed96d64a5e99",
  "verdict": "correct",
  "raw_verification": {
    "verification_report": {
      "summary": "Read the proof sequentially and checked all matrix identities and spectral claims. The nontrivial block of h_*+I has eigenvalues 1/2 and 3, hence its asserted positivity, kernel and lower bound hold; ||h_*||=10 and ||A||=5/4, and the pinned active blocks are B0=3/4 I + A and B1=diag(-1,10). The listed ordered pairs are distinct, and the construction is deterministic and polynomial. The identity G=E_base+sum(h_*+I) and the restriction to P=0,Q=1,c=0 give the claimed intended Hamiltonian, with intended energy at most E_base+2M. For Q-defects, every term preserves each Q computational sector and R dominates k(S+M); the lower bound E_base+(S+M)/2-10M is strictly above E_base+2M for S=32M+2. With all Q_j=1, the penalty is E_base+11S(Sigma_i |1>\u003c1|_{P_i} + Sigma_t |1>\u003c1|_{c_t}), and active terms preserve P and c. P-defects are excluded by ||F||\u003c=10M. For mediator defects, Delta=B1-B0 has eigenvalues (15 +/- sqrt(641))/4, so ||Delta||\u003c11; the stated perturbation bound is valid by the min-max characterization (equivalently Weyl), including for repeated u_t and noncommuting summands. Hence every nonempty mediator defect has energy strictly above the intended sector, and the ground-energy identity follows. The thresholds are rational with polynomial bit length, preserve yes/no and keep the same gap; n' is polynomially bounded and n'>=N, so the inverse-polynomial promise is preserved. The case M=0 is covered by the same identities.",
      "critical_errors": [],
      "gaps": []
    },
    "verdict": "correct",
    "repair_hints": ""
  },
  "verification_report": {
    "summary": "Read the proof sequentially and checked all matrix identities and spectral claims. The nontrivial block of h_*+I has eigenvalues 1/2 and 3, hence its asserted positivity, kernel and lower bound hold; ||h_*||=10 and ||A||=5/4, and the pinned active blocks are B0=3/4 I + A and B1=diag(-1,10). The listed ordered pairs are distinct, and the construction is deterministic and polynomial. The identity G=E_base+sum(h_*+I) and the restriction to P=0,Q=1,c=0 give the claimed intended Hamiltonian, with intended energy at most E_base+2M. For Q-defects, every term preserves each Q computational sector and R dominates k(S+M); the lower bound E_base+(S+M)/2-10M is strictly above E_base+2M for S=32M+2. With all Q_j=1, the penalty is E_base+11S(Sigma_i |1>\u003c1|_{P_i} + Sigma_t |1>\u003c1|_{c_t}), and active terms preserve P and c. P-defects are excluded by ||F||\u003c=10M. For mediator defects, Delta=B1-B0 has eigenvalues (15 +/- sqrt(641))/4, so ||Delta||\u003c11; the stated perturbation bound is valid by the min-max characterization (equivalently Weyl), including for repeated u_t and noncommuting summands. Hence every nonempty mediator defect has energy strictly above the intended sector, and the ground-energy identity follows. The thresholds are rational with polynomial bit length, preserve yes/no and keep the same gap; n' is polynomially bounded and n'>=N, so the inverse-polynomial promise is preserved. The case M=0 is covered by the same identities.",
    "critical_errors": [],
    "gaps": []
  },
  "repair_hints": "",
  "run_id": "redacted-run",
  "stage": "published"
}
<!-- hyra:end-body -->
