# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-33f7b811e6ea4dc6)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "The whole written proof was checked in order. The cited active predecessors have matching hypotheses and support the boundary positivity/comparability, C^{1,1} collar, thin-collar Poincare, Rellich, and Picone identity steps. However the proof is not valid as written: the paragraph meant to prove phi in H_phi reverses the boundary cutoff and states false estimates/convergence. There is also a set-inclusion slip in the proof of a^{-1} in L^1. Hence the candidate proof cannot be accepted.",
      "critical_errors": [
        {
          "location": "Paragraph 'The eigenfunction belongs to H_phi': definition gamma_epsilon := eta(d_Omega/epsilon), the three displayed estimates, and conclusion gamma_epsilon phi -> phi.",
          "issue": "With the fixed convention eta=1 on [0,1/2] and eta=0 on [1,infinity), gamma_epsilon=eta(d_Omega/epsilon) equals 1 near the boundary and vanishes in the interior. Thus (1-gamma_epsilon)phi agrees with phi on {d_Omega >= epsilon}. Hence the asserted estimates are false: the integral of b|(1-gamma_epsilon)phi|^2 over Omega equals the integral of (1-gamma_epsilon)^2 phi^p and tends to the integral of phi^p, which is 1; moreover the integral of a|grad((1-gamma_epsilon)phi)|^2 over Omega contains the integral over {d_Omega >= epsilon} of a|grad phi|^2, which tends to the positive integral over Omega of a|grad phi|^2. The correct boundary-layer estimates apply to gamma_epsilon phi and give gamma_epsilon phi -> 0 in H_phi, not phi; the compactly supported cutoff is (1-gamma_epsilon)phi. Therefore this paragraph does not prove phi in H_phi, and the later inclusion span{phi} subset of ker Q_phi remains unsupported."
        },
        {
          "location": "Paragraph 'Global reciprocity is needed for the kernel': definition E := closure(Omega) minus (Omega_delta_b union all {rho_j \u003c R_j/2}) and the assertion that E is disjoint from the boundary.",
          "issue": "Immediately above, Omega_delta_b was used as the open subset {x in Omega : d_Omega(x) \u003c delta_b} in W^{1,2}_0(Omega_delta_b). With that meaning, closure(Omega) minus Omega_delta_b contains the boundary, so the assertion that E is disjoint from the boundary is false and the stated reason that a^{-1} is bounded on E is not valid as written. The conclusion a^{-1} in L^1(Omega) is repairable by using the interior compact set E intersection Omega = {x in Omega : d_Omega(x) >= delta_b, rho_j(x) >= R_j/2 for all j} together with the already proved boundary bound a >= a_b on {d_Omega \u003c delta_b}."
        }
      ],
      "gaps": []
    },
    "verdict": "wrong",
    "repair_hints": "Repair the phi in H_phi argument by using the interior compact cutoffs u_epsilon := (1-eta(d_Omega/epsilon))phi, equivalently redefine gamma_epsilon to be this interior cutoff. For the current gamma_epsilon=eta(d_Omega/epsilon), show ||phi-u_epsilon||_phi = ||gamma_epsilon phi||_phi -> 0: the terms integral a gamma_epsilon^2 |grad phi|^2, integral a phi^2 |grad gamma_epsilon|^2, and integral b gamma_epsilon^2 phi^2 are O(epsilon), O(epsilon), and O(epsilon^{p+1}) by the collar volume bound and phi \u003c= M d_Omega. Then justify A_phi(c phi) = lambda_1(p-1)B_phi(c phi). Also replace the set E in the reciprocal-integrability paragraph by E intersection Omega or otherwise handle the boundary separately before asserting compactness away from Z."
  },
  "verification_report": {
    "summary": "The whole written proof was checked in order. The cited active predecessors have matching hypotheses and support the boundary positivity/comparability, C^{1,1} collar, thin-collar Poincare, Rellich, and Picone identity steps. However the proof is not valid as written: the paragraph meant to prove phi in H_phi reverses the boundary cutoff and states false estimates/convergence. There is also a set-inclusion slip in the proof of a^{-1} in L^1. Hence the candidate proof cannot be accepted.",
    "critical_errors": [
      {
        "location": "Paragraph 'The eigenfunction belongs to H_phi': definition gamma_epsilon := eta(d_Omega/epsilon), the three displayed estimates, and conclusion gamma_epsilon phi -> phi.",
        "issue": "With the fixed convention eta=1 on [0,1/2] and eta=0 on [1,infinity), gamma_epsilon=eta(d_Omega/epsilon) equals 1 near the boundary and vanishes in the interior. Thus (1-gamma_epsilon)phi agrees with phi on {d_Omega >= epsilon}. Hence the asserted estimates are false: the integral of b|(1-gamma_epsilon)phi|^2 over Omega equals the integral of (1-gamma_epsilon)^2 phi^p and tends to the integral of phi^p, which is 1; moreover the integral of a|grad((1-gamma_epsilon)phi)|^2 over Omega contains the integral over {d_Omega >= epsilon} of a|grad phi|^2, which tends to the positive integral over Omega of a|grad phi|^2. The correct boundary-layer estimates apply to gamma_epsilon phi and give gamma_epsilon phi -> 0 in H_phi, not phi; the compactly supported cutoff is (1-gamma_epsilon)phi. Therefore this paragraph does not prove phi in H_phi, and the later inclusion span{phi} subset of ker Q_phi remains unsupported."
      },
      {
        "location": "Paragraph 'Global reciprocity is needed for the kernel': definition E := closure(Omega) minus (Omega_delta_b union all {rho_j \u003c R_j/2}) and the assertion that E is disjoint from the boundary.",
        "issue": "Immediately above, Omega_delta_b was used as the open subset {x in Omega : d_Omega(x) \u003c delta_b} in W^{1,2}_0(Omega_delta_b). With that meaning, closure(Omega) minus Omega_delta_b contains the boundary, so the assertion that E is disjoint from the boundary is false and the stated reason that a^{-1} is bounded on E is not valid as written. The conclusion a^{-1} in L^1(Omega) is repairable by using the interior compact set E intersection Omega = {x in Omega : d_Omega(x) >= delta_b, rho_j(x) >= R_j/2 for all j} together with the already proved boundary bound a >= a_b on {d_Omega \u003c delta_b}."
      }
    ],
    "gaps": []
  },
  "repair_hints": "Repair the phi in H_phi argument by using the interior compact cutoffs u_epsilon := (1-eta(d_Omega/epsilon))phi, equivalently redefine gamma_epsilon to be this interior cutoff. For the current gamma_epsilon=eta(d_Omega/epsilon), show ||phi-u_epsilon||_phi = ||gamma_epsilon phi||_phi -> 0: the terms integral a gamma_epsilon^2 |grad phi|^2, integral a phi^2 |grad gamma_epsilon|^2, and integral b gamma_epsilon^2 phi^2 are O(epsilon), O(epsilon), and O(epsilon^{p+1}) by the collar volume bound and phi \u003c= M d_Omega. Then justify A_phi(c phi) = lambda_1(p-1)B_phi(c phi). Also replace the set E in the reciprocal-integrability paragraph by E intersection Omega or otherwise handle the boundary separately before asserting compactness away from Z.",
  "run_id": "redacted-run",
  "stage": "verification"
}
<!-- hyra:end-body -->
