# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-03cc2eb046a542fb)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "I checked the proof sequentially, including the N=1 reduction, chart shrinkage, contraction/footpoint construction, separation from other boundary pieces, Lipschitz bounds for the boundary normal and for Y and V, differentiability of d, Sobolev and p-Laplacian consequences, and Jacobian determinant bounds. Those parts are coherent. However, in the final normal-coordinate chart paragraph the proof applies d and Y to arbitrary points Phi_j(a,s) before showing those points lie in Omega_r0. The displayed distance comparison proves at most an ambient distance statement unless membership in Omega is established, so item 3 and the later lower bi-Lipschitz bound are not fully justified.",
      "critical_errors": [],
      "gaps": [
        {
          "location": "Paragraph beginning 'It remains to verify the normal-coordinate charts', immediately after the outside-chart estimate for Phi_j(a,s)",
          "issue": "For a in V'_j and 0\u003cs\u003cr0, the proof sets x=Phi_j(a,s) and concludes d(x)=s and Y(x)=theta_j(a). At that point Y and d were defined only on Omega_r0. The comparison with boundary points shows that theta_j(a) is the unique nearest boundary point among all boundary points if it is read ambiently, but it has not shown x in Omega; an exterior point near the boundary would not belong to the domain of d in item 1. The required containment Phi_j(V'_j x (0,r0)) subset Omega_r0 is therefore missing, and the subsequent bi-Lipschitz lower bound, which uses s=d(x) and t=d(z), inherits this gap."
        }
      ]
    },
    "verdict": "wrong",
    "repair_hints": "Before invoking d and Y for Phi_j(a,s), add a direct containment proof in each rotated chart. Write alpha=s/W_j(a), p=grad g_j(a), so Phi_j(a,s) has coordinates x'=a-alpha p and x_N=g_j(a)+alpha. Since a in B'_{R_j/2} and s\u003cr0, first note x lies in the graph cylinder. Then use the C^{1,1} Taylor bound g_j(a-alpha p)-g_j(a) \u003c= -alpha |p|^2 + (K_j/2) alpha^2 |p|^2, giving x_N-g_j(x') >= alpha(1+|p|^2-(K_j alpha/2)|p|^2)>0 because K_j alpha \u003c K_j s \u003c 1. Hence Phi_j(a,s) is in Omega. With the existing comparison it then follows that Phi_j(a,s) is in Omega_r0, d(Phi_j(a,s))=s and Y(Phi_j(a,s))=theta_j(a), after which the chart bi-Lipschitz and covering arguments can be rerun."
  },
  "verification_report": {
    "summary": "I checked the proof sequentially, including the N=1 reduction, chart shrinkage, contraction/footpoint construction, separation from other boundary pieces, Lipschitz bounds for the boundary normal and for Y and V, differentiability of d, Sobolev and p-Laplacian consequences, and Jacobian determinant bounds. Those parts are coherent. However, in the final normal-coordinate chart paragraph the proof applies d and Y to arbitrary points Phi_j(a,s) before showing those points lie in Omega_r0. The displayed distance comparison proves at most an ambient distance statement unless membership in Omega is established, so item 3 and the later lower bi-Lipschitz bound are not fully justified.",
    "critical_errors": [],
    "gaps": [
      {
        "location": "Paragraph beginning 'It remains to verify the normal-coordinate charts', immediately after the outside-chart estimate for Phi_j(a,s)",
        "issue": "For a in V'_j and 0\u003cs\u003cr0, the proof sets x=Phi_j(a,s) and concludes d(x)=s and Y(x)=theta_j(a). At that point Y and d were defined only on Omega_r0. The comparison with boundary points shows that theta_j(a) is the unique nearest boundary point among all boundary points if it is read ambiently, but it has not shown x in Omega; an exterior point near the boundary would not belong to the domain of d in item 1. The required containment Phi_j(V'_j x (0,r0)) subset Omega_r0 is therefore missing, and the subsequent bi-Lipschitz lower bound, which uses s=d(x) and t=d(z), inherits this gap."
      }
    ]
  },
  "repair_hints": "Before invoking d and Y for Phi_j(a,s), add a direct containment proof in each rotated chart. Write alpha=s/W_j(a), p=grad g_j(a), so Phi_j(a,s) has coordinates x'=a-alpha p and x_N=g_j(a)+alpha. Since a in B'_{R_j/2} and s\u003cr0, first note x lies in the graph cylinder. Then use the C^{1,1} Taylor bound g_j(a-alpha p)-g_j(a) \u003c= -alpha |p|^2 + (K_j/2) alpha^2 |p|^2, giving x_N-g_j(x') >= alpha(1+|p|^2-(K_j alpha/2)|p|^2)>0 because K_j alpha \u003c K_j s \u003c 1. Hence Phi_j(a,s) is in Omega. With the existing comparison it then follows that Phi_j(a,s) is in Omega_r0, d(Phi_j(a,s))=s and Y(Phi_j(a,s))=theta_j(a), after which the chart bi-Lipschitz and covering arguments can be rerun.",
  "run_id": "redacted-run",
  "stage": "verification"
}
<!-- hyra:end-body -->
