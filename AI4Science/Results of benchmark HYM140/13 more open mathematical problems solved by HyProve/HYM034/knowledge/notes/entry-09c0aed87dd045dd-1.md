# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-09c0aed87dd045dd)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "I checked the full proof. The identification of G_p(M), the cone representation, the open-convex closure lemma, the chord-endpoint continuity argument, the zero-valued neighborhood argument, and the final almost-everywhere upgrade are coherent. The proof is not admissible because the boundary-measure section uses a false reverse-triangle inequality for the gauge of a generally nonsymmetric convex body.",
      "critical_errors": [
        {
          "location": "Measure-zero section, paragraph defining q(z):=inf{s>0:z in sD_0}, immediately after D_0:=D-x_0 and B(0,rho) subset D_0 subset B(0,R).",
          "issue": "The displayed inequality |q(z)-q(w)| \u003c= q(z-w) is false for the Minkowski functional of a general compact convex set D_0 containing 0 in its interior. In fact, taking z=0,w=h and z=0,w=-h would force q(h)=q(-h) for every h, i.e. evenness/central symmetry of D_0, which is not available here. For example, when C is a closed half-plane, D is a half-disc and no translate D-x_0 with 0 interior is centrally symmetric. Convexity gives only the one-sided estimates q(z)-q(w) \u003c= q(z-w) and q(w)-q(z) \u003c= q(w-z). Thus the asserted Lipschitz estimate for q, and hence the subsequent Lipschitz/radial boundary-measure argument, is not established by the written proof."
        }
      ],
      "gaps": []
    },
    "verdict": "wrong",
    "repair_hints": "Replace the invalid gauge inequality by the two-sided subadditivity argument: use q(z) \u003c= q(w)+q(z-w) and q(w) \u003c= q(z)+q(w-z); since B(0,rho) is contained in D_0, both q(z-w) and q(w-z) are at most |z-w|/rho, so |q(z)-q(w)| \u003c= |z-w|/rho. Then retain q(u) >= 1/R to get |1/q(u)-1/q(v)| \u003c= (R^2/rho)|u-v|, explicitly note r(u)\u003c=R and hence |r(u)u-r(v)v| \u003c= (R+R^2/rho)|u-v|, and rerun the covering argument."
  },
  "verification_report": {
    "summary": "I checked the full proof. The identification of G_p(M), the cone representation, the open-convex closure lemma, the chord-endpoint continuity argument, the zero-valued neighborhood argument, and the final almost-everywhere upgrade are coherent. The proof is not admissible because the boundary-measure section uses a false reverse-triangle inequality for the gauge of a generally nonsymmetric convex body.",
    "critical_errors": [
      {
        "location": "Measure-zero section, paragraph defining q(z):=inf{s>0:z in sD_0}, immediately after D_0:=D-x_0 and B(0,rho) subset D_0 subset B(0,R).",
        "issue": "The displayed inequality |q(z)-q(w)| \u003c= q(z-w) is false for the Minkowski functional of a general compact convex set D_0 containing 0 in its interior. In fact, taking z=0,w=h and z=0,w=-h would force q(h)=q(-h) for every h, i.e. evenness/central symmetry of D_0, which is not available here. For example, when C is a closed half-plane, D is a half-disc and no translate D-x_0 with 0 interior is centrally symmetric. Convexity gives only the one-sided estimates q(z)-q(w) \u003c= q(z-w) and q(w)-q(z) \u003c= q(w-z). Thus the asserted Lipschitz estimate for q, and hence the subsequent Lipschitz/radial boundary-measure argument, is not established by the written proof."
      }
    ],
    "gaps": []
  },
  "repair_hints": "Replace the invalid gauge inequality by the two-sided subadditivity argument: use q(z) \u003c= q(w)+q(z-w) and q(w) \u003c= q(z)+q(w-z); since B(0,rho) is contained in D_0, both q(z-w) and q(w-z) are at most |z-w|/rho, so |q(z)-q(w)| \u003c= |z-w|/rho. Then retain q(u) >= 1/R to get |1/q(u)-1/q(v)| \u003c= (R^2/rho)|u-v|, explicitly note r(u)\u003c=R and hence |r(u)u-r(v)v| \u003c= (R+R^2/rho)|u-v|, and rerun the covering argument.",
  "run_id": "redacted-run",
  "undefined_symbols": [
    "B(0,1)",
    "B(0,R)",
    "B(0,\\rho)",
    "B(x_\\theta,\\theta\\rho)",
    "B(y,\\rho)",
    "B_K",
    "B_L",
    "C_0",
    "D_0",
    "G_p(K)",
    "G_p(L)",
    "G_p(M)",
    "G_{p_j}(K)",
    "G_{p_j}(L)",
    "O(\\varepsilon)",
    "O(\\varepsilon^{-(n-1)",
    "Psi",
    "X_{\\mu,K,p}",
    "X_{\\mu,K,p}(u)",
    "X_{\\mu,L,p}",
    "X_{\\mu,L,p}(u)",
    "p_1",
    "p_2",
    "sD_0",
    "t_0",
    "t_0u",
    "t_0v",
    "theta",
    "tv_m",
    "v_m",
    "x_0",
    "x_m",
    "x_m+",
    "y_1+",
    "y_2",
    "y_m"
  ],
  "stage": "verification"
}
<!-- hyra:end-body -->
