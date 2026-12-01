# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-dc4d9699ef8742fc)

<!-- hyra:body -->
{
  "accepted": true,
  "published": true,
  "fact_id": "944d49acdc5e38cb",
  "verdict": "correct",
  "raw_verification": {
    "verification_report": {
      "summary": "The proof was checked in order. The compact t-parameterization of M is valid: for x_k=p_k+iq_k, |1-i x_k X|^2/(1+X^2) equals E_{sgn X,k}(t;x) with t=X^2/(1+X^2), and the missing endpoint t=1 is the limit as |X| tends to infinity; since E is continuous on [0,1], the supremum is a maximum over the compact parameter set. This also gives continuity of M and R by uniform continuity on bounded tuples, while H>=1 ensures the quotient is continuous. Compactness of each nonempty sublevel R\u003c=eta\u003c1 follows from the supplied coercivity fact a22a48318962594e, with N=4, m=Q, and weights r_k; its hypotheses Qr_k in Z_{>0} and r_k>=1 are exactly present. Minimization on one such compact sublevel yields a point with R\u003ceta, and the proof correctly upgrades it to a global minimizer; global minimality also places this same point in every sublevel above the assumed witness value. The argument that M>=1 is immediate from X=0, and H>1 follows from R\u003c1 and M>=1. The inequality M^Q>=H is a valid application of e0f4ad77017423a8 to the integer weights Qr_k, giving M>1. The degeneracy exclusions are valid: f9ae4035f1560735 rules out all q_k=0; 512cf5f228ac140e rules out all p_k=0 because then H=|1-\bar x|; 58f2fdc8958b0263 rules out coincidence since S>=4 and H>1. The differentiability computation for H at a minimizer with positive mean real part and H>1 is correct, including the separate cases bar p>=1 and 0\u003cbar p\u003c1. The boundary variation is sound: every active factor is positive because M>0; a uniform neighborhood of the compact active set gives only an arbitrarily small O(epsilon) logarithmic increase, while the complement has a uniform gap below M^2, so limsup of the logarithmic numerator variation is nonpositive. The denominator has a strictly positive right derivative by the preceding H derivative, so moving any zero p_j slightly inward decreases R and contradicts global minimality. Thus all p_j>0. Finally, after grouping equal values, every distinct value is exterior, and if every grouped weight were integral then e0f4ad77017423a8 applied with tau=1 to those groups would give M>=H, contradicting R\u003c1. Hence some exterior grouped weight is nonintegral. The compactness statement for all eta in the asserted range follows from the same arbitrary-eta compactness argument, and the constructed global minimizer is contained in all such sublevels.",
      "critical_errors": [],
      "gaps": []
    },
    "verdict": "correct",
    "repair_hints": ""
  },
  "verification_report": {
    "summary": "The proof was checked in order. The compact t-parameterization of M is valid: for x_k=p_k+iq_k, |1-i x_k X|^2/(1+X^2) equals E_{sgn X,k}(t;x) with t=X^2/(1+X^2), and the missing endpoint t=1 is the limit as |X| tends to infinity; since E is continuous on [0,1], the supremum is a maximum over the compact parameter set. This also gives continuity of M and R by uniform continuity on bounded tuples, while H>=1 ensures the quotient is continuous. Compactness of each nonempty sublevel R\u003c=eta\u003c1 follows from the supplied coercivity fact a22a48318962594e, with N=4, m=Q, and weights r_k; its hypotheses Qr_k in Z_{>0} and r_k>=1 are exactly present. Minimization on one such compact sublevel yields a point with R\u003ceta, and the proof correctly upgrades it to a global minimizer; global minimality also places this same point in every sublevel above the assumed witness value. The argument that M>=1 is immediate from X=0, and H>1 follows from R\u003c1 and M>=1. The inequality M^Q>=H is a valid application of e0f4ad77017423a8 to the integer weights Qr_k, giving M>1. The degeneracy exclusions are valid: f9ae4035f1560735 rules out all q_k=0; 512cf5f228ac140e rules out all p_k=0 because then H=|1-\bar x|; 58f2fdc8958b0263 rules out coincidence since S>=4 and H>1. The differentiability computation for H at a minimizer with positive mean real part and H>1 is correct, including the separate cases bar p>=1 and 0\u003cbar p\u003c1. The boundary variation is sound: every active factor is positive because M>0; a uniform neighborhood of the compact active set gives only an arbitrarily small O(epsilon) logarithmic increase, while the complement has a uniform gap below M^2, so limsup of the logarithmic numerator variation is nonpositive. The denominator has a strictly positive right derivative by the preceding H derivative, so moving any zero p_j slightly inward decreases R and contradicts global minimality. Thus all p_j>0. Finally, after grouping equal values, every distinct value is exterior, and if every grouped weight were integral then e0f4ad77017423a8 applied with tau=1 to those groups would give M>=H, contradicting R\u003c1. Hence some exterior grouped weight is nonintegral. The compactness statement for all eta in the asserted range follows from the same arbitrary-eta compactness argument, and the constructed global minimizer is contained in all such sublevels.",
    "critical_errors": [],
    "gaps": []
  },
  "repair_hints": "",
  "run_id": "redacted-run",
  "undefined_symbols": [
    "A_{\\sigma,t}",
    "B_x(0)",
    "B_x(X)",
    "E_{\\sigma,j}(t;x(\\varepsilon)",
    "E_{\\sigma,j}(t;x^*)",
    "E_{\\sigma,k}(t;x)",
    "G_{\\sigma,t}",
    "G_{\\sigma,t}(x(\\varepsilon)",
    "G_{\\sigma,t}(x)",
    "G_{\\sigma,t}(x^*)",
    "H(z)",
    "H_0",
    "M(x(\\varepsilon)",
    "M(x)",
    "M(x^*)",
    "M(x^0)",
    "M_0",
    "Omega",
    "Qr_k",
    "Z_{>0}",
    "p_j",
    "p_k",
    "p_k+iq_k",
    "q_k",
    "r_1",
    "r_1+r_2+r_3+r_4",
    "r_2",
    "r_3",
    "r_4",
    "r_j",
    "r_k",
    "s_k",
    "v_1",
    "v_L",
    "x_1",
    "x_2",
    "x_3",
    "x_4",
    "x_k",
    "x_kX",
    "x_{k,n}",
    "{d}"
  ],
  "stage": "published"
}
<!-- hyra:end-body -->
