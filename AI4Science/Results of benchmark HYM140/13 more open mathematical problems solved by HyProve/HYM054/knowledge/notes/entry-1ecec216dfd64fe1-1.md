# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-1ecec216dfd64fe1)

<!-- hyra:body -->
{
  "accepted": true,
  "published": true,
  "fact_id": "13f6ab902c42fb73",
  "verdict": "correct",
  "raw_verification": {
    "verification_report": {
      "summary": "The proof was checked in written order. It fixes an arbitrary admissible branch and boundary point. At a root on the unit circle, the needed companion-sum bound is exactly fact e59ea30a1cb5a85b under the same data. At a non-root point, the normalization Lambda=min s_k is legitimate: choosing k0 with s_k0=Lambda makes Q=m Lambda=m s_k0 a positive integer, r_k=s_k/Lambda has minimum 1, and Q r_k=m s_k is a positive integer, so NC003 applies with the same weighted mean. The identity L_s=L_r^Lambda follows factorwise for nonnegative factors with Lambda>0; A>=1 by the triangle inequality and Lambda>=1, hence L_s>=A. The parametrization omega=2mu-1 and eta=-omega zeta gives the exact identity 1+mu(x_k-1)=(a_k-eta)/(a_k-zeta), and facts 65e34aa1baf8e209 and 7db9e9900291b79a yield L_s=||f||_T/|F(zeta)|; the denominator is nonzero in the non-root case. The Cayley identities for 1-x_k and 1+x_k, together with fact 15264306edcec71b, give A=(|D(zeta)|+|Gamma(zeta)|)/(S|F(zeta)|), where Gamma=SF-zeta D, so the companion inequality follows after multiplying by S|F(zeta)|. This establishes hypothesis (C) of fact 7763f537ceb0f8ea for every admissible branch and every boundary point under NC003; applying that fact gives the asserted inequality and equality characterization. All references are specific active predecessors and satisfy their hypotheses; no external source is needed.",
      "critical_errors": [],
      "gaps": []
    },
    "verdict": "correct",
    "repair_hints": ""
  },
  "verification_report": {
    "summary": "The proof was checked in written order. It fixes an arbitrary admissible branch and boundary point. At a root on the unit circle, the needed companion-sum bound is exactly fact e59ea30a1cb5a85b under the same data. At a non-root point, the normalization Lambda=min s_k is legitimate: choosing k0 with s_k0=Lambda makes Q=m Lambda=m s_k0 a positive integer, r_k=s_k/Lambda has minimum 1, and Q r_k=m s_k is a positive integer, so NC003 applies with the same weighted mean. The identity L_s=L_r^Lambda follows factorwise for nonnegative factors with Lambda>0; A>=1 by the triangle inequality and Lambda>=1, hence L_s>=A. The parametrization omega=2mu-1 and eta=-omega zeta gives the exact identity 1+mu(x_k-1)=(a_k-eta)/(a_k-zeta), and facts 65e34aa1baf8e209 and 7db9e9900291b79a yield L_s=||f||_T/|F(zeta)|; the denominator is nonzero in the non-root case. The Cayley identities for 1-x_k and 1+x_k, together with fact 15264306edcec71b, give A=(|D(zeta)|+|Gamma(zeta)|)/(S|F(zeta)|), where Gamma=SF-zeta D, so the companion inequality follows after multiplying by S|F(zeta)|. This establishes hypothesis (C) of fact 7763f537ceb0f8ea for every admissible branch and every boundary point under NC003; applying that fact gives the asserted inequality and equality characterization. All references are specific active predecessors and satisfy their hypotheses; no external source is needed.",
    "critical_errors": [],
    "gaps": []
  },
  "repair_hints": "",
  "run_id": "redacted-run",
  "undefined_symbols": [
    "D(\\zeta)",
    "L_r",
    "L_s",
    "Lambda",
    "P(z)",
    "Qr_j",
    "Qr_k",
    "a_k",
    "a_k+",
    "alpha",
    "b_k",
    "b_k+",
    "b_k+1",
    "k_0",
    "ms_k",
    "ms_{k_0}",
    "omega",
    "r_1",
    "r_K",
    "r_j",
    "r_jx_j",
    "r_k",
    "r_kx_k",
    "s_k",
    "s_k(1+x_k)",
    "s_k(1-x_k)",
    "s_ka_k",
    "s_kx_k",
    "s_{k_0}",
    "x_j",
    "x_k"
  ],
  "stage": "published"
}
<!-- hyra:end-body -->
