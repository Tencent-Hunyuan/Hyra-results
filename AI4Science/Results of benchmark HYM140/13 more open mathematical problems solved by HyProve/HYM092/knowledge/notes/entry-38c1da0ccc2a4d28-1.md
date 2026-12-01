# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-38c1da0ccc2a4d28)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "The coordinate transformations, the csch identity, the Fourier cancellation on the punctured disk, and the flux sign are consistent with the asserted conclusion. The proof is nevertheless not acceptable as written. One displayed identity used to prove b is in L^2 is false, and the justification that F=nabla u-ub is in L^1 misses the e^tau factor in polar derivatives of the P-dependent terms for small allowed values of mu. These issues are repairable, but the zero-error/zero-gap requirement is not met.",
      "critical_errors": [
        {
          "location": "L^2 estimates: displayed identity for \\int_D |b|^2 dx",
          "issue": "From the proof's own formula b=e^tau(nP cos(n theta)e_r+P' sin(n theta)e_theta) and dx=e^{-2 tau}d theta d tau, the integrand is n^2P^2 cos^2(n theta)+(P')^2 sin^2(n theta), not n^2P^2+(P')^2. Since P is not identically zero, the displayed identity is false; the angular integral is pi(n^2P^2+(P')^2) per tau, not 2pi(n^2P^2+(P')^2). The conclusion b in L^2 follows from the corrected formula or the corresponding upper bound, but the stated identity proves it invalidly."
        }
      ],
      "gaps": [
        {
          "location": "Distributional-defect paragraph: justification that F in L^1(D), sentence 'all terms involving P decay exponentially in tau'",
          "issue": "As a Cartesian-magnitude claim covering nabla u this is not true for the full parameter range. For example nabla(c cos(n theta)) contains -e^tau c' cos(n theta)=O(e^{(1-mu)tau}), which grows when 0\u003cmu\u003c1, and the derivative of the coth part of a contains O(e^{(1-2mu)tau}), which grows when 0\u003cmu\u003c1/2. The proof must instead give the correct e^{-2tau}-weighted bounds showing these polar derivative terms are integrable; without that estimate the asserted F in L^1 needed for Green's formula is not justified."
        }
      ]
    },
    "verdict": "wrong",
    "repair_hints": "Replace the b-L^2 display by the exact formula with cos^2(n theta) and sin^2(n theta), or by the corresponding inequality sufficient for finiteness. In the distributional paragraph, bound the P-dependent gradient terms explicitly as O(e^{(1-mu)tau}) and O(e^{(1-2mu)tau}) in Cartesian magnitude before multiplying by e^{-2tau}d tau, and show the resulting integrals are finite. After making those corrections, explicitly recover any claimed H^1 regularity of psi used for div b=0."
  },
  "verification_report": {
    "summary": "The coordinate transformations, the csch identity, the Fourier cancellation on the punctured disk, and the flux sign are consistent with the asserted conclusion. The proof is nevertheless not acceptable as written. One displayed identity used to prove b is in L^2 is false, and the justification that F=nabla u-ub is in L^1 misses the e^tau factor in polar derivatives of the P-dependent terms for small allowed values of mu. These issues are repairable, but the zero-error/zero-gap requirement is not met.",
    "critical_errors": [
      {
        "location": "L^2 estimates: displayed identity for \\int_D |b|^2 dx",
        "issue": "From the proof's own formula b=e^tau(nP cos(n theta)e_r+P' sin(n theta)e_theta) and dx=e^{-2 tau}d theta d tau, the integrand is n^2P^2 cos^2(n theta)+(P')^2 sin^2(n theta), not n^2P^2+(P')^2. Since P is not identically zero, the displayed identity is false; the angular integral is pi(n^2P^2+(P')^2) per tau, not 2pi(n^2P^2+(P')^2). The conclusion b in L^2 follows from the corrected formula or the corresponding upper bound, but the stated identity proves it invalidly."
      }
    ],
    "gaps": [
      {
        "location": "Distributional-defect paragraph: justification that F in L^1(D), sentence 'all terms involving P decay exponentially in tau'",
        "issue": "As a Cartesian-magnitude claim covering nabla u this is not true for the full parameter range. For example nabla(c cos(n theta)) contains -e^tau c' cos(n theta)=O(e^{(1-mu)tau}), which grows when 0\u003cmu\u003c1, and the derivative of the coth part of a contains O(e^{(1-2mu)tau}), which grows when 0\u003cmu\u003c1/2. The proof must instead give the correct e^{-2tau}-weighted bounds showing these polar derivative terms are integrable; without that estimate the asserted F in L^1 needed for Green's formula is not justified."
      }
    ]
  },
  "repair_hints": "Replace the b-L^2 display by the exact formula with cos^2(n theta) and sin^2(n theta), or by the corresponding inequality sufficient for finiteness. In the distributional paragraph, bound the P-dependent gradient terms explicitly as O(e^{(1-mu)tau}) and O(e^{(1-2mu)tau}) in Cartesian magnitude before multiplying by e^{-2tau}d tau, and show the resulting integrals are finite. After making those corrections, explicitly recover any claimed H^1 regularity of psi used for div b=0.",
  "run_id": "redacted-run",
  "stage": "verification"
}
<!-- hyra:end-body -->
