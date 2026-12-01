# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-adf1c41b34db4142)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "I checked the equivalence between M_C and M_R, the hypotheses for predecessor 8e07646c1b5c8ff1, the projective-line reparametrization, the active-point count, the eigenvalue formula for H, and the final rational-polynomial comparison. The later algebra is consistent once equation (C) is available. Acceptance is blocked because the written proof does not establish (C): it relies on an unjustified fixed-active-set neighborhood reduction and on an unwritten subdifferential/separation theorem, and it also reuses the predecessor's nonintegrality conclusion under the label F056 without a signed fact_id in the paragraph of use.",
      "critical_errors": [
        {
          "location": "Paragraph beginning \"Let v_1,...,v_L be the distinct values among x_1^*,...,x_K^*\"; sentence \"By the quoted property from F056, at least one exterior distinct value has noninteger grouped weight\".",
          "issue": "Hard Prohibition P3: unproven conditional premise; the proof assumes a residual narrowing without citing the signed fact that proves it."
        },
        {
          "location": "Paragraph after equation (B), sentence \"the finite-max subdifferential condition and separation give numbers alpha_tau>=0 ...\".",
          "issue": "Hard Prohibition P5: vague gesture at classical result without specific citation."
        }
      ],
      "gaps": [
        {
          "location": "Paragraph after equation (B), sentence beginning \"Because A is finite and the maximum of M_R is strict below log M_0 uniformly away from small neighborhoods of A ...\".",
          "issue": "Uniform separation away from neighborhoods of A only excludes inactive parameters far from the active points. It does not exclude parameters arbitrarily close to an active tau_i after perturbing the coordinates. For a smooth max family the old maximizers generally move, so the asserted identity log M_R = max_{tau in A} phi_tau on a neighborhood of x^* does not follow and is not established here. The subsequent convex weights and equation (C) therefore lack the required derivation as written."
        }
      ]
    },
    "verdict": "wrong",
    "repair_hints": "In the paragraph on distinct values, replace F056 with the signed predecessor fact_id 8e07646c1b5c8ff1 or derive the needed survivor/nonintegrality facts there. For the stationarity step, do not assert that the nearby supremum is attained only at the old active parameters. Instead prove the needed first-order statement directly: compactness and finiteness of A give, for every perturbation direction h, the one-sided derivative D^+(log M_R)(x^*)[h] = max_{tau in A} D phi_tau[h]; local minimality then yields max_{tau in A}(D phi_tau[h] - D log H[h]) >= 0 for every h. Write out the strict-separation argument (or cite a verified fact/checked source with a precise theorem identifier) to obtain alpha_tau >= 0 with sum 1 and hence (C)."
  },
  "verification_report": {
    "summary": "I checked the equivalence between M_C and M_R, the hypotheses for predecessor 8e07646c1b5c8ff1, the projective-line reparametrization, the active-point count, the eigenvalue formula for H, and the final rational-polynomial comparison. The later algebra is consistent once equation (C) is available. Acceptance is blocked because the written proof does not establish (C): it relies on an unjustified fixed-active-set neighborhood reduction and on an unwritten subdifferential/separation theorem, and it also reuses the predecessor's nonintegrality conclusion under the label F056 without a signed fact_id in the paragraph of use.",
    "critical_errors": [
      {
        "location": "Paragraph beginning \"Let v_1,...,v_L be the distinct values among x_1^*,...,x_K^*\"; sentence \"By the quoted property from F056, at least one exterior distinct value has noninteger grouped weight\".",
        "issue": "Hard Prohibition P3: unproven conditional premise; the proof assumes a residual narrowing without citing the signed fact that proves it."
      },
      {
        "location": "Paragraph after equation (B), sentence \"the finite-max subdifferential condition and separation give numbers alpha_tau>=0 ...\".",
        "issue": "Hard Prohibition P5: vague gesture at classical result without specific citation."
      }
    ],
    "gaps": [
      {
        "location": "Paragraph after equation (B), sentence beginning \"Because A is finite and the maximum of M_R is strict below log M_0 uniformly away from small neighborhoods of A ...\".",
        "issue": "Uniform separation away from neighborhoods of A only excludes inactive parameters far from the active points. It does not exclude parameters arbitrarily close to an active tau_i after perturbing the coordinates. For a smooth max family the old maximizers generally move, so the asserted identity log M_R = max_{tau in A} phi_tau on a neighborhood of x^* does not follow and is not established here. The subsequent convex weights and equation (C) therefore lack the required derivation as written."
      }
    ]
  },
  "repair_hints": "In the paragraph on distinct values, replace F056 with the signed predecessor fact_id 8e07646c1b5c8ff1 or derive the needed survivor/nonintegrality facts there. For the stationarity step, do not assert that the nearby supremum is attained only at the old active parameters. Instead prove the needed first-order statement directly: compactness and finiteness of A give, for every perturbation direction h, the one-sided derivative D^+(log M_R)(x^*)[h] = max_{tau in A} D phi_tau[h]; local minimality then yields max_{tau in A}(D phi_tau[h] - D log H[h]) >= 0 for every h. Write out the strict-separation argument (or cite a verified fact/checked source with a precise theorem identifier) to obtain alpha_tau >= 0 with sum 1 and hence (C).",
  "run_id": "redacted-run",
  "undefined_symbols": [
    "H(iu)",
    "H(u)",
    "H(y)",
    "H_0",
    "Kr_k",
    "L(\\rho_\\ell-1)",
    "L(\\xi-w_\\ell)",
    "M_0",
    "M_{\\mathbb R}",
    "M_{\\mathbb R}(x)",
    "M_{\\mathbb R}(x^*)",
    "M_{\\mathbb R}(x^0)",
    "M_{\\mathcal C}",
    "M_{\\mathcal C}(x)",
    "M_{\\mathcal C}(x^0)",
    "N+",
    "P(\\tau)",
    "Qr_k",
    "Z_{>0}",
    "alpha",
    "mu_X",
    "mu_X(x-1)",
    "r_1",
    "r_K",
    "r_k",
    "r_kx_k",
    "v_1",
    "v_L",
    "w_1",
    "w_L",
    "x_1",
    "x_K",
    "x_k",
    "x_kX",
    "xi",
    "y_1",
    "y_K",
    "y_k",
    "{A}",
    "{B}",
    "{C}",
    "{D}",
    "{E}"
  ],
  "stage": "verification"
}
<!-- hyra:end-body -->
