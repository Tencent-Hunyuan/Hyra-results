# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-cd8692a6abe04d54)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "I checked the capacity preliminaries, the construction of the small-volume Sobolev--Poincare estimate, and the eventual energy/mass iteration. The algebraic consequences of estimate (1), including testing the equation by u, the choice of delta_1, and the final uniform limits, are coherent if (1) is accepted. However, the supplied predecessor snapshot contains no active facts, and the proof obtains (1) through unspecified appeals to Sobolev and Morrey inequalities rather than through an explicit admissible fact or a checked external theorem with identifiers. I also found two omitted elementary cases that are needed for literal completeness: measurability of p-quasi-open sets before integrating over A, and the |A|=0 case before dividing by a power of rho in the p>N argument. Under the verifier rules these are sufficient to withhold certification.",
      "critical_errors": [
        {
          "location": "Proof of uniform estimate (1), case p\u003cN: paragraph beginning 'For p\u003cN' and the sentence 'The Sobolev inequality on Omega gives ...'",
          "issue": "Hard Prohibition P5: vague gesture at classical result without specific citation."
        },
        {
          "location": "Proof of uniform estimate (1), case p=N: sentence 'the Sobolev embedding W^{1,N}_0(Omega) hookrightarrow L^sigma(Omega) gives the same estimate'",
          "issue": "Hard Prohibition P5: vague gesture at classical result without specific citation."
        },
        {
          "location": "Proof of uniform estimate (1), case p>N: sentence 'Morrey's inequality gives uniform convergence of V_epsilon to the continuous representative of V'",
          "issue": "Hard Prohibition P5: vague gesture at classical result without specific citation."
        }
      ],
      "gaps": [
        {
          "location": "Opening definitions and transition to the claim 'for every measurable A'",
          "issue": "The proof defines p-quasi-open sets but does not show that such sets are Lebesgue measurable, although it uses |A| and integrals over A throughout. This measurability follows from selecting open U_n containing A with cap_p(U_n\\A)\u003c1/n and controlling outer measure, but the derivation is omitted."
        },
        {
          "location": "Proof of uniform estimate (1), case p>N: after setting rho=(|A|/omega_N)^{1/N}",
          "issue": "The displayed estimate uses rho^{-a}|A|. If |A|=0 this expression is undefined. The estimate is trivial in that case, or nonempty p-quasi-open sets have positive measure when p>N after an additional argument, but neither separate treatment is given."
        }
      ]
    },
    "verdict": "wrong",
    "repair_hints": "Supply admissible justification for the Sobolev inequality in the subcritical case, the W^{1,N}_0 embedding into every finite L^sigma, and the Morrey/mollifier convergence used in the supercritical case: either cite an active verified predecessor fact with matching hypotheses or cite and check a specific external theorem with paper/theorem/arXiv identifiers, or include self-contained proofs. Also add the elementary argument that p-quasi-open sets are Lebesgue measurable and explicitly handle |A|=0 before defining rho in the p>N case."
  },
  "verification_report": {
    "summary": "I checked the capacity preliminaries, the construction of the small-volume Sobolev--Poincare estimate, and the eventual energy/mass iteration. The algebraic consequences of estimate (1), including testing the equation by u, the choice of delta_1, and the final uniform limits, are coherent if (1) is accepted. However, the supplied predecessor snapshot contains no active facts, and the proof obtains (1) through unspecified appeals to Sobolev and Morrey inequalities rather than through an explicit admissible fact or a checked external theorem with identifiers. I also found two omitted elementary cases that are needed for literal completeness: measurability of p-quasi-open sets before integrating over A, and the |A|=0 case before dividing by a power of rho in the p>N argument. Under the verifier rules these are sufficient to withhold certification.",
    "critical_errors": [
      {
        "location": "Proof of uniform estimate (1), case p\u003cN: paragraph beginning 'For p\u003cN' and the sentence 'The Sobolev inequality on Omega gives ...'",
        "issue": "Hard Prohibition P5: vague gesture at classical result without specific citation."
      },
      {
        "location": "Proof of uniform estimate (1), case p=N: sentence 'the Sobolev embedding W^{1,N}_0(Omega) hookrightarrow L^sigma(Omega) gives the same estimate'",
        "issue": "Hard Prohibition P5: vague gesture at classical result without specific citation."
      },
      {
        "location": "Proof of uniform estimate (1), case p>N: sentence 'Morrey's inequality gives uniform convergence of V_epsilon to the continuous representative of V'",
        "issue": "Hard Prohibition P5: vague gesture at classical result without specific citation."
      }
    ],
    "gaps": [
      {
        "location": "Opening definitions and transition to the claim 'for every measurable A'",
        "issue": "The proof defines p-quasi-open sets but does not show that such sets are Lebesgue measurable, although it uses |A| and integrals over A throughout. This measurability follows from selecting open U_n containing A with cap_p(U_n\\A)\u003c1/n and controlling outer measure, but the derivation is omitted."
      },
      {
        "location": "Proof of uniform estimate (1), case p>N: after setting rho=(|A|/omega_N)^{1/N}",
        "issue": "The displayed estimate uses rho^{-a}|A|. If |A|=0 this expression is undefined. The estimate is trivial in that case, or nonempty p-quasi-open sets have positive measure when p>N after an additional argument, but neither separate treatment is given."
      }
    ]
  },
  "repair_hints": "Supply admissible justification for the Sobolev inequality in the subcritical case, the W^{1,N}_0 embedding into every finite L^sigma, and the Morrey/mollifier convergence used in the supercritical case: either cite an active verified predecessor fact with matching hypotheses or cite and check a specific external theorem with paper/theorem/arXiv identifiers, or include self-contained proofs. Also add the elementary argument that p-quasi-open sets are Lebesgue measurable and explicitly handle |A|=0 before defining rho in the p>N case.",
  "run_id": "redacted-run",
  "stage": "verification"
}
<!-- hyra:end-body -->
