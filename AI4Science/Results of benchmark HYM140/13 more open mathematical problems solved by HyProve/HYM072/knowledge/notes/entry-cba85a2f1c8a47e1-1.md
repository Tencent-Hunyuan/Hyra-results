# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-cba85a2f1c8a47e1)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "I checked the reduction, output syntax, promise claims, and spectral comparison in order. The proof is not accepted. It uses a wrong global mediator high-block inverse, assumes an individual bound on copied source low-locality terms that is absent from the source promise, and omits material promise/spectral lower-bound arguments. The target problem is also only identified by an unavailable convention rather than defined in the supplied snapshot.",
      "critical_errors": [
        {
          "location": "Spectral comparison: assertion 'H0 vanishes on P and equals at least Δ on Q; in fact H0=ΔQ', and the following definition 'D:=H0^{-1}=Δ^{-1}Q on Q'.",
          "issue": "For s≥2 this identity is false. Each one-block penalty is Δq_r, so H0=Δ∑_r q_r; a vector with k non-all-equal mediator blocks has eigenvalue kΔ. Hence H0 is not ΔQ and Δ^{-1}Q is not H0^{-1}. Equations (6) onward, including the extracted second- and third-order terms and the tail estimates, are based on this wrong inverse as written."
        },
        {
          "location": "Promise/size verification: assertion 'Every output term has norm at most T^3 ... while ||W's terms||≤B≤T^3'.",
          "issue": "The source promise bounds the total operator norm ||H_x|| and the triple weights p, but not the norms of individual terms in L_\u003c=2. Repetitions and scalar terms allow +cI and -cI with arbitrarily large c while ||H_x||≤B. Thus ||W's terms||≤B is false, and copying W verbatim need not obey the claimed output term-magnitude bound."
        },
        {
          "location": "Comparison of H_eff with H_in: 'By Perron--Frobenius, choose a nonzero nonnegative ground vector...'.",
          "issue": "Hard Prohibition P5: vague gesture at classical result without specific citation. The needed theorem is neither supplied as a signed fact in the trusted snapshot nor checked from an actual external source with applicable theorem data."
        }
      ],
      "gaps": [
        {
          "location": "Statement: definition of StoqLH_2 via 'F040's bounded stoquastic two-local problem with explicit convention'.",
          "issue": "Hard Prohibition P6: statement is not self-contained; the reader cannot determine the hypotheses from the statement alone."
        },
        {
          "location": "Promise/size verification: after bounding each listed term by P'_B(R).",
          "issue": "The theorem claims preservation of total magnitude bounds, but the proof never bounds the operator norm of H_out. The displayed mediator penalty sum has norm sΔ, not Δ, so a termwise estimate and the displayed P'_B(R) do not by themselves certify the total target promise; an additional estimate, and likely an extra polynomial factor in s/R, is missing."
        },
        {
          "location": "Final spectral paragraph: 'The first inequality also shows no eigenvalue lies below λ0−ε'.",
          "issue": "The self-energy estimate was only stated for |z|≤L+ε, while eigenvalues z\u003c−L−ε are not covered. The proof needs a separate global lower-bound or Schur-complement monotonicity argument for all z≤λ0−ε before concluding |λ_min(H_out)−λ0|≤ε."
        }
      ]
    },
    "verdict": "wrong",
    "repair_hints": "Redo the perturbation theory with the correct inverse of H0=Δ∑_r q_r; only its action next to PV or VP is Δ^{-1}, and every low-order identity using D must be reproved. Do not copy unbounded source W terms if termwise output bounds are required; preprocess them, strengthen the source convention explicitly, or change the theorem/target convention accordingly. Verify the target promise by bounding the full operator norm of H_out or revise P'_B, noting the missing factor from s simultaneous mediator penalties. Extend the Schur-complement argument to exclude all eigenvalues below λ0−ε, not only those in the disk |z|≤L+ε. Define the target StoqLH_2 convention inline or cite an applicable published fact, and supply a signed fact or checked external citation for any retained Perron--Frobenius step."
  },
  "verification_report": {
    "summary": "I checked the reduction, output syntax, promise claims, and spectral comparison in order. The proof is not accepted. It uses a wrong global mediator high-block inverse, assumes an individual bound on copied source low-locality terms that is absent from the source promise, and omits material promise/spectral lower-bound arguments. The target problem is also only identified by an unavailable convention rather than defined in the supplied snapshot.",
    "critical_errors": [
      {
        "location": "Spectral comparison: assertion 'H0 vanishes on P and equals at least Δ on Q; in fact H0=ΔQ', and the following definition 'D:=H0^{-1}=Δ^{-1}Q on Q'.",
        "issue": "For s≥2 this identity is false. Each one-block penalty is Δq_r, so H0=Δ∑_r q_r; a vector with k non-all-equal mediator blocks has eigenvalue kΔ. Hence H0 is not ΔQ and Δ^{-1}Q is not H0^{-1}. Equations (6) onward, including the extracted second- and third-order terms and the tail estimates, are based on this wrong inverse as written."
      },
      {
        "location": "Promise/size verification: assertion 'Every output term has norm at most T^3 ... while ||W's terms||≤B≤T^3'.",
        "issue": "The source promise bounds the total operator norm ||H_x|| and the triple weights p, but not the norms of individual terms in L_\u003c=2. Repetitions and scalar terms allow +cI and -cI with arbitrarily large c while ||H_x||≤B. Thus ||W's terms||≤B is false, and copying W verbatim need not obey the claimed output term-magnitude bound."
      },
      {
        "location": "Comparison of H_eff with H_in: 'By Perron--Frobenius, choose a nonzero nonnegative ground vector...'.",
        "issue": "Hard Prohibition P5: vague gesture at classical result without specific citation. The needed theorem is neither supplied as a signed fact in the trusted snapshot nor checked from an actual external source with applicable theorem data."
      }
    ],
    "gaps": [
      {
        "location": "Statement: definition of StoqLH_2 via 'F040's bounded stoquastic two-local problem with explicit convention'.",
        "issue": "Hard Prohibition P6: statement is not self-contained; the reader cannot determine the hypotheses from the statement alone."
      },
      {
        "location": "Promise/size verification: after bounding each listed term by P'_B(R).",
        "issue": "The theorem claims preservation of total magnitude bounds, but the proof never bounds the operator norm of H_out. The displayed mediator penalty sum has norm sΔ, not Δ, so a termwise estimate and the displayed P'_B(R) do not by themselves certify the total target promise; an additional estimate, and likely an extra polynomial factor in s/R, is missing."
      },
      {
        "location": "Final spectral paragraph: 'The first inequality also shows no eigenvalue lies below λ0−ε'.",
        "issue": "The self-energy estimate was only stated for |z|≤L+ε, while eigenvalues z\u003c−L−ε are not covered. The proof needs a separate global lower-bound or Schur-complement monotonicity argument for all z≤λ0−ε before concluding |λ_min(H_out)−λ0|≤ε."
      }
    ]
  },
  "repair_hints": "Redo the perturbation theory with the correct inverse of H0=Δ∑_r q_r; only its action next to PV or VP is Δ^{-1}, and every low-order identity using D must be reproved. Do not copy unbounded source W terms if termwise output bounds are required; preprocess them, strengthen the source convention explicitly, or change the theorem/target convention accordingly. Verify the target promise by bounding the full operator norm of H_out or revise P'_B, noting the missing factor from s simultaneous mediator penalties. Extend the Schur-complement argument to exclude all eigenvalues below λ0−ε, not only those in the disk |z|≤L+ε. Define the target StoqLH_2 convention inline or cite an applicable published fact, and supply a signed fact or checked external citation for any retained Perron--Frobenius step.",
  "run_id": "redacted-run",
  "stage": "verification"
}
<!-- hyra:end-body -->
