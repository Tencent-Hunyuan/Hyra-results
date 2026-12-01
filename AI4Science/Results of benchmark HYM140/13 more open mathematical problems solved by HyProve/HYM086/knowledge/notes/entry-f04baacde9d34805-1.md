# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-f04baacde9d34805)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "I checked the shooting/insertion construction, the hypothesis verification for predecessor db8823580fd8e7cf, the bracket construction, the tail perturbation argument, weak formulation, and projection estimates in written order. The predecessor is an active supplied fact and its hypotheses are largely addressed by the construction. Nevertheless the candidate is not acceptable as written: the statement's final projection estimate is false for the admissible zero test function, and the written proof also contains an invalid appending step in the tail-persistence section and an unchecked use of the theorem's arbitrary radius.",
      "critical_errors": [
        {
          "location": "Statement, final projection estimates; proof Step 6, the chain ending in \"\u003c beta ||phi||_2\" and the following \"Consequently\" surplus.",
          "issue": "The statement quantifies over every nonnegative phi in L^2, including phi identically 0. For that phi all four half-interval integrals and ||phi||_2 are zero, so the asserted chain gives 0 \u003c beta*0 = 0 and the asserted surplus gives 0 > 0. Thus the stated conclusion is false already under its own quantifiers; the proof repeats the same invalid strict inequalities."
        },
        {
          "location": "Proof Step 4, first paragraph on an L^1 tail q; the same assertion is reused for q=g_n and q=g.",
          "issue": "Before proving equality at x_0, the proof restricts a perturbed solution to [0,x_0] and says that appending the baseline solution after x_0 gives an F-solution. That appended function is not a shooting trajectory (indeed not necessarily absolutely continuous) unless the state already agrees with the baseline at x_0, which is exactly the missing conclusion. Hence the proof has not justified D(x_0)=E(x_0)=0 for estimate (4) or its applications. A valid argument would first establish uniqueness on [0,x_0], for example by extending the local F-solution after x_0 by some continuation and then invoking the predecessor's global uniqueness."
        }
      ],
      "gaps": [
        {
          "location": "Proof Step 2, paragraph choosing rho in (0,rho_1); proof Step 3, definition of H_0 and J_i.",
          "issue": "The symbol rho is fixed by the theorem's outer universal quantifier, while the proof chooses an auxiliary rho satisfying smallness conditions and then uses that value to ensure J_i is contained in (alpha^flat, alpha^flat+rho). The proof never imposes that the auxiliary radius be below the prescribed radius from the theorem. Therefore the required containment for arbitrarily small prescribed positive radii is not established by the written argument."
        }
      ]
    },
    "verdict": "wrong",
    "repair_hints": "First repair the projection claim itself: either quantify the strict inequality and strict surplus only over phi not identically zero, or handle phi=0 separately and use a non-strict bound at that point. Next, rename the auxiliary closeness radius, fix the theorem's prescribed rho at the start, choose an auxiliary rho_0 \u003c min(rho, rho_1), and use the prescribed rho when defining H_0. Finally, replace the Step 4 baseline-append sentence by a genuine uniqueness argument on [0,x_0] (e.g. continue an arbitrary local F-solution past x_0, then apply predecessor uniqueness) before deriving estimate (4)."
  },
  "verification_report": {
    "summary": "I checked the shooting/insertion construction, the hypothesis verification for predecessor db8823580fd8e7cf, the bracket construction, the tail perturbation argument, weak formulation, and projection estimates in written order. The predecessor is an active supplied fact and its hypotheses are largely addressed by the construction. Nevertheless the candidate is not acceptable as written: the statement's final projection estimate is false for the admissible zero test function, and the written proof also contains an invalid appending step in the tail-persistence section and an unchecked use of the theorem's arbitrary radius.",
    "critical_errors": [
      {
        "location": "Statement, final projection estimates; proof Step 6, the chain ending in \"\u003c beta ||phi||_2\" and the following \"Consequently\" surplus.",
        "issue": "The statement quantifies over every nonnegative phi in L^2, including phi identically 0. For that phi all four half-interval integrals and ||phi||_2 are zero, so the asserted chain gives 0 \u003c beta*0 = 0 and the asserted surplus gives 0 > 0. Thus the stated conclusion is false already under its own quantifiers; the proof repeats the same invalid strict inequalities."
      },
      {
        "location": "Proof Step 4, first paragraph on an L^1 tail q; the same assertion is reused for q=g_n and q=g.",
        "issue": "Before proving equality at x_0, the proof restricts a perturbed solution to [0,x_0] and says that appending the baseline solution after x_0 gives an F-solution. That appended function is not a shooting trajectory (indeed not necessarily absolutely continuous) unless the state already agrees with the baseline at x_0, which is exactly the missing conclusion. Hence the proof has not justified D(x_0)=E(x_0)=0 for estimate (4) or its applications. A valid argument would first establish uniqueness on [0,x_0], for example by extending the local F-solution after x_0 by some continuation and then invoking the predecessor's global uniqueness."
      }
    ],
    "gaps": [
      {
        "location": "Proof Step 2, paragraph choosing rho in (0,rho_1); proof Step 3, definition of H_0 and J_i.",
        "issue": "The symbol rho is fixed by the theorem's outer universal quantifier, while the proof chooses an auxiliary rho satisfying smallness conditions and then uses that value to ensure J_i is contained in (alpha^flat, alpha^flat+rho). The proof never imposes that the auxiliary radius be below the prescribed radius from the theorem. Therefore the required containment for arbitrarily small prescribed positive radii is not established by the written argument."
      }
    ]
  },
  "repair_hints": "First repair the projection claim itself: either quantify the strict inequality and strict surplus only over phi not identically zero, or handle phi=0 separately and use a non-strict bound at that point. Next, rename the auxiliary closeness radius, fix the theorem's prescribed rho at the start, choose an auxiliary rho_0 \u003c min(rho, rho_1), and use the prescribed rho when defining H_0. Finally, replace the Step 4 baseline-append sentence by a genuine uniqueness argument on [0,x_0] (e.g. continue an arbitrary local F-solution past x_0, then apply predecessor uniqueness) before deriving estimate (4).",
  "run_id": "redacted-run",
  "stage": "verification"
}
<!-- hyra:end-body -->
