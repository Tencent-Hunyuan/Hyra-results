# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-d35a1dfc80c142f7)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "I checked the constants, the one-branch diagonalization and ground projector, the overlap constants for same/shared/disjoint supports, the matrix/projector argument, the support-partition consequence, and the variational upper bound. The key local computations are sound, but the two-support 'overlap component' specialization is not correctly stated/proved for the full Hamiltonian, and one Hilbert-space identification in the shared-overlap calculation is invalid as written. Therefore the candidate cannot be accepted.",
      "critical_errors": [
        {
          "location": "Statement beginning 'More generally, if one overlap component contains only two distinct supports...' and proof paragraph beginning 'For two distinct supports sharing one work vertex...'.",
          "issue": "The proof applies the block estimate (7), which bounds only lambda_min(sum_{b in C} L_b) for the selected block C, but the displayed inequality uses an unqualified lambda_min in a theorem whose operator is H_R(L). If branch labels outside C exist, their blocks must also contribute |C'| epsilon and Delta(|C'|-theta(C')); outside singleton blocks already contribute |C'| epsilon\u003c0, so omitting all remaining blocks gives a generally false full-graph lower bound. Under the natural full-Hamiltonian reading the statement contradicts the proved variational upper bound: add sufficiently many disjoint branch components, so M R grows while the displayed RHS stays fixed and -M R(1+gamma) becomes smaller. The formula is valid as a block/sub-Hamiltonian bound, or for H_R(L) when L+S=MR, but it needs those extra terms otherwise."
        }
      ],
      "gaps": [
        {
          "location": "Statement, two-support paragraph and final matching sentence; proof, final special-cases paragraph.",
          "issue": "Hard Prohibition P6: statement is not self-contained; the reader cannot determine the hypotheses from the statement alone. The phrase 'overlap component' is not defined, the operator in the two-support display is not specified, and 'the earlier matching bound' is neither displayed nor identified, so a reader cannot tell whether the assertion concerns the full H_R(L), the chosen block, or an isolated component."
        },
        {
          "location": "Proof, 'Pairwise norms of ground projectors', shared-one-work-bit paragraph, sentence 'Identify ran Pi_1 with the register of the second branch, including the shared bit w...'.",
          "issue": "This Hilbert-space identification is not valid as stated. Since Pi_1 fixes one vector on w,p,a,b, ran Pi_1 is isomorphic to the second-only register q,c,d, not to the second-branch register including w; the dimensions differ. The following formula for K is the correct one under the second-only identification, but the proof should state and justify that identification rather than the impossible one."
        }
      ]
    },
    "verdict": "wrong",
    "repair_hints": "For the two-support component, either write lambda_min of the block Hamiltonian sum_{b in C} L_b explicitly, or keep lambda_min(H_R(L)) and add all remaining block contributions, including the negative epsilon terms. Define the overlap graph/component and specify which Hamiltonian each displayed lambda_min refers to; state the earlier matching bound explicitly or omit the comparison. In the shared-one-vertex projector calculation, identify ran Pi_1 with the second-only register q,c,d and derive K=sum_{w,w'} \u003cpsi_w|psi_w'> |phi_w>\u003cphi_w'| there. Then recheck the consequences."
  },
  "verification_report": {
    "summary": "I checked the constants, the one-branch diagonalization and ground projector, the overlap constants for same/shared/disjoint supports, the matrix/projector argument, the support-partition consequence, and the variational upper bound. The key local computations are sound, but the two-support 'overlap component' specialization is not correctly stated/proved for the full Hamiltonian, and one Hilbert-space identification in the shared-overlap calculation is invalid as written. Therefore the candidate cannot be accepted.",
    "critical_errors": [
      {
        "location": "Statement beginning 'More generally, if one overlap component contains only two distinct supports...' and proof paragraph beginning 'For two distinct supports sharing one work vertex...'.",
        "issue": "The proof applies the block estimate (7), which bounds only lambda_min(sum_{b in C} L_b) for the selected block C, but the displayed inequality uses an unqualified lambda_min in a theorem whose operator is H_R(L). If branch labels outside C exist, their blocks must also contribute |C'| epsilon and Delta(|C'|-theta(C')); outside singleton blocks already contribute |C'| epsilon\u003c0, so omitting all remaining blocks gives a generally false full-graph lower bound. Under the natural full-Hamiltonian reading the statement contradicts the proved variational upper bound: add sufficiently many disjoint branch components, so M R grows while the displayed RHS stays fixed and -M R(1+gamma) becomes smaller. The formula is valid as a block/sub-Hamiltonian bound, or for H_R(L) when L+S=MR, but it needs those extra terms otherwise."
      }
    ],
    "gaps": [
      {
        "location": "Statement, two-support paragraph and final matching sentence; proof, final special-cases paragraph.",
        "issue": "Hard Prohibition P6: statement is not self-contained; the reader cannot determine the hypotheses from the statement alone. The phrase 'overlap component' is not defined, the operator in the two-support display is not specified, and 'the earlier matching bound' is neither displayed nor identified, so a reader cannot tell whether the assertion concerns the full H_R(L), the chosen block, or an isolated component."
      },
      {
        "location": "Proof, 'Pairwise norms of ground projectors', shared-one-work-bit paragraph, sentence 'Identify ran Pi_1 with the register of the second branch, including the shared bit w...'.",
        "issue": "This Hilbert-space identification is not valid as stated. Since Pi_1 fixes one vector on w,p,a,b, ran Pi_1 is isomorphic to the second-only register q,c,d, not to the second-branch register including w; the dimensions differ. The following formula for K is the correct one under the second-only identification, but the proof should state and justify that identification rather than the impossible one."
      }
    ]
  },
  "repair_hints": "For the two-support component, either write lambda_min of the block Hamiltonian sum_{b in C} L_b explicitly, or keep lambda_min(H_R(L)) and add all remaining block contributions, including the negative epsilon terms. Define the overlap graph/component and specify which Hamiltonian each displayed lambda_min refers to; state the earlier matching bound explicitly or omit the comparison. In the shared-one-vertex projector calculation, identify ran Pi_1 with the second-only register q,c,d and derive K=sum_{w,w'} \u003cpsi_w|psi_w'> |phi_w>\u003cphi_w'| there. Then recheck the consequences.",
  "run_id": "redacted-run",
  "stage": "verification"
}
<!-- hyra:end-body -->
