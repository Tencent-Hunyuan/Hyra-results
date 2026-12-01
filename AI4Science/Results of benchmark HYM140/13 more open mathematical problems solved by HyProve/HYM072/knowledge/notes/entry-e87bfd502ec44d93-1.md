# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-e87bfd502ec44d93)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "I checked the statement and proof in order. The Jordan-Wigner reduction and singular-value computation are structurally relevant, but the submitted argument is not certifiable. The Bogoliubov change of variables is supported by a false normalization identity, the perturbation estimate contains a contradictory inequality in one case, and item 4 does not state necessary parameter scopes. Therefore the candidate proof cannot be accepted as written.",
      "critical_errors": [
        {
          "location": "After definition W=(1/2)[[V+U,V-U],[V-U,V+U]], paragraph 'Writing P=V+U and Q=V-U'",
          "issue": "For standard SVD matrices U,V, the displayed P,Q satisfy PP^T+QQ^T=4I, not 2I. With the displayed factor 1/2 in W, the canonical-anticommutation verification and the later identity C=W^TB require WW^T=I, equivalently PP^T+QQ^T=4I. The printed identity is false; as written it would only give {b_j,b_k^dagger}=(1/2)delta_jk, so this key step is invalid."
        },
        {
          "location": "Perturbation lower bound, paragraph beginning 'For t=norm(q)'",
          "issue": "In the branch D\u003cLambda the proof asserts D-2Lambda>-Lambda. This is equivalent to D>Lambda and contradicts the branch assumption, so it does not justify the claimed bound. The argument needs either a proof that this branch is impossible under the Delta condition or a correct inequality such as D-2Lambda>=-2Lambda>-eta after deriving eta>4Lambda."
        }
      ],
      "gaps": [
        {
          "location": "Statement, item 4",
          "issue": "Hard Prohibition P6: statement is not self-contained; the reader cannot determine the hypotheses from the statement alone. Item 4 neither requires eta to be rational although it asserts rationality of A_out and B_out, nor restates that Delta is an integer satisfying the item-3 lower bound although the conclusions for H_Delta rely on item 3. Under the literal scope, the rationality conclusion is false for an admissible irrational eta."
        }
      ]
    },
    "verdict": "wrong",
    "repair_hints": "Correct the normalization: for P=V+U, Q=V-U and W=(1/2)[[P,Q],[Q,P]], prove PP^T+QQ^T=4I and PQ^T+QP^T=0; if another normalization is intended, adjust W and all subsequent block computations consistently. In the perturbation estimate, avoid the contradictory branch: prove from Delta>=max{1,ceil(2Lambda+4Lambda^2/eta)} that D>=Lambda (separate Delta=1 from Delta>1), or handle D\u003cLambda with the valid estimate D-2Lambda>=-2Lambda>-eta. Finally restate item 4 explicitly under rational eta>0 and the same admissible integer Delta bound as item 3 before asserting rational thresholds; then recheck all constants and endpoint cases in the revised proof."
  },
  "verification_report": {
    "summary": "I checked the statement and proof in order. The Jordan-Wigner reduction and singular-value computation are structurally relevant, but the submitted argument is not certifiable. The Bogoliubov change of variables is supported by a false normalization identity, the perturbation estimate contains a contradictory inequality in one case, and item 4 does not state necessary parameter scopes. Therefore the candidate proof cannot be accepted as written.",
    "critical_errors": [
      {
        "location": "After definition W=(1/2)[[V+U,V-U],[V-U,V+U]], paragraph 'Writing P=V+U and Q=V-U'",
        "issue": "For standard SVD matrices U,V, the displayed P,Q satisfy PP^T+QQ^T=4I, not 2I. With the displayed factor 1/2 in W, the canonical-anticommutation verification and the later identity C=W^TB require WW^T=I, equivalently PP^T+QQ^T=4I. The printed identity is false; as written it would only give {b_j,b_k^dagger}=(1/2)delta_jk, so this key step is invalid."
      },
      {
        "location": "Perturbation lower bound, paragraph beginning 'For t=norm(q)'",
        "issue": "In the branch D\u003cLambda the proof asserts D-2Lambda>-Lambda. This is equivalent to D>Lambda and contradicts the branch assumption, so it does not justify the claimed bound. The argument needs either a proof that this branch is impossible under the Delta condition or a correct inequality such as D-2Lambda>=-2Lambda>-eta after deriving eta>4Lambda."
      }
    ],
    "gaps": [
      {
        "location": "Statement, item 4",
        "issue": "Hard Prohibition P6: statement is not self-contained; the reader cannot determine the hypotheses from the statement alone. Item 4 neither requires eta to be rational although it asserts rationality of A_out and B_out, nor restates that Delta is an integer satisfying the item-3 lower bound although the conclusions for H_Delta rely on item 3. Under the literal scope, the rationality conclusion is false for an admissible irrational eta."
      }
    ]
  },
  "repair_hints": "Correct the normalization: for P=V+U, Q=V-U and W=(1/2)[[P,Q],[Q,P]], prove PP^T+QQ^T=4I and PQ^T+QP^T=0; if another normalization is intended, adjust W and all subsequent block computations consistently. In the perturbation estimate, avoid the contradictory branch: prove from Delta>=max{1,ceil(2Lambda+4Lambda^2/eta)} that D>=Lambda (separate Delta=1 from Delta>1), or handle D\u003cLambda with the valid estimate D-2Lambda>=-2Lambda>-eta. Finally restate item 4 explicitly under rational eta>0 and the same admissible integer Delta bound as item 3 before asserting rational thresholds; then recheck all constants and endpoint cases in the revised proof.",
  "run_id": "redacted-run",
  "stage": "verification"
}
<!-- hyra:end-body -->
