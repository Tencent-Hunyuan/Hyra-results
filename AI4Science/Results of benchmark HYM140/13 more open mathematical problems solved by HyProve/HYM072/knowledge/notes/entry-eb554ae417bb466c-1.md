# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-eb554ae417bb466c)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "The explicit promised-branch construction is mathematically coherent: the size bounds, rounding error, Weyl estimate, YES/NO preservation for the natural threshold problem, and output gap inequalities are correct under the usual identification of the source operator on the larger output register. However, the submitted fact cannot be certified. The final paragraph uses the hidden-promise formulation of F004 as a mathematical source without any supplied predecessor or definition, and the target occurrence problem's YES/NO and promise conventions are not stated self-containedly. Acceptance requires the entire statement and proof, so the verdict is wrong.",
      "critical_errors": [
        {
          "location": "Proof, final paragraph beginning 'Finally, under the hidden-promise convention of F004...'",
          "issue": "Hard Prohibition P1: cites problem.md as math source. Replace with a specific signed fact_id from the verified facts in the project's KNOWLEDGE.md. The proof asserts that F004 supplies fixed hidden polynomial bounds p_B,p_G; the supplied trusted snapshot has no predecessors or definitions, and the candidate statement does not make these polynomials explicit hypotheses with scopes."
        }
      ],
      "gaps": [
        {
          "location": "Statement, paragraph defining \\operatorname{Occ}_{1,2}(A,ZZ)",
          "issue": "Hard Prohibition P6: statement is not self-contained; the reader cannot determine the hypotheses from the statement alone. The input list and operator K are given, but the target promise/YES/NO conditions for \\operatorname{Occ}_{1,2}(A,ZZ) are not stated, although the proof relies on them and on an inverse-polynomial promise."
        }
      ]
    },
    "verdict": "wrong",
    "repair_hints": "Publish only a self-contained formulation: define \\operatorname{Occ}_{1,2}(A,ZZ) explicitly, including its YES and NO conditions and promise. For the final F004 assertion, either remove it, recast it as an explicit conditional with named rational p_B,p_G and their quantitative promise hypotheses, or cite the corresponding supplied verified fact_id and include it as a predecessor."
  },
  "verification_report": {
    "summary": "The explicit promised-branch construction is mathematically coherent: the size bounds, rounding error, Weyl estimate, YES/NO preservation for the natural threshold problem, and output gap inequalities are correct under the usual identification of the source operator on the larger output register. However, the submitted fact cannot be certified. The final paragraph uses the hidden-promise formulation of F004 as a mathematical source without any supplied predecessor or definition, and the target occurrence problem's YES/NO and promise conventions are not stated self-containedly. Acceptance requires the entire statement and proof, so the verdict is wrong.",
    "critical_errors": [
      {
        "location": "Proof, final paragraph beginning 'Finally, under the hidden-promise convention of F004...'",
        "issue": "Hard Prohibition P1: cites problem.md as math source. Replace with a specific signed fact_id from the verified facts in the project's KNOWLEDGE.md. The proof asserts that F004 supplies fixed hidden polynomial bounds p_B,p_G; the supplied trusted snapshot has no predecessors or definitions, and the candidate statement does not make these polynomials explicit hypotheses with scopes."
      }
    ],
    "gaps": [
      {
        "location": "Statement, paragraph defining \\operatorname{Occ}_{1,2}(A,ZZ)",
        "issue": "Hard Prohibition P6: statement is not self-contained; the reader cannot determine the hypotheses from the statement alone. The input list and operator K are given, but the target promise/YES/NO conditions for \\operatorname{Occ}_{1,2}(A,ZZ) are not stated, although the proof relies on them and on an inverse-polynomial promise."
      }
    ]
  },
  "repair_hints": "Publish only a self-contained formulation: define \\operatorname{Occ}_{1,2}(A,ZZ) explicitly, including its YES and NO conditions and promise. For the final F004 assertion, either remove it, recast it as an explicit conditional with named rational p_B,p_G and their quantitative promise hypotheses, or cite the corresponding supplied verified fact_id and include it as a predecessor.",
  "run_id": "redacted-run",
  "stage": "verification"
}
<!-- hyra:end-body -->
