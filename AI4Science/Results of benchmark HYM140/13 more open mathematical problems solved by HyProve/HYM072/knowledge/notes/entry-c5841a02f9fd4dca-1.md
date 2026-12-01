# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-c5841a02f9fd4dca)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "I checked the construction sequentially. For inputs with a nonzero dimer span and satisfying the enlarged checks used in the proof, the dimer penalty, truncation, second-order F076 calculation, outer particle-number penalty, TIM conversion, and polynomial-bound estimates are coherent. The proof does not establish the theorem as stated: the displayed HCD promise permits zero-dimensional dimer spaces, where lambda_min and F076's nonzero-projection hypothesis are unavailable; and the claimed fixed fallback on all malformed or unpromised inputs is not implemented, because only syntactic and enlarged-D-promise failures are rejected.",
      "critical_errors": [
        {
          "location": "Statement: HCD definition; proof: 'Inside K, let P project inside K onto D_m' and 'Active fact F076 ... applies'",
          "issue": "The displayed HCD promise allows, for example, n=2, m=1, E=empty, with thresholds satisfying the numeric promise. Then D_m is the zero subspace, so lambda_min(H_x) is not defined and P=0. F076 explicitly assumes P is nonzero, so its conclusion cannot be invoked. The proof neither adds D_m nonempty to the source promise nor gives a zero-dimensional convention and a separate reduction argument."
        },
        {
          "location": "Statement: 'on malformed or unpromised inputs it outputs a fixed valid target instance'; proof: first paragraph, 'on any syntactic or enlarged-promise failure it emits the fixed target instance'",
          "issue": "The algorithm described only rejects failures of the enlarged promise: term bounds by D_B(N) and gap at least 1/D_G(N). Since D_B and D_G are allowed to be strictly larger than the original P_B^0 and P_G^0, a syntactically valid input can be source-unpromised yet pass these enlarged checks and proceed to the main construction. Thus the asserted fixed-fallback behavior for all source-unpromised inputs is not proved; for noneffective original coefficients the proof gives no effective way even to test the original promise exactly."
        }
      ],
      "gaps": [
        {
          "location": "Statement: definition of HCD and its YES/NO conditions by lambda_min(H_x)",
          "issue": "Hard Prohibition P6: statement is not self-contained; the reader cannot determine the hypotheses from the statement alone. In particular, the displayed promise does not state whether D_m must be nonempty or how lambda_min should be interpreted on the zero-dimensional span."
        }
      ]
    },
    "verdict": "wrong",
    "repair_hints": "Add an explicit source promise or convention making D_m nonzero and lambda_min defined, or supply a separate reduction/handling for zero-dimensional dimer spaces before invoking F076, which requires P nonzero. Also align the fallback clause with the algorithm: either claim only that syntactic or enlarged-D-promise failures produce the fixed target, or hardwire/check the original P_B^0 and P_G^0 promise and prove that this check is polynomial-time under the allowed noneffective-coefficient regime while defining precisely which outside-promise inputs must use the fallback."
  },
  "verification_report": {
    "summary": "I checked the construction sequentially. For inputs with a nonzero dimer span and satisfying the enlarged checks used in the proof, the dimer penalty, truncation, second-order F076 calculation, outer particle-number penalty, TIM conversion, and polynomial-bound estimates are coherent. The proof does not establish the theorem as stated: the displayed HCD promise permits zero-dimensional dimer spaces, where lambda_min and F076's nonzero-projection hypothesis are unavailable; and the claimed fixed fallback on all malformed or unpromised inputs is not implemented, because only syntactic and enlarged-D-promise failures are rejected.",
    "critical_errors": [
      {
        "location": "Statement: HCD definition; proof: 'Inside K, let P project inside K onto D_m' and 'Active fact F076 ... applies'",
        "issue": "The displayed HCD promise allows, for example, n=2, m=1, E=empty, with thresholds satisfying the numeric promise. Then D_m is the zero subspace, so lambda_min(H_x) is not defined and P=0. F076 explicitly assumes P is nonzero, so its conclusion cannot be invoked. The proof neither adds D_m nonempty to the source promise nor gives a zero-dimensional convention and a separate reduction argument."
      },
      {
        "location": "Statement: 'on malformed or unpromised inputs it outputs a fixed valid target instance'; proof: first paragraph, 'on any syntactic or enlarged-promise failure it emits the fixed target instance'",
        "issue": "The algorithm described only rejects failures of the enlarged promise: term bounds by D_B(N) and gap at least 1/D_G(N). Since D_B and D_G are allowed to be strictly larger than the original P_B^0 and P_G^0, a syntactically valid input can be source-unpromised yet pass these enlarged checks and proceed to the main construction. Thus the asserted fixed-fallback behavior for all source-unpromised inputs is not proved; for noneffective original coefficients the proof gives no effective way even to test the original promise exactly."
      }
    ],
    "gaps": [
      {
        "location": "Statement: definition of HCD and its YES/NO conditions by lambda_min(H_x)",
        "issue": "Hard Prohibition P6: statement is not self-contained; the reader cannot determine the hypotheses from the statement alone. In particular, the displayed promise does not state whether D_m must be nonempty or how lambda_min should be interpreted on the zero-dimensional span."
      }
    ]
  },
  "repair_hints": "Add an explicit source promise or convention making D_m nonzero and lambda_min defined, or supply a separate reduction/handling for zero-dimensional dimer spaces before invoking F076, which requires P nonzero. Also align the fallback clause with the algorithm: either claim only that syntactic or enlarged-D-promise failures produce the fixed target, or hardwire/check the original P_B^0 and P_G^0 promise and prove that this check is polynomial-time under the allowed noneffective-coefficient regime while defining precisely which outside-promise inputs must use the fallback.",
  "run_id": "redacted-run",
  "stage": "verification"
}
<!-- hyra:end-body -->
