# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-3be1df64da844d4c)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "I audited the proof in written order with no computation and no usable predecessor facts. The arguments for containment of I(S) in an arbitrary nonunital generating set, finiteness of I(S), existence of a minimum-degree indecomposable, strong-induction generation by I(S), uniqueness of the inclusion-minimal generating set, invariance under isomorphisms, and k >= 1 are valid. In the last part the definition of pi is adequately explained and surjectivity plus the basis images are proved, but the proof omits an explicit verification that pi preserves addition as multiplication.",
      "critical_errors": [],
      "gaps": [
        {
          "location": "Final paragraph; claim that the canonical map pi is a semigroup homomorphism",
          "issue": "The proof never shows that for u and v in N_0^k minus {0}, pi(u+v) equals pi(u)pi(v). It only gives well-definedness/order-independence, surjectivity, and pi(e_j)=i_j. The homomorphism law needs the additional observation that u+v is nonzero and that a representing sequence for u+v can be chosen by concatenating representing sequences for u and v; associativity then yields the displayed equality."
        }
      ]
    },
    "verdict": "wrong",
    "repair_hints": "Add one explicit verification before the final conclusion: if u and v are nonzero, then u+v is nonzero. Choose finite sequences A and B with multiplicities u and v, concatenate them, and use associativity together with the already stated commutativity/order-independence to obtain pi(u+v)=product(A B)=product(A) product(B)=pi(u)pi(v). Then the existing surjectivity argument and pi(e_j)=i_j complete part (5)."
  },
  "verification_report": {
    "summary": "I audited the proof in written order with no computation and no usable predecessor facts. The arguments for containment of I(S) in an arbitrary nonunital generating set, finiteness of I(S), existence of a minimum-degree indecomposable, strong-induction generation by I(S), uniqueness of the inclusion-minimal generating set, invariance under isomorphisms, and k >= 1 are valid. In the last part the definition of pi is adequately explained and surjectivity plus the basis images are proved, but the proof omits an explicit verification that pi preserves addition as multiplication.",
    "critical_errors": [],
    "gaps": [
      {
        "location": "Final paragraph; claim that the canonical map pi is a semigroup homomorphism",
        "issue": "The proof never shows that for u and v in N_0^k minus {0}, pi(u+v) equals pi(u)pi(v). It only gives well-definedness/order-independence, surjectivity, and pi(e_j)=i_j. The homomorphism law needs the additional observation that u+v is nonzero and that a representing sequence for u+v can be chosen by concatenating representing sequences for u and v; associativity then yields the displayed equality."
      }
    ]
  },
  "repair_hints": "Add one explicit verification before the final conclusion: if u and v are nonzero, then u+v is nonzero. Choose finite sequences A and B with multiplicities u and v, concatenate them, and use associativity together with the already stated commutativity/order-independence to obtain pi(u+v)=product(A B)=product(A) product(B)=pi(u)pi(v). Then the existing surjectivity argument and pi(e_j)=i_j complete part (5).",
  "run_id": "redacted-run",
  "undefined_symbols": [
    "I(S)",
    "I(T)",
    "N_0",
    "N_{>0}",
    "e_j",
    "g_1",
    "g_2",
    "g_i",
    "g_n",
    "i_1",
    "i_j",
    "i_k",
    "omega",
    "psi",
    "u_1",
    "u_j",
    "u_k",
    "x_0"
  ],
  "stage": "verification"
}
<!-- hyra:end-body -->
