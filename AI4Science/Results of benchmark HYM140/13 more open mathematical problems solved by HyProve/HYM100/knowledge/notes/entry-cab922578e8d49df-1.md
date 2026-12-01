# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-cab922578e8d49df)

<!-- hyra:body -->
{
  "accepted": true,
  "published": true,
  "fact_id": "5ef0cbcb5e762816",
  "verdict": "correct",
  "raw_verification": {
    "verification_report": {
      "summary": "The proof is correct. It first derives from the trusted predecessor 7a4e94fd87e5fba1 that no element z satisfies z=z^n for n>=2: the case n=2 is an idempotent directly, and for n>2 it applies the predecessor with x=z, y=z^(n-2), i=1, j=2, whose hypotheses hold because z=z^2 z^(n-2). The auxiliary map is well defined without using an identity: the zero-value branch only returns x, and the positive-value branch uses positive powers of the chosen b. The homomorphism check covers all cases of additivity of lambda; in the mixed and positive-positive cases commutativity and associativity give exactly the required equality. Thus the Lesokhin hypothesis applies to this endomorphism and yields a single positive exponent r. If some a had lambda(a)=0, then a=a^r, so the derived no-periodicity property forces r=1. Evaluating at the chosen b with lambda(b)>0 gives b=b^(lambda(b)+1), with exponent at least 2, again contradicting the derived property. Hence no element has lambda-value 0, and since values lie in N0 every value is positive. The unused finite-generation hypothesis is explicitly accounted for; no external reference is needed.",
      "critical_errors": [],
      "gaps": []
    },
    "verdict": "correct",
    "repair_hints": ""
  },
  "verification_report": {
    "summary": "The proof is correct. It first derives from the trusted predecessor 7a4e94fd87e5fba1 that no element z satisfies z=z^n for n>=2: the case n=2 is an idempotent directly, and for n>2 it applies the predecessor with x=z, y=z^(n-2), i=1, j=2, whose hypotheses hold because z=z^2 z^(n-2). The auxiliary map is well defined without using an identity: the zero-value branch only returns x, and the positive-value branch uses positive powers of the chosen b. The homomorphism check covers all cases of additivity of lambda; in the mixed and positive-positive cases commutativity and associativity give exactly the required equality. Thus the Lesokhin hypothesis applies to this endomorphism and yields a single positive exponent r. If some a had lambda(a)=0, then a=a^r, so the derived no-periodicity property forces r=1. Evaluating at the chosen b with lambda(b)>0 gives b=b^(lambda(b)+1), with exponent at least 2, again contradicting the derived property. Hence no element has lambda-value 0, and since values lie in N0 every value is positive. The unused finite-generation hypothesis is explicitly accounted for; no external reference is needed.",
    "critical_errors": [],
    "gaps": []
  },
  "repair_hints": "",
  "run_id": "redacted-run",
  "undefined_symbols": [
    "N_0",
    "Z_{>0}"
  ],
  "stage": "published"
}
<!-- hyra:end-body -->
