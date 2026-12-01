# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-4ecd8443feb541a8)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "I checked the LP elimination formula, concavity and Lipschitz properties, the pointwise lower bound, the Jensen upper bound for a fixed vector of incidence marginals, the finite-net reduction, and the martingale concentration argument. The proof is not certifiable as written because its stated construction of the net does not always satisfy the cardinality bound used in display (7). A concrete parameter choice in the theorem's scope refutes the displayed justification for that bound; the rest of the strategy is repairable by an explicit large-eta case or by a corrected net bound with adjusted constants.",
      "critical_errors": [
        {
          "location": "Upper bound, paragraph beginning 'Put a:=...' and the sentence 'Such a net can be chosen with |N|\u003c=...: with r=ceil(q/a), round ...'",
          "issue": "The cardinality estimate is false for the displayed rounding construction when a is large. For example take q=2, k=1, eta=50 and an instance with one unary constraint, so m=N=1 and a=eta/(kq)=25. Then r=ceil(q/a)=ceil(0.08)=1, and rounding gives the two simplex points (0,1) and (1,0), so |N|=2, while (1+q/a)^{qN}=(1.08)^2\u003c2. Hence the later substitution log|N|\u003c=qkm log(1+q/a) is not justified for the constructed net. The proof needs an additional trivial case for large eta (where the theorem follows from 0\u003c=BLP\u003c=1 and the pointwise lower bound) or an explicitly proved valid cardinality bound and corresponding adjustment of D."
        }
      ],
      "gaps": []
    },
    "verdict": "wrong",
    "repair_hints": "First handle eta>=1 separately: for any positive D (in particular the displayed D), the lower bound proved in the draft and 0\u003c=BLP\u003c=1 give 0\u003c=E BLP(Phi_Pi)-BLP(Phi)\u003c=1\u003c=eta. Then assume eta\u003c1, so a=eta/(kq)\u003c1; for x=q/a>q the displayed rounding grid has size at most binom(ceil(x)+q-1,q-1)^N \u003c= (x+2)^{(q-1)N} \u003c= (x+1)^{qN}=(1+q/a)^{qN} (with q=1 immediate), validating the used estimate. Alternatively, replace the unjustified net-size inequality by a uniformly valid one such as a bound with 2q/a inside the logarithm and increase D accordingly."
  },
  "verification_report": {
    "summary": "I checked the LP elimination formula, concavity and Lipschitz properties, the pointwise lower bound, the Jensen upper bound for a fixed vector of incidence marginals, the finite-net reduction, and the martingale concentration argument. The proof is not certifiable as written because its stated construction of the net does not always satisfy the cardinality bound used in display (7). A concrete parameter choice in the theorem's scope refutes the displayed justification for that bound; the rest of the strategy is repairable by an explicit large-eta case or by a corrected net bound with adjusted constants.",
    "critical_errors": [
      {
        "location": "Upper bound, paragraph beginning 'Put a:=...' and the sentence 'Such a net can be chosen with |N|\u003c=...: with r=ceil(q/a), round ...'",
        "issue": "The cardinality estimate is false for the displayed rounding construction when a is large. For example take q=2, k=1, eta=50 and an instance with one unary constraint, so m=N=1 and a=eta/(kq)=25. Then r=ceil(q/a)=ceil(0.08)=1, and rounding gives the two simplex points (0,1) and (1,0), so |N|=2, while (1+q/a)^{qN}=(1.08)^2\u003c2. Hence the later substitution log|N|\u003c=qkm log(1+q/a) is not justified for the constructed net. The proof needs an additional trivial case for large eta (where the theorem follows from 0\u003c=BLP\u003c=1 and the pointwise lower bound) or an explicitly proved valid cardinality bound and corresponding adjustment of D."
      }
    ],
    "gaps": []
  },
  "repair_hints": "First handle eta>=1 separately: for any positive D (in particular the displayed D), the lower bound proved in the draft and 0\u003c=BLP\u003c=1 give 0\u003c=E BLP(Phi_Pi)-BLP(Phi)\u003c=1\u003c=eta. Then assume eta\u003c1, so a=eta/(kq)\u003c1; for x=q/a>q the displayed rounding grid has size at most binom(ceil(x)+q-1,q-1)^N \u003c= (x+2)^{(q-1)N} \u003c= (x+1)^{qN}=(1+q/a)^{qN} (with q=1 immediate), validating the used estimate. Alternatively, replace the unjustified net-size inequality by a uniformly valid one such as a bound with 2q/a inside the logarithm and increase D accordingly.",
  "run_id": "redacted-run",
  "stage": "verification"
}
<!-- hyra:end-body -->
