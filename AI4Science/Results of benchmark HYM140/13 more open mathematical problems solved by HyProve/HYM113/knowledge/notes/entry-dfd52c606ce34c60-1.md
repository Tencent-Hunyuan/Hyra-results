# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-dfd52c606ce34c60)

<!-- hyra:body -->
{
  "accepted": true,
  "published": true,
  "fact_id": "49f8c6abe8909c7d",
  "verdict": "correct",
  "raw_verification": {
    "verification_report": {
      "summary": "The proof establishes the asserted nonadaptive query algorithm. Orthogonality gives the inverse formula and Parseval stated at the start. In the sampling branch, with r=x-u, each block mean is an unbiased estimator of r(f) for f in S, and orthogonality gives second moment at most ||r||_2^2/n \u003c= M^2/n; when M=0 this already gives equality almost surely, so the displayed Chebyshev step is harmless with that trivial case separated. For M>0, theta=alpha M/sqrt(2) and n>=8/alpha^2 give block failure probability at most 1/4. The displayed Hoeffding binomial-tail bound is applicable to the independent block failures; the chosen odd R satisfies R>=8 ln(2|S|/delta), so exp(-R/8)\u003c=delta/(2|S|), and the union bound gives a coordinatewise majority event of probability at least 1-delta/2. Since R is odd, separate real and imaginary medians lie in the corresponding coordinate intervals, giving |r(f)-tilde r(f)|\u003c=alpha M on S. The support condition and the disjoint-coordinate error decomposition then give both required norm bounds. The full-query branch is exact, the empty-S branch is exact, all query locations are chosen before answers are read, and the exact-operation work bound follows from O(q|S|log N+|S|R log R), with N\u003c=q in the full branch. No mathematical dependency or application mismatch remains.",
      "critical_errors": [],
      "gaps": []
    },
    "verdict": "correct",
    "repair_hints": ""
  },
  "verification_report": {
    "summary": "The proof establishes the asserted nonadaptive query algorithm. Orthogonality gives the inverse formula and Parseval stated at the start. In the sampling branch, with r=x-u, each block mean is an unbiased estimator of r(f) for f in S, and orthogonality gives second moment at most ||r||_2^2/n \u003c= M^2/n; when M=0 this already gives equality almost surely, so the displayed Chebyshev step is harmless with that trivial case separated. For M>0, theta=alpha M/sqrt(2) and n>=8/alpha^2 give block failure probability at most 1/4. The displayed Hoeffding binomial-tail bound is applicable to the independent block failures; the chosen odd R satisfies R>=8 ln(2|S|/delta), so exp(-R/8)\u003c=delta/(2|S|), and the union bound gives a coordinatewise majority event of probability at least 1-delta/2. Since R is odd, separate real and imaginary medians lie in the corresponding coordinate intervals, giving |r(f)-tilde r(f)|\u003c=alpha M on S. The support condition and the disjoint-coordinate error decomposition then give both required norm bounds. The full-query branch is exact, the empty-S branch is exact, all query locations are chosen before answers are read, and the exact-operation work bound follows from O(q|S|log N+|S|R log R), with N\u003c=q in the full branch. No mathematical dependency or application mismatch remains.",
    "critical_errors": [],
    "gaps": []
  },
  "repair_hints": "",
  "run_id": "redacted-run",
  "stage": "published"
}
<!-- hyra:end-body -->
