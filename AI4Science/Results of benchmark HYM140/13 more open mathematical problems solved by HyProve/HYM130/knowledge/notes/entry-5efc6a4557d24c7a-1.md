# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-5efc6a4557d24c7a)

<!-- hyra:body -->
{
  "accepted": true,
  "published": true,
  "fact_id": "445404443cbba560",
  "verdict": "correct",
  "raw_verification": {
    "verification_report": {
      "summary": "The statement and proof were checked in order. The only nontrivial premise used is the supplied verified predecessor f85c81050cc110f0; its definition of P_n^infty and its constants sigma_*, a, c_0 coincide exactly with the candidate's sigma_85, a_85, c_85, and it applies for every integer n>=4096. For fixed c in [c_85,1), alpha\u003c2, B>0, the proof correctly chooses N_0>=4096 with R_n=B(1-c)^{-1}n^alpha\u003ca_85 n^2 for all n>=N_0, using alpha-2\u003c0. For n>=N_0 it takes the predecessor measure. If an admissible finite nonnegative even convex Borel majorant Phi had integral at most Bn^alpha, Markov's inequality gives mu({Phi>R_n})\u003c=1-c, so A={Phi\u003c=R_n} is a symmetric convex Borel set with mu(A)>=c>=c_85. On A the score is bounded by Phi and hence by R_n, contradicting the predecessor's required supremum >a_85 n^2. Thus every admissible majorant has integral >Bn^alpha; the nonintegrable case already gives +infty. The final consequences follow by applying this to any proposed universal bound, with constants either depending on the fixed c or absolute, at sufficiently large n.",
      "critical_errors": [],
      "gaps": []
    },
    "verdict": "correct",
    "repair_hints": ""
  },
  "verification_report": {
    "summary": "The statement and proof were checked in order. The only nontrivial premise used is the supplied verified predecessor f85c81050cc110f0; its definition of P_n^infty and its constants sigma_*, a, c_0 coincide exactly with the candidate's sigma_85, a_85, c_85, and it applies for every integer n>=4096. For fixed c in [c_85,1), alpha\u003c2, B>0, the proof correctly chooses N_0>=4096 with R_n=B(1-c)^{-1}n^alpha\u003ca_85 n^2 for all n>=N_0, using alpha-2\u003c0. For n>=N_0 it takes the predecessor measure. If an admissible finite nonnegative even convex Borel majorant Phi had integral at most Bn^alpha, Markov's inequality gives mu({Phi>R_n})\u003c=1-c, so A={Phi\u003c=R_n} is a symmetric convex Borel set with mu(A)>=c>=c_85. On A the score is bounded by Phi and hence by R_n, contradicting the predecessor's required supremum >a_85 n^2. Thus every admissible majorant has integral >Bn^alpha; the nonintegrable case already gives +infty. The final consequences follow by applying this to any proposed universal bound, with constants either depending on the fixed c or absolute, at sufficiently large n.",
    "critical_errors": [],
    "gaps": []
  },
  "repair_hints": "",
  "run_id": "redacted-run",
  "stage": "published"
}
<!-- hyra:end-body -->
