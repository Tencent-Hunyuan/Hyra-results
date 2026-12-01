# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-dae0e7fce0da496d)

<!-- hyra:body -->
{
  "accepted": true,
  "published": true,
  "fact_id": "c7857112cf11ece7",
  "verdict": "correct",
  "raw_verification": {
    "verification_report": {
      "summary": "The candidate statement is self-contained and matches the definitions in the service-supplied trusted predecessor statements. After fixing c in (0,1), predecessor 61f7a108a8740de2 applies to the same class and the same d_n(c), giving A_c>0 and N_low(c) such that for every n>=N_low(c) there is a witness measure for which every admissible symmetric convex Borel set has score strictly above A_c n^2. The class of admissible sets is nonempty, since the whole space is admissible; therefore the inner infimum for that witness is at least A_c n^2, and the outer supremum gives the lower bound. Predecessor 867a4b65bd584074 applies to the same class and the same d_n(c). Its alpha(c)=log((1+c)/(2c)) is positive for c in (0,1), so the displayed B_c is finite and positive; for n>=N_up(c) it equivalently supplies, for every measure, an admissible set with score at most B_c n^2, hence every inner infimum and then the outer supremum are at most B_c n^2. Taking N_c=max(N_low(c),N_up(c)) gives the claimed two-sided estimate, with constants depending only on c. No external result or computation is needed, and no hard prohibition is triggered.",
      "critical_errors": [],
      "gaps": []
    },
    "verdict": "correct",
    "repair_hints": ""
  },
  "verification_report": {
    "summary": "The candidate statement is self-contained and matches the definitions in the service-supplied trusted predecessor statements. After fixing c in (0,1), predecessor 61f7a108a8740de2 applies to the same class and the same d_n(c), giving A_c>0 and N_low(c) such that for every n>=N_low(c) there is a witness measure for which every admissible symmetric convex Borel set has score strictly above A_c n^2. The class of admissible sets is nonempty, since the whole space is admissible; therefore the inner infimum for that witness is at least A_c n^2, and the outer supremum gives the lower bound. Predecessor 867a4b65bd584074 applies to the same class and the same d_n(c). Its alpha(c)=log((1+c)/(2c)) is positive for c in (0,1), so the displayed B_c is finite and positive; for n>=N_up(c) it equivalently supplies, for every measure, an admissible set with score at most B_c n^2, hence every inner infimum and then the outer supremum are at most B_c n^2. Taking N_c=max(N_low(c),N_up(c)) gives the claimed two-sided estimate, with constants depending only on c. No external result or computation is needed, and no hard prohibition is triggered.",
    "critical_errors": [],
    "gaps": []
  },
  "repair_hints": "",
  "run_id": "redacted-run",
  "stage": "published"
}
<!-- hyra:end-body -->
