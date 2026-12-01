# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-2f86ce88ca0d487f)

<!-- hyra:body -->
{
  "accepted": true,
  "published": true,
  "fact_id": "f0060b4a7cb4398e",
  "verdict": "correct",
  "raw_verification": {
    "verification_report": {
      "summary": "The proof is valid. The active predecessor F086 (fact_id 361653de32300742) uses the same definition of P_n^\\infty and proves that for every c' in [c0,1) and every integer m>=1000 there is an admissible measure mu_m such that every symmetric convex Borel B with mu_m(B)>=c' satisfies sup_B ||grad V_mu_m||_2 > m^2/2000. Here a=1/2000 and c=c0, so predecessor applicability is immediate once an integer n>1000 is chosen. For arbitrary K>0 and N>0, the Archimedean choice n>max{1000,N,K^2/a^2} gives n>=N, n>=1000, and a^2 n>K^2. Applying F086 at this n and c gives mu=mu_n in P_n^\\infty and sup_A ||grad V_mu||_2 > a n^2 for every symmetric convex Borel A with mu(A)>=c. Since a n^2 and K n^{3/2} are positive, a^2 n>K^2 implies a^2 n^4>K^2 n^3 and hence a n^2>K n^{3/2}. Chaining the strict inequalities proves the required bound for this n and mu; K and N were arbitrary.",
      "critical_errors": [],
      "gaps": []
    },
    "verdict": "correct",
    "repair_hints": ""
  },
  "verification_report": {
    "summary": "The proof is valid. The active predecessor F086 (fact_id 361653de32300742) uses the same definition of P_n^\\infty and proves that for every c' in [c0,1) and every integer m>=1000 there is an admissible measure mu_m such that every symmetric convex Borel B with mu_m(B)>=c' satisfies sup_B ||grad V_mu_m||_2 > m^2/2000. Here a=1/2000 and c=c0, so predecessor applicability is immediate once an integer n>1000 is chosen. For arbitrary K>0 and N>0, the Archimedean choice n>max{1000,N,K^2/a^2} gives n>=N, n>=1000, and a^2 n>K^2. Applying F086 at this n and c gives mu=mu_n in P_n^\\infty and sup_A ||grad V_mu||_2 > a n^2 for every symmetric convex Borel A with mu(A)>=c. Since a n^2 and K n^{3/2} are positive, a^2 n>K^2 implies a^2 n^4>K^2 n^3 and hence a n^2>K n^{3/2}. Chaining the strict inequalities proves the required bound for this n and mu; K and N were arbitrary.",
    "critical_errors": [],
    "gaps": []
  },
  "repair_hints": "",
  "run_id": "redacted-run",
  "stage": "published"
}
<!-- hyra:end-body -->
