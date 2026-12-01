# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-7a16074abaf44fc9)

<!-- hyra:body -->
{
  "accepted": true,
  "published": true,
  "fact_id": "834a6de14eb0ab53",
  "verdict": "correct",
  "raw_verification": {
    "verification_report": {
      "summary": "The proof was checked in written order. The empty-family case is vacuous for legal Gamma-instances; the q=1 and k=1 branches match the stated active facts 60e9db49d9e16244 and 9fdb88e17a954833, including n, m, alphabet, arity, space, and knowledge restrictions. In the main branch q,k>=2 and Gamma nonempty, F002 is applicable with the chosen D; each split-regularized realization has mD>=1 labeled occurrences, ordered distinct coordinates, and maximum degree exactly D, so F013 applies. The type spaces used by F013 and F014 agree: F014's occurrence balls preserve edge elements, ordered ports, colors, and multiplicities, exactly the restriction of F013's radius-r type space to Gamma. F014 therefore gives a fixed kernel Q from the same full exploration laws estimated under H_E to the regularized neighborhood law. The rational rounding is valid row by row, including nonnegativity of the final coordinate, and yields L1 row error at most kappa=a/2; with F014's TV bound a/4 this gives L1 error at most a. F013 averaged over the regularization and F002 give the deterministic target T within 3a of BLP, and H_E with delta=a gives the terminal statistic within another a with probability at least 2/3. The algorithm invokes the hypothesized streaming algorithm directly and hardwires only fixed finite data, so the O(log n) bound is preserved. No external reference or computation is needed beyond active facts and the hypothesis, and no predecessor defect was found.",
      "critical_errors": [],
      "gaps": []
    },
    "verdict": "correct",
    "repair_hints": ""
  },
  "verification_report": {
    "summary": "The proof was checked in written order. The empty-family case is vacuous for legal Gamma-instances; the q=1 and k=1 branches match the stated active facts 60e9db49d9e16244 and 9fdb88e17a954833, including n, m, alphabet, arity, space, and knowledge restrictions. In the main branch q,k>=2 and Gamma nonempty, F002 is applicable with the chosen D; each split-regularized realization has mD>=1 labeled occurrences, ordered distinct coordinates, and maximum degree exactly D, so F013 applies. The type spaces used by F013 and F014 agree: F014's occurrence balls preserve edge elements, ordered ports, colors, and multiplicities, exactly the restriction of F013's radius-r type space to Gamma. F014 therefore gives a fixed kernel Q from the same full exploration laws estimated under H_E to the regularized neighborhood law. The rational rounding is valid row by row, including nonnegativity of the final coordinate, and yields L1 row error at most kappa=a/2; with F014's TV bound a/4 this gives L1 error at most a. F013 averaged over the regularization and F002 give the deterministic target T within 3a of BLP, and H_E with delta=a gives the terminal statistic within another a with probability at least 2/3. The algorithm invokes the hypothesized streaming algorithm directly and hardwires only fixed finite data, so the O(log n) bound is preserved. No external reference or computation is needed beyond active facts and the hypothesis, and no predecessor defect was found.",
    "critical_errors": [],
    "gaps": []
  },
  "repair_hints": "",
  "run_id": "redacted-run",
  "stage": "published"
}
<!-- hyra:end-body -->
