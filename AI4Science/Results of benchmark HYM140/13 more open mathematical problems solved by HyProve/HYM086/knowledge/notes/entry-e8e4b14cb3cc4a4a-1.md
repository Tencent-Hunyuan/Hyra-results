# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-e8e4b14cb3cc4a4a)

<!-- hyra:body -->
{
  "accepted": true,
  "published": true,
  "fact_id": "c3f275b447473521",
  "verdict": "correct",
  "raw_verification": {
    "verification_report": {
      "summary": "The proof's contradiction setup is valid: if the threshold assertion failed, choosing delta=1/n gives lambda_n>lambda_1, lambda_n->lambda_1 and positive weak solutions with uniformly bounded L^p norms. The current assumptions satisfy every hypothesis of trusted fact 163f1b9a6bb479fa, so its conclusion provides a nonzero nonnegative strong limit v with the limit equation, integral f v = 0, and equality in the Rayleigh quotient. That equality and v not identically zero make v a first Dirichlet p-Laplacian extremal. Trusted fact f4a5d1f9cbb1d679 applies because Omega is nonempty, bounded, connected and open, and yields that v has one sign and is strictly signed a.e.; combined with v>=0, this gives v>0 a.e. The measure argument then contradicts integral f v = 0: f is nonnegative and nonzero, {f>0} has positive measure, positivity of v gives a countable exhaustion of {f>0} up to a null set by sets {f>=1/k and v>=1/j}, hence one such set E has positive measure, and f v >= 1/(kj)>0 on E. Therefore no bounded subsequence can occur as lambda_n approaches lambda_1 from above, so for each M the required delta exists. The sequential formulation follows: for any sequence lambda_n>lambda_1 with lambda_n->lambda_1, once lambda_n lies in that delta-interval every chosen solution has norm >M, while a failure of divergence would provide the bounded subsequence contradicted above.",
      "critical_errors": [],
      "gaps": []
    },
    "verdict": "correct",
    "repair_hints": ""
  },
  "verification_report": {
    "summary": "The proof's contradiction setup is valid: if the threshold assertion failed, choosing delta=1/n gives lambda_n>lambda_1, lambda_n->lambda_1 and positive weak solutions with uniformly bounded L^p norms. The current assumptions satisfy every hypothesis of trusted fact 163f1b9a6bb479fa, so its conclusion provides a nonzero nonnegative strong limit v with the limit equation, integral f v = 0, and equality in the Rayleigh quotient. That equality and v not identically zero make v a first Dirichlet p-Laplacian extremal. Trusted fact f4a5d1f9cbb1d679 applies because Omega is nonempty, bounded, connected and open, and yields that v has one sign and is strictly signed a.e.; combined with v>=0, this gives v>0 a.e. The measure argument then contradicts integral f v = 0: f is nonnegative and nonzero, {f>0} has positive measure, positivity of v gives a countable exhaustion of {f>0} up to a null set by sets {f>=1/k and v>=1/j}, hence one such set E has positive measure, and f v >= 1/(kj)>0 on E. Therefore no bounded subsequence can occur as lambda_n approaches lambda_1 from above, so for each M the required delta exists. The sequential formulation follows: for any sequence lambda_n>lambda_1 with lambda_n->lambda_1, once lambda_n lies in that delta-interval every chosen solution has norm >M, while a failure of divergence would provide the bounded subsequence contradicted above.",
    "critical_errors": [],
    "gaps": []
  },
  "repair_hints": "",
  "run_id": "redacted-run",
  "stage": "published"
}
<!-- hyra:end-body -->
