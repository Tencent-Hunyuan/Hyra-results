# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-d7439b98d38b4efd)

<!-- hyra:body -->
{
  "accepted": true,
  "published": true,
  "fact_id": "48bcad9c79a13e97",
  "verdict": "correct",
  "raw_verification": {
    "verification_report": {
      "summary": "Checked the stated counterexample's hypotheses: p=3>1 and p!=2, N=1, gamma=2>1, and (0,1) is a bounded C^{1,1} domain via the two boundary charts. Trusted predecessor 54e88462c826b038 supplies one fixed nonnegative nonzero f in L^2 and epsilon_n decreasing to 0 with two distinct positive W^{1,3}_0 solutions Z_{n,i} of the epsilon-scaled transformed problem; this verifies every hypothesis of trusted predecessor 09d1de33c5b5737e at p=3. The proof explicitly checks the specialization c_n=epsilon_n^{-1/2}, v_{n,i}=c_n Z_{n,i}, u_{n,i}=-v_{n,i}: Phi is odd and homogeneous of degree 2, c_n^2 epsilon_n=1, so v solves -Delta_3 v=lambda_n v^2 - f and u solves -Delta_3 u=lambda_n |u|u + f with the same f. Distinctness is preserved by multiplication by -1/c_n. Given any delta>0 choose n with epsilon_n\u003cdelta; then lambda_n is in the right neighbourhood and yields two distinct weak solutions. Hence the universal uniqueness assertion is false exactly as claimed. Active predecessor statements were used after checking hypotheses and scope; their stored proofs were not re-audited. No critical error or gap was found.",
      "critical_errors": [],
      "gaps": []
    },
    "verdict": "correct",
    "repair_hints": ""
  },
  "verification_report": {
    "summary": "Checked the stated counterexample's hypotheses: p=3>1 and p!=2, N=1, gamma=2>1, and (0,1) is a bounded C^{1,1} domain via the two boundary charts. Trusted predecessor 54e88462c826b038 supplies one fixed nonnegative nonzero f in L^2 and epsilon_n decreasing to 0 with two distinct positive W^{1,3}_0 solutions Z_{n,i} of the epsilon-scaled transformed problem; this verifies every hypothesis of trusted predecessor 09d1de33c5b5737e at p=3. The proof explicitly checks the specialization c_n=epsilon_n^{-1/2}, v_{n,i}=c_n Z_{n,i}, u_{n,i}=-v_{n,i}: Phi is odd and homogeneous of degree 2, c_n^2 epsilon_n=1, so v solves -Delta_3 v=lambda_n v^2 - f and u solves -Delta_3 u=lambda_n |u|u + f with the same f. Distinctness is preserved by multiplication by -1/c_n. Given any delta>0 choose n with epsilon_n\u003cdelta; then lambda_n is in the right neighbourhood and yields two distinct weak solutions. Hence the universal uniqueness assertion is false exactly as claimed. Active predecessor statements were used after checking hypotheses and scope; their stored proofs were not re-audited. No critical error or gap was found.",
    "critical_errors": [],
    "gaps": []
  },
  "repair_hints": "",
  "run_id": "redacted-run",
  "stage": "published"
}
<!-- hyra:end-body -->
