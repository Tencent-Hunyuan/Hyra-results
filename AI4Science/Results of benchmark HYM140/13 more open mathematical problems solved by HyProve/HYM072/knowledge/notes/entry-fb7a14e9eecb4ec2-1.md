# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-fb7a14e9eecb4ec2)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "The spectral pinning argument and the algebraic compressions were checked. The predecessor F096 specializes as claimed, and the approximation inequalities are sound. However, the asserted resource bound is false for the explicit choices: exact rational tolerances make t_X and the pin multiplicities depend exponentially on the binary encoding length of epsilon. Therefore the candidate does not prove the stated constructive resource conclusion.",
      "critical_errors": [
        {
          "location": "Resource-bound paragraph: choices of t_X and M ('Choose a positive rational t_X ... if theta\u003c=nu/2 take t_X=2/nu'; 'Clearing the denominators ...')",
          "issue": "The claimed polynomial bound is not valid for the construction described. Take odd L, theta=0, rho=0, and epsilon=(2^L-1)/2^L. Then 1/epsilon\u003c2 and the bit lengths of theta and rho are constant, while nu=epsilon/100 is reduced with numerator and denominator of order 2^L. The proof sets t_X=2/nu=200*2^L/(2^L-1)=a/b with gcd(a,b)=1. For any admissible M, write m_A=2Mt in Z. The second integrality condition gives N=4M(t^2-1-3t/2)=m_A(2t-3-2/t)=m_A((2a^2-3ab-2b^2)/(ab)). Here gcd(2a^2-3ab-2b^2,ab)=2, so the reduced denominator is ab/2=Theta(2^(2L)). Hence m_A must be a multiple of ab/2, and F096 introduces at least m_A fresh A-mediators and one edge per such mediator for this pin. The constructed graph therefore has qubit and edge number exponential in the input bit length L, while 1/epsilon remains bounded. This contradicts the proof's assertion that clearing denominators costs only a polynomial in 1/nu and L_in, and fails the stated polynomial bound in 1/epsilon and the bit lengths of theta and rho."
        },
        {
          "location": "Final paragraph: 'Let L_in be the total binary bit length of theta,rho,epsilon' and the final resource sentence",
          "issue": "The proof only argues a bound involving L_in, including the binary bit length of epsilon, whereas the statement permits a polynomial in 1/epsilon and the binary bit lengths of theta and rho only. The quantity L_epsilon is not controlled by 1/epsilon for rational inputs (for example epsilon=(2^L-1)/2^L has 1/epsilon\u003c2 and L_epsilon=Theta(L)). Thus this step does not establish the stated resource normalization, independently of the preceding concrete failure."
        }
      ],
      "gaps": []
    },
    "verdict": "wrong",
    "repair_hints": "Repair the constructive resource analysis. Avoid choosing t_X=2/nu or nu/2 (and interval endpoints involving the exact rational nu); choose an internal tolerance and pin parameters from a dyadic grid whose output bit length is O(log(1/nu)), using only comparisons against the input rationals. Then redo the denominator-clearing and F096 size/bit-length estimates, including the actual divisibility constraints. Also reconcile the final bound with the statement: either include the input bit length of epsilon if the statement is changed, or give a construction whose running time and output bit lengths meet the stated bound without L_epsilon."
  },
  "verification_report": {
    "summary": "The spectral pinning argument and the algebraic compressions were checked. The predecessor F096 specializes as claimed, and the approximation inequalities are sound. However, the asserted resource bound is false for the explicit choices: exact rational tolerances make t_X and the pin multiplicities depend exponentially on the binary encoding length of epsilon. Therefore the candidate does not prove the stated constructive resource conclusion.",
    "critical_errors": [
      {
        "location": "Resource-bound paragraph: choices of t_X and M ('Choose a positive rational t_X ... if theta\u003c=nu/2 take t_X=2/nu'; 'Clearing the denominators ...')",
        "issue": "The claimed polynomial bound is not valid for the construction described. Take odd L, theta=0, rho=0, and epsilon=(2^L-1)/2^L. Then 1/epsilon\u003c2 and the bit lengths of theta and rho are constant, while nu=epsilon/100 is reduced with numerator and denominator of order 2^L. The proof sets t_X=2/nu=200*2^L/(2^L-1)=a/b with gcd(a,b)=1. For any admissible M, write m_A=2Mt in Z. The second integrality condition gives N=4M(t^2-1-3t/2)=m_A(2t-3-2/t)=m_A((2a^2-3ab-2b^2)/(ab)). Here gcd(2a^2-3ab-2b^2,ab)=2, so the reduced denominator is ab/2=Theta(2^(2L)). Hence m_A must be a multiple of ab/2, and F096 introduces at least m_A fresh A-mediators and one edge per such mediator for this pin. The constructed graph therefore has qubit and edge number exponential in the input bit length L, while 1/epsilon remains bounded. This contradicts the proof's assertion that clearing denominators costs only a polynomial in 1/nu and L_in, and fails the stated polynomial bound in 1/epsilon and the bit lengths of theta and rho."
      },
      {
        "location": "Final paragraph: 'Let L_in be the total binary bit length of theta,rho,epsilon' and the final resource sentence",
        "issue": "The proof only argues a bound involving L_in, including the binary bit length of epsilon, whereas the statement permits a polynomial in 1/epsilon and the binary bit lengths of theta and rho only. The quantity L_epsilon is not controlled by 1/epsilon for rational inputs (for example epsilon=(2^L-1)/2^L has 1/epsilon\u003c2 and L_epsilon=Theta(L)). Thus this step does not establish the stated resource normalization, independently of the preceding concrete failure."
      }
    ],
    "gaps": []
  },
  "repair_hints": "Repair the constructive resource analysis. Avoid choosing t_X=2/nu or nu/2 (and interval endpoints involving the exact rational nu); choose an internal tolerance and pin parameters from a dyadic grid whose output bit length is O(log(1/nu)), using only comparisons against the input rationals. Then redo the denominator-clearing and F096 size/bit-length estimates, including the actual divisibility constraints. Also reconcile the final bound with the statement: either include the input bit length of epsilon if the statement is changed, or give a construction whose running time and output bit lengths meet the stated bound without L_epsilon.",
  "run_id": "redacted-run",
  "stage": "verification"
}
<!-- hyra:end-body -->
