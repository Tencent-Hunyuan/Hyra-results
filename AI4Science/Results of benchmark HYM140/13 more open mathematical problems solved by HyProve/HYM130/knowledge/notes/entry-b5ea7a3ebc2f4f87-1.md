# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-b5ea7a3ebc2f4f87)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "I read the proof in order and checked the hypotheses of the two cited facts. F021 and F016 apply to the stated mu, and the final Markov/F016 algebra would be valid if the ridge and tail inputs had been established. As written, however, the proof uses an unnormalized potential as a probability density, gives a reversed convexity domination in the induction proof of its Prékopa-Leindler lemma, and miscomputes the key one-dimensional integrand. These defects invalidate the log-concavity and ridge-majorant steps, so the candidate is not established by this proof.",
      "critical_errors": [
        {
          "location": "Paragraph 'A consequence is log-concavity of linear marginals', especially m(t)=integral over e^perp of e^{-W(te+y)}dy and the sentence 'the density of T=|L| is rho(t)=2m(t)'.",
          "issue": "The proof has only V_mu=W+C from the hypothesis, so mu has density e^{-C}e^{-W} dx, not generally e^{-W} dx. Thus rho=2m, Q(t)=P(T>t)=integral_t^infinity rho, Q(0)=1, and the later probability comparisons at threshold 1/2 are false unless the additive constant happens to be zero. The construction of Lambda_s and estimates (1)-(2) therefore are not made for the actual probability law. A factor Z^{-1}, with Z=integral e^{-W}, is missing (or one must use e^{-V_mu} throughout)."
        },
        {
          "location": "One-dimensional PL proof: line 'Writing a=f(alpha), b=g(beta), z=A_0b/(A_1a), the last integrand equals ...'.",
          "issue": "With this definition of z, the displayed equality is false. The integrand equals A_0^λ A_1^{1-λ}(λ z^{1-λ}+(1-λ)z^{-λ}), not A_0^λ A_1^{1-λ}(λ z^{-(1-λ)}+(1-λ)z^λ). The displayed expression would correspond to the reciprocal choice z=A_1a/(A_0b). Hence the written derivation of the dimension-one integration lemma is invalid."
        },
        {
          "location": "Finite-dimensional PL induction: paragraph 'Finiteness and continuity follow together ... hence e^{-a_i(y,t)} \u003c= min{...}', and the same assertion for c_0.",
          "issue": "The inequality direction is reversed. Convexity gives a_i(y,t) \u003c= max{a_i(y,t_-),a_i(y,t_+)}, hence e^{-a_i(y,t)} >= min{e^{-a_i(y,t_-)},e^{-a_i(y,t_+)}}, which is a lower bound and gives no integrable majorant. Thus all-slice finiteness and dominated-convergence continuity are not proved, so the induction and subsequent continuity/log-concavity of m and Q remain unsupported."
        }
      ],
      "gaps": []
    },
    "verdict": "wrong",
    "repair_hints": "Normalize the marginal before defining rho and Q: use Z^{-1}integral e^{-W} over slices, equivalently use the actual density e^{-V_mu}. Then reprove or correctly cite the one-dimensional PL calculation: either set z=A_1a/(A_0b) for the displayed minimization or use the correct exponents for z=A_0b/(A_1a). Finally replace the reversed convexity bound by a valid proof that every slice integral is finite and continuous (or provide a specifically checked external Prékopa-Leindler citation), and redo all tail and ridge estimates with the normalized Q."
  },
  "verification_report": {
    "summary": "I read the proof in order and checked the hypotheses of the two cited facts. F021 and F016 apply to the stated mu, and the final Markov/F016 algebra would be valid if the ridge and tail inputs had been established. As written, however, the proof uses an unnormalized potential as a probability density, gives a reversed convexity domination in the induction proof of its Prékopa-Leindler lemma, and miscomputes the key one-dimensional integrand. These defects invalidate the log-concavity and ridge-majorant steps, so the candidate is not established by this proof.",
    "critical_errors": [
      {
        "location": "Paragraph 'A consequence is log-concavity of linear marginals', especially m(t)=integral over e^perp of e^{-W(te+y)}dy and the sentence 'the density of T=|L| is rho(t)=2m(t)'.",
        "issue": "The proof has only V_mu=W+C from the hypothesis, so mu has density e^{-C}e^{-W} dx, not generally e^{-W} dx. Thus rho=2m, Q(t)=P(T>t)=integral_t^infinity rho, Q(0)=1, and the later probability comparisons at threshold 1/2 are false unless the additive constant happens to be zero. The construction of Lambda_s and estimates (1)-(2) therefore are not made for the actual probability law. A factor Z^{-1}, with Z=integral e^{-W}, is missing (or one must use e^{-V_mu} throughout)."
      },
      {
        "location": "One-dimensional PL proof: line 'Writing a=f(alpha), b=g(beta), z=A_0b/(A_1a), the last integrand equals ...'.",
        "issue": "With this definition of z, the displayed equality is false. The integrand equals A_0^λ A_1^{1-λ}(λ z^{1-λ}+(1-λ)z^{-λ}), not A_0^λ A_1^{1-λ}(λ z^{-(1-λ)}+(1-λ)z^λ). The displayed expression would correspond to the reciprocal choice z=A_1a/(A_0b). Hence the written derivation of the dimension-one integration lemma is invalid."
      },
      {
        "location": "Finite-dimensional PL induction: paragraph 'Finiteness and continuity follow together ... hence e^{-a_i(y,t)} \u003c= min{...}', and the same assertion for c_0.",
        "issue": "The inequality direction is reversed. Convexity gives a_i(y,t) \u003c= max{a_i(y,t_-),a_i(y,t_+)}, hence e^{-a_i(y,t)} >= min{e^{-a_i(y,t_-)},e^{-a_i(y,t_+)}}, which is a lower bound and gives no integrable majorant. Thus all-slice finiteness and dominated-convergence continuity are not proved, so the induction and subsequent continuity/log-concavity of m and Q remain unsupported."
      }
    ],
    "gaps": []
  },
  "repair_hints": "Normalize the marginal before defining rho and Q: use Z^{-1}integral e^{-W} over slices, equivalently use the actual density e^{-V_mu}. Then reprove or correctly cite the one-dimensional PL calculation: either set z=A_1a/(A_0b) for the displayed minimization or use the correct exponents for z=A_0b/(A_1a). Finally replace the reversed convexity bound by a valid proof that every slice integral is finite and continuous (or provide a specifically checked external Prékopa-Leindler citation), and redo all tail and ridge estimates with the normalized Q.",
  "run_id": "redacted-run",
  "stage": "verification"
}
<!-- hyra:end-body -->
