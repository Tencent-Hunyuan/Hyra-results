# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-d3a8b80db4e04af8)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "I checked the algebraic reduction to unordered multiplicities, the normalization K=G/M, the coefficient-cone fit with Bravyi--Gosset (arXiv:1612.05602, Theorem 1/Lemma 1: Hamiltonians of the form sum (-b_ij X_iX_j + c_ij Y_iY_j)+sum d_i(I+Z_i), with |c_ij|\u003c=b_ij and normalized coefficients), the free-energy estimates, and the perturbation from rational to polynomial-time approximable real coefficients. Those mathematical components are applicable and the indicated numerical error budgets are otherwise consistent. The proof nevertheless fails to establish a genuine worst-case polynomial-time bit-model randomized algorithm: its conversion of the Jerrum--Sinclair Markov chain to fair random bits is incorrect. It also omits the allowed no-edge/isolated-qubit case from its claimed all-two-qubit-gate construction.",
      "critical_errors": [
        {
          "location": "Paragraph beginning 'For rational \\(\\Gamma\\), the Jerrum--Sinclair matching algorithm used in the Bravyi--Gosset appendix is a genuine bit-model randomized algorithm.'",
          "issue": "The proof asserts that each Bernoulli acceptance with an input-dependent rational probability can be simulated exactly with polynomially many fair random bits. This is false in the standard bit model: any algorithm halting after at most k fair coin flips has outcome probabilities with denominator a power of two, so even probability 1/3 cannot be sampled exactly with any finite worst-case bound. Rejection sampling gives only expected polynomial time. Consequently the claimed running time polynomial in N and 1/eta, and hence the promise-BPP/quantitative estimator conclusion, has not been established."
        }
      ],
      "gaps": [
        {
          "location": "Definition of \\(M\\) and the paragraph 'For this \\(K\\), Bravyi--Gosset's constructive proof uses only two-qubit gates ... No one-qubit \\(f\\)-gate ...'.",
          "issue": "The promised input families allow n=1, empty edge/list instances, and also the parameter A=B=0; in general they allow qubits touched by no nonzero pair term. For empty support the inner maxima in the definition of M are not defined as written, and a graph built only from gates for nonzero two-qubit terms does not account for the trace factor 2 on isolated qubits. The BG theorem itself can cover this by identity padding or by an explicit tensor-factor treatment, but the candidate specifically excludes one-qubit gates and does not supply the required alternative construction or direct trivial-case handling."
        }
      ]
    },
    "verdict": "wrong",
    "repair_hints": "Replace the exact fair-bit simulation claim with a genuine bit-model simulation: approximate every input-dependent rational transition probability by a dyadic rational of precision 2^{-L} (or truncate an expected-time rejection sampler), choose L so the total-variation error over the polynomial number of Markov-chain steps is below a small constant, and amplify the ideal Bravyi--Gosset/Jerrum--Sinclair scheme first so the final success remains at least 3/4. Track bit growth and give a worst-case polynomial-time bound. Also handle empty/no-interaction and isolated-qubit cases explicitly, e.g. by outputting lambda_min(G)=0 when G=0, factoring out isolated tensor factors, or inserting identity f_i(1) gates with rational weight 1."
  },
  "verification_report": {
    "summary": "I checked the algebraic reduction to unordered multiplicities, the normalization K=G/M, the coefficient-cone fit with Bravyi--Gosset (arXiv:1612.05602, Theorem 1/Lemma 1: Hamiltonians of the form sum (-b_ij X_iX_j + c_ij Y_iY_j)+sum d_i(I+Z_i), with |c_ij|\u003c=b_ij and normalized coefficients), the free-energy estimates, and the perturbation from rational to polynomial-time approximable real coefficients. Those mathematical components are applicable and the indicated numerical error budgets are otherwise consistent. The proof nevertheless fails to establish a genuine worst-case polynomial-time bit-model randomized algorithm: its conversion of the Jerrum--Sinclair Markov chain to fair random bits is incorrect. It also omits the allowed no-edge/isolated-qubit case from its claimed all-two-qubit-gate construction.",
    "critical_errors": [
      {
        "location": "Paragraph beginning 'For rational \\(\\Gamma\\), the Jerrum--Sinclair matching algorithm used in the Bravyi--Gosset appendix is a genuine bit-model randomized algorithm.'",
        "issue": "The proof asserts that each Bernoulli acceptance with an input-dependent rational probability can be simulated exactly with polynomially many fair random bits. This is false in the standard bit model: any algorithm halting after at most k fair coin flips has outcome probabilities with denominator a power of two, so even probability 1/3 cannot be sampled exactly with any finite worst-case bound. Rejection sampling gives only expected polynomial time. Consequently the claimed running time polynomial in N and 1/eta, and hence the promise-BPP/quantitative estimator conclusion, has not been established."
      }
    ],
    "gaps": [
      {
        "location": "Definition of \\(M\\) and the paragraph 'For this \\(K\\), Bravyi--Gosset's constructive proof uses only two-qubit gates ... No one-qubit \\(f\\)-gate ...'.",
        "issue": "The promised input families allow n=1, empty edge/list instances, and also the parameter A=B=0; in general they allow qubits touched by no nonzero pair term. For empty support the inner maxima in the definition of M are not defined as written, and a graph built only from gates for nonzero two-qubit terms does not account for the trace factor 2 on isolated qubits. The BG theorem itself can cover this by identity padding or by an explicit tensor-factor treatment, but the candidate specifically excludes one-qubit gates and does not supply the required alternative construction or direct trivial-case handling."
      }
    ]
  },
  "repair_hints": "Replace the exact fair-bit simulation claim with a genuine bit-model simulation: approximate every input-dependent rational transition probability by a dyadic rational of precision 2^{-L} (or truncate an expected-time rejection sampler), choose L so the total-variation error over the polynomial number of Markov-chain steps is below a small constant, and amplify the ideal Bravyi--Gosset/Jerrum--Sinclair scheme first so the final success remains at least 3/4. Track bit growth and give a worst-case polynomial-time bound. Also handle empty/no-interaction and isolated-qubit cases explicitly, e.g. by outputting lambda_min(G)=0 when G=0, factoring out isolated tensor factors, or inserting identity f_i(1) gates with rational weight 1.",
  "run_id": "redacted-run",
  "stage": "verification"
}
<!-- hyra:end-body -->
