# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-e77a06e80daa4b6b)

<!-- hyra:body -->
{
  "accepted": true,
  "published": true,
  "fact_id": "7159d743d9e57614",
  "verdict": "correct",
  "raw_verification": {
    "verification_report": {
      "summary": "The proof was checked sequentially. The Fourier convention makes real spectral inputs produce real-linear query transcripts; after the harmless padding to exactly Q query locations if the algorithm uses fewer, replacing the complex output by its real part preserves k-sparsity and the equality of real and complex best k-sparse errors, so one obtains a real nonadaptive sketch with M=2Q rows and the same fixed-input squared-error guarantee. The Gilbert-Varshamov code construction gives |X| with log-size at least rho R, norm sqrt(R), and infinity norm 1. For each chunk, the constructed perturbed vector, the support-swap estimate, and the explicit bound on T_j were verified; the chosen mu balances the two error terms, and the displayed constants imply h_j \u003c k/100 on each successful recovery invocation. The subsequent Markov aggregation is valid without independence because each chunk has marginal success probability at least 9/10 under the common algorithm randomness; it yields nearest-codeword exact recovery with probability at least 21/41 for every admissible perturbation. The external ingredient was checked against arXiv:1110.4414v2: Lemma 7.3 is the robust one-way-communication lower bound quoted here, and the standard averaging/fixing of private decoder coins gives the same row lower bound. Applying it with alpha_0=1/20, D=sqrt(R), D'=1, and success probability 21/41 gives 2Q >= c_PW rho R. Since Lambda >= 1/(100000 epsilon^2), this yields Q >= (c_PW rho/200000) k/epsilon^2 with an absolute positive constant.",
      "critical_errors": [],
      "gaps": []
    },
    "verdict": "correct",
    "repair_hints": ""
  },
  "verification_report": {
    "summary": "The proof was checked sequentially. The Fourier convention makes real spectral inputs produce real-linear query transcripts; after the harmless padding to exactly Q query locations if the algorithm uses fewer, replacing the complex output by its real part preserves k-sparsity and the equality of real and complex best k-sparse errors, so one obtains a real nonadaptive sketch with M=2Q rows and the same fixed-input squared-error guarantee. The Gilbert-Varshamov code construction gives |X| with log-size at least rho R, norm sqrt(R), and infinity norm 1. For each chunk, the constructed perturbed vector, the support-swap estimate, and the explicit bound on T_j were verified; the chosen mu balances the two error terms, and the displayed constants imply h_j \u003c k/100 on each successful recovery invocation. The subsequent Markov aggregation is valid without independence because each chunk has marginal success probability at least 9/10 under the common algorithm randomness; it yields nearest-codeword exact recovery with probability at least 21/41 for every admissible perturbation. The external ingredient was checked against arXiv:1110.4414v2: Lemma 7.3 is the robust one-way-communication lower bound quoted here, and the standard averaging/fixing of private decoder coins gives the same row lower bound. Applying it with alpha_0=1/20, D=sqrt(R), D'=1, and success probability 21/41 gives 2Q >= c_PW rho R. Since Lambda >= 1/(100000 epsilon^2), this yields Q >= (c_PW rho/200000) k/epsilon^2 with an absolute positive constant.",
    "critical_errors": [],
    "gaps": []
  },
  "repair_hints": "",
  "run_id": "redacted-run",
  "stage": "published"
}
<!-- hyra:end-body -->
