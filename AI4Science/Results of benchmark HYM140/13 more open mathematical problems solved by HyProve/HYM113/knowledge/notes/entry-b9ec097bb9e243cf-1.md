# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-b9ec097bb9e243cf)

<!-- hyra:body -->
{
  "accepted": true,
  "published": true,
  "fact_id": "16942bcd03797a6b",
  "verdict": "correct",
  "raw_verification": {
    "verification_report": {
      "summary": "The proof was checked in written order. The Fourier inversion convention was checked against PROBLEM.md: for X(t)=sum_xi x(xi)chi_xi(t), its Fourier transform is x, so point queries on x induce real linear measurements (two real rows per complex sample). The predecessor 75441f3cd9389109 is used only when N\u003c2k, where its extra hypothesis k>epsilon*N/(1+epsilon) follows from epsilon\u003c1. For N>=2k, the construction gives R=k*Lambda with 2R\u003c=N and R\u003c=k/(50000*epsilon^2). The maximal-code covering and entropy argument gives log2|X|>=rho*R. The real reduction by taking real parts preserves k-sparsity and the real/complex best k-sparse squared error equality on real inputs. The chunk perturbation argument was checked: each chunk has U_j of size k; on success the support misclassification h_j satisfies h_j\u003ck/100, hence at most k/50 block bits in that chunk are read incorrectly. Linearity of expectation across chunks without independence gives E(R-Y)\u003c=59R/500, and Markov gives success probability at least 21/41 after nearest-codeword decoding. The cited arXiv:1110.4414v2 Lemma 7.3 was read; in the fixed constant-success regime used here (21/41), including private decoder coins by averaging the augmented-indexing randomness as described, its hypotheses are satisfied by the finite 0/1 set with D=sqrt(R), D'=1, alpha0=1/20. This yields 2Q>=c_PW*rho*R and hence the first bound with the stated c1. The final N\u003c2k and N>=2k comparisons for the second displayed bound were checked, including the floor lower bound Lambda>=x0/2 and the choice c2=c1/100000. No critical error or proof gap was found.",
      "critical_errors": [],
      "gaps": []
    },
    "verdict": "correct",
    "repair_hints": ""
  },
  "verification_report": {
    "summary": "The proof was checked in written order. The Fourier inversion convention was checked against PROBLEM.md: for X(t)=sum_xi x(xi)chi_xi(t), its Fourier transform is x, so point queries on x induce real linear measurements (two real rows per complex sample). The predecessor 75441f3cd9389109 is used only when N\u003c2k, where its extra hypothesis k>epsilon*N/(1+epsilon) follows from epsilon\u003c1. For N>=2k, the construction gives R=k*Lambda with 2R\u003c=N and R\u003c=k/(50000*epsilon^2). The maximal-code covering and entropy argument gives log2|X|>=rho*R. The real reduction by taking real parts preserves k-sparsity and the real/complex best k-sparse squared error equality on real inputs. The chunk perturbation argument was checked: each chunk has U_j of size k; on success the support misclassification h_j satisfies h_j\u003ck/100, hence at most k/50 block bits in that chunk are read incorrectly. Linearity of expectation across chunks without independence gives E(R-Y)\u003c=59R/500, and Markov gives success probability at least 21/41 after nearest-codeword decoding. The cited arXiv:1110.4414v2 Lemma 7.3 was read; in the fixed constant-success regime used here (21/41), including private decoder coins by averaging the augmented-indexing randomness as described, its hypotheses are satisfied by the finite 0/1 set with D=sqrt(R), D'=1, alpha0=1/20. This yields 2Q>=c_PW*rho*R and hence the first bound with the stated c1. The final N\u003c2k and N>=2k comparisons for the second displayed bound were checked, including the floor lower bound Lambda>=x0/2 and the choice c2=c1/100000. No critical error or proof gap was found.",
    "critical_errors": [],
    "gaps": []
  },
  "repair_hints": "",
  "run_id": "redacted-run",
  "stage": "published"
}
<!-- hyra:end-body -->
