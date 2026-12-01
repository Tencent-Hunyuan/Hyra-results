# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-67e5bf7d9b5042ed)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "I checked the statement, the deterministic reduction, the sampling identities, the matrix-Chernoff application, the conditional least-squares argument, and the runtime paragraph. The external matrix Chernoff bound quoted as (C) agrees with Tropp, arXiv:1004.4389v7, Theorem 1.1, and the stated hypotheses match the application to the rank-one matrices u_b u_b^*. The probability constants were also checked: the two half-deviation exponents have magnitudes (1-ln 2)/2 and (3/2)ln(3/2)-1/2, both > 1/10, and Markov's inequality with b_ls^2=255/4 and the claimed tail bound gives failure probability 1/60. The conditional linear-algebra estimates are valid once the required top-s support and the identity b=Ax are available. As submitted, however, the proof does not define H_s or establish the properties of S_s^* used in the deterministic core, and it uses b=Ax without deriving Fourier inversion from the stated normalization. The runtime paragraph also does not account for all operations needed to return C_S, z_S, and M_S. These are material omissions, so the candidate cannot be certified under the zero-gap rule.",
      "critical_errors": [],
      "gaps": [
        {
          "location": "Opening paragraph, definition of S_s^* by supp(H_s(x)), and display (A).",
          "issue": "H_s is not defined in the statement, the trusted definitions, or the proof. The argument immediately relies on |S_s^*| \u003c= s and on the squared norm of x outside S_s^* being equal to sigma_s(x)_2^2 (or at most s tau^2), including the tau=0 implication that the support of x has size at most s. Without defining H_s explicitly as an s-sparse hard thresholding/minimizing operator with tie breaking, or directly choosing a minimizer in the definition of sigma_s, the cardinality bound for Omega and the tail estimate (A) are unsupported. All subsequent event definitions, sample complexity estimates, and the condition |S|\u003c17s for S subset Omega depend on these facts."
        },
        {
          "location": "Transition after sampling identities (B) to equations (E) and (F).",
          "issue": "The proof uses z_S = b - A_S C_S = A(x-C_S) and b - A_S x_S = A applied to x on Omega minus S plus A applied to x on G minus Omega. These require the sample identity b = A x, i.e. Fourier inversion X(t_r) = sum over xi in G of x(xi) chi_xi(t_r) under the normalization in the statement. The proof states only the forward transform identity and orthogonality, not the inversion step. A one-line orthogonality argument is needed before these equalities."
        },
        {
          "location": "Final complexity paragraph.",
          "issue": "The paragraph bounds only forming selected columns and the Gram matrix. An invocation must also form/compute A_S^* b, solve for C_S, form z_S, compute ||z_S||_2, and return M_S; for S empty the displayed bound has no term covering even the norm of b unless preprocessing assumptions are stated. These costs are polynomial (and mostly absorbed when S is nonempty), but the submitted proof does not account for them, so the claimed operation bound is not fully established as written."
        }
      ]
    },
    "verdict": "wrong",
    "repair_hints": "Define the sparse-selection operator explicitly at the start, e.g. let H_s(x) keep s largest-magnitude coordinates with a fixed tie order, or choose w_s attaining the minimum in sigma_s(x)_2 and set S_s^*=supp(w_s). Prove or state the consequences |S_s^*|\u003c=s and ||x outside S_s^*||_2^2=sigma_s(x)_2^2, and handle tau=0. Before equations (E) and (F), derive Fourier inversion from the stated normalization and the character orthogonality, so b=Ax is justified. For the runtime conclusion, either declare b and ||b||_2 precomputed or include O(n+n|S|) work for A_S^*b, z_S, and norms in the bound, with the S=empty case treated separately; then observe the resulting expression is still polynomial in s and log N."
  },
  "verification_report": {
    "summary": "I checked the statement, the deterministic reduction, the sampling identities, the matrix-Chernoff application, the conditional least-squares argument, and the runtime paragraph. The external matrix Chernoff bound quoted as (C) agrees with Tropp, arXiv:1004.4389v7, Theorem 1.1, and the stated hypotheses match the application to the rank-one matrices u_b u_b^*. The probability constants were also checked: the two half-deviation exponents have magnitudes (1-ln 2)/2 and (3/2)ln(3/2)-1/2, both > 1/10, and Markov's inequality with b_ls^2=255/4 and the claimed tail bound gives failure probability 1/60. The conditional linear-algebra estimates are valid once the required top-s support and the identity b=Ax are available. As submitted, however, the proof does not define H_s or establish the properties of S_s^* used in the deterministic core, and it uses b=Ax without deriving Fourier inversion from the stated normalization. The runtime paragraph also does not account for all operations needed to return C_S, z_S, and M_S. These are material omissions, so the candidate cannot be certified under the zero-gap rule.",
    "critical_errors": [],
    "gaps": [
      {
        "location": "Opening paragraph, definition of S_s^* by supp(H_s(x)), and display (A).",
        "issue": "H_s is not defined in the statement, the trusted definitions, or the proof. The argument immediately relies on |S_s^*| \u003c= s and on the squared norm of x outside S_s^* being equal to sigma_s(x)_2^2 (or at most s tau^2), including the tau=0 implication that the support of x has size at most s. Without defining H_s explicitly as an s-sparse hard thresholding/minimizing operator with tie breaking, or directly choosing a minimizer in the definition of sigma_s, the cardinality bound for Omega and the tail estimate (A) are unsupported. All subsequent event definitions, sample complexity estimates, and the condition |S|\u003c17s for S subset Omega depend on these facts."
      },
      {
        "location": "Transition after sampling identities (B) to equations (E) and (F).",
        "issue": "The proof uses z_S = b - A_S C_S = A(x-C_S) and b - A_S x_S = A applied to x on Omega minus S plus A applied to x on G minus Omega. These require the sample identity b = A x, i.e. Fourier inversion X(t_r) = sum over xi in G of x(xi) chi_xi(t_r) under the normalization in the statement. The proof states only the forward transform identity and orthogonality, not the inversion step. A one-line orthogonality argument is needed before these equalities."
      },
      {
        "location": "Final complexity paragraph.",
        "issue": "The paragraph bounds only forming selected columns and the Gram matrix. An invocation must also form/compute A_S^* b, solve for C_S, form z_S, compute ||z_S||_2, and return M_S; for S empty the displayed bound has no term covering even the norm of b unless preprocessing assumptions are stated. These costs are polynomial (and mostly absorbed when S is nonempty), but the submitted proof does not account for them, so the claimed operation bound is not fully established as written."
      }
    ]
  },
  "repair_hints": "Define the sparse-selection operator explicitly at the start, e.g. let H_s(x) keep s largest-magnitude coordinates with a fixed tie order, or choose w_s attaining the minimum in sigma_s(x)_2 and set S_s^*=supp(w_s). Prove or state the consequences |S_s^*|\u003c=s and ||x outside S_s^*||_2^2=sigma_s(x)_2^2, and handle tau=0. Before equations (E) and (F), derive Fourier inversion from the stated normalization and the character orthogonality, so b=Ax is justified. For the runtime conclusion, either declare b and ||b||_2 precomputed or include O(n+n|S|) work for A_S^*b, z_S, and norms in the bound, with the S=empty case treated separately; then observe the resulting expression is still polynomial in s and log N.",
  "run_id": "redacted-run",
  "stage": "verification"
}
<!-- hyra:end-body -->
