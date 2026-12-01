# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-f6b64311bbe24cde)

<!-- hyra:body -->
{
  "accepted": true,
  "published": true,
  "fact_id": "d3bbdd1cff82ba76",
  "verdict": "correct",
  "raw_verification": {
    "verification_report": {
      "summary": "Checked the statement and proof in order. The fallback y0 has a nonzero target space, zero Hamiltonian, and gap 1; since P'_B is at least 1 and P'_G=2P_G is at least 2, it is target-promised. On source-promised inputs all explicit checks pass and the constructive branch is used. The aggregation of repeated hoppings, the rational lower-square approximation q_i=j_i/L, and the bound T_e-q_i^2\u003c=theta are valid, with L and j_i of polynomial binary length from the displayed inequalities. The target graph has no edges between original vertices, so every original m-subset is a target basis vector and the target sector is nonzero. Writing P for that subspace, the construction gives H_y=K^2G+KV+D exactly. The hypotheses of the supplied predecessor 1625125c60d107e9 were checked: GP=0; QGQ>=Q (vacuously if Q=0); PVP=0; PDQ=0; and the stated norm bounds give both V and D bounded by Lambda, while K>=10^4 Lambda^4. Hence the predecessor applies and gives the displayed perturbation error. The computation of PVSVP was verified on the encoded basis: only the two half-edge transfers belonging to the same subdivision node return to P, S acts as identity on one-subdivision-occupation states, and the resulting terms are q_i^2(W_uv+n_u(1-n_v)+n_v(1-n_u)). The diagonal q_i^2(n_u-n_v)^2 terms in PDP cancel these diagonal contributions, giving T_eff=H_diag-sum_i q_i^2 W_e. The remaining H_x-H_app norm bound uses the rational approximation estimate and the Rayleigh-quotient Lipschitz bound proved inline. The F076 error is at most eta/4 by the displayed comparison with G0, so the affine energy error is at most eta. The thresholds A=a+eta and B=b-eta map YES and NO correctly and have target gap at least 1/P'_G(R). Size and target-promise bounds were checked: n'\u003c=2N, R>=N by the N zero scalar paddings, R is polynomial in N, all output coefficients obey the stated C-bound, the Hamiltonian has at most 10N terms, and P'_B dominates both C and 10R C. The cases s=0, m=0, m=n, scalar terms, repetitions, zero terms, q_i=0 and isolated original nodes are covered by the same argument. The terminal F038 wording is non-load-bearing; the affine parameters and compatibility needed for the theorem statement are established directly. No critical errors or material gaps were found.",
      "critical_errors": [],
      "gaps": []
    },
    "verdict": "correct",
    "repair_hints": ""
  },
  "verification_report": {
    "summary": "Checked the statement and proof in order. The fallback y0 has a nonzero target space, zero Hamiltonian, and gap 1; since P'_B is at least 1 and P'_G=2P_G is at least 2, it is target-promised. On source-promised inputs all explicit checks pass and the constructive branch is used. The aggregation of repeated hoppings, the rational lower-square approximation q_i=j_i/L, and the bound T_e-q_i^2\u003c=theta are valid, with L and j_i of polynomial binary length from the displayed inequalities. The target graph has no edges between original vertices, so every original m-subset is a target basis vector and the target sector is nonzero. Writing P for that subspace, the construction gives H_y=K^2G+KV+D exactly. The hypotheses of the supplied predecessor 1625125c60d107e9 were checked: GP=0; QGQ>=Q (vacuously if Q=0); PVP=0; PDQ=0; and the stated norm bounds give both V and D bounded by Lambda, while K>=10^4 Lambda^4. Hence the predecessor applies and gives the displayed perturbation error. The computation of PVSVP was verified on the encoded basis: only the two half-edge transfers belonging to the same subdivision node return to P, S acts as identity on one-subdivision-occupation states, and the resulting terms are q_i^2(W_uv+n_u(1-n_v)+n_v(1-n_u)). The diagonal q_i^2(n_u-n_v)^2 terms in PDP cancel these diagonal contributions, giving T_eff=H_diag-sum_i q_i^2 W_e. The remaining H_x-H_app norm bound uses the rational approximation estimate and the Rayleigh-quotient Lipschitz bound proved inline. The F076 error is at most eta/4 by the displayed comparison with G0, so the affine energy error is at most eta. The thresholds A=a+eta and B=b-eta map YES and NO correctly and have target gap at least 1/P'_G(R). Size and target-promise bounds were checked: n'\u003c=2N, R>=N by the N zero scalar paddings, R is polynomial in N, all output coefficients obey the stated C-bound, the Hamiltonian has at most 10N terms, and P'_B dominates both C and 10R C. The cases s=0, m=0, m=n, scalar terms, repetitions, zero terms, q_i=0 and isolated original nodes are covered by the same argument. The terminal F038 wording is non-load-bearing; the affine parameters and compatibility needed for the theorem statement are established directly. No critical errors or material gaps were found.",
    "critical_errors": [],
    "gaps": []
  },
  "repair_hints": "",
  "run_id": "redacted-run",
  "stage": "published"
}
<!-- hyra:end-body -->
