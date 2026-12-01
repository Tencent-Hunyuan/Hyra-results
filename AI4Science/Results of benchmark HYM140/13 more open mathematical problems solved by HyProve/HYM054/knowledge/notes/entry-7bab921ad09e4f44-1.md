# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-7bab921ad09e4f44)

<!-- hyra:body -->
{
  "accepted": true,
  "published": true,
  "fact_id": "66a4f567e7bd327b",
  "verdict": "correct",
  "raw_verification": {
    "verification_report": {
      "summary": "The candidate and predecessor have matching hypotheses. I checked the branch representation and radial boundary-value existence from predecessor 27e55a11f8532ea3, and opened its proof to verify the two reused details: L_k'(z)=1/(z-a_k), and for a boundary root b, L_k(rb)=ell_k+log(1-r) when a_k=b while L_k(rb)->Lambda_k(b) when a_k!=b. Differentiating f=omega d exp(sum s_k L_k) therefore gives f'=fA on D. At non-root points, f(r zeta)->F(zeta) and A(r zeta)->A(zeta), proving the stated formula. At a root b, factoring the repeated-root terms gives C_I(1-r)^{S_b}H(rb), and A(rb)=-S_b/(b(1-r))+A_0(rb); the multiplied expression tends to 0 if S_b>1. If S_b=1, the assumptions s_k>=1 force I_b={j}, s_j=1, so C_I=exp(ell_j)=-b and the remaining constant term is omega d H_b^*. Thus all radial derivative limits exist and the claimed formulas, including coincident and boundary roots, follow. No external references or computation are needed.",
      "critical_errors": [],
      "gaps": []
    },
    "verdict": "correct",
    "repair_hints": ""
  },
  "verification_report": {
    "summary": "The candidate and predecessor have matching hypotheses. I checked the branch representation and radial boundary-value existence from predecessor 27e55a11f8532ea3, and opened its proof to verify the two reused details: L_k'(z)=1/(z-a_k), and for a boundary root b, L_k(rb)=ell_k+log(1-r) when a_k=b while L_k(rb)->Lambda_k(b) when a_k!=b. Differentiating f=omega d exp(sum s_k L_k) therefore gives f'=fA on D. At non-root points, f(r zeta)->F(zeta) and A(r zeta)->A(zeta), proving the stated formula. At a root b, factoring the repeated-root terms gives C_I(1-r)^{S_b}H(rb), and A(rb)=-S_b/(b(1-r))+A_0(rb); the multiplied expression tends to 0 if S_b>1. If S_b=1, the assumptions s_k>=1 force I_b={j}, s_j=1, so C_I=exp(ell_j)=-b and the remaining constant term is omega d H_b^*. Thus all radial derivative limits exist and the claimed formulas, including coincident and boundary roots, follow. No external references or computation are needed.",
    "critical_errors": [],
    "gaps": []
  },
  "repair_hints": "",
  "run_id": "redacted-run",
  "undefined_symbols": [
    "A(\\zeta)",
    "A(r\\zeta)",
    "A(rb)",
    "A(z)",
    "A_0(b)",
    "A_0(rb)",
    "A_0(z)",
    "C_I",
    "C_I(1-r)",
    "D_f",
    "D_f(\\zeta)",
    "D_f(b)",
    "F(\\zeta)",
    "H(rb)",
    "H(z)",
    "H_b",
    "I_b",
    "L_k",
    "L_k(r\\zeta)",
    "L_k(rb)",
    "L_k(z)",
    "Lambda",
    "Ns_kL_k(z)",
    "P(z)",
    "S_b",
    "Z_{>0}",
    "a_1",
    "a_N",
    "a_k",
    "ms_k",
    "omega",
    "s_1",
    "s_N",
    "s_j",
    "s_k",
    "s_kL_k(z)"
  ],
  "stage": "published"
}
<!-- hyra:end-body -->
