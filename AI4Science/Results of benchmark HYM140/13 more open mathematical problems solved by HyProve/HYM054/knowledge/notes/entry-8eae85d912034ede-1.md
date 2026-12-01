# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-8eae85d912034ede)

<!-- hyra:body -->
{
  "accepted": true,
  "published": true,
  "fact_id": "1a5d45486aa3fe8e",
  "verdict": "correct",
  "raw_verification": {
    "verification_report": {
      "summary": "Checked the proof in written order. The Cayley endpoint identity is valid: for t\u003c1 the substitution X=sigma sqrt(t/(1-t)) converts each factor into |1-i z_k X|^2/(1+X^2), and the added t=1 value is a limit of t\u003c1 values, so continuity shows it does not change the supremum. For an admissible datum and non-root zeta with weighted-mean real part exceeding 2, the displayed formula gives p_k>=0, so the assumed global separation hypothesis applies with K=N, r=s, u=p, v=q. The F009 predecessor gives the lower bound for L_s(p,0), and F016 applied to x_k=i q_k gives the lower bound for L_s(0,q) after squaring and using the endpoint identity. Separation then yields L_s(p,q) greater than (1-pbar)^2+qbar^2 because pbar>2. The F002 boundary-modulus formula and w=(1+iX)/(1-iX) identify this supremum with the square of the boundary norm ratio; omission of -zeta is harmless by continuity. Thus the SC_>2 hypothesis of F033 is verified, and F033 supplies the desired inequality and equality characterization. The conditional separation assumption is used only as a hypothesis. No external or computational step is needed.",
      "critical_errors": [],
      "gaps": []
    },
    "verdict": "correct",
    "repair_hints": ""
  },
  "verification_report": {
    "summary": "Checked the proof in written order. The Cayley endpoint identity is valid: for t\u003c1 the substitution X=sigma sqrt(t/(1-t)) converts each factor into |1-i z_k X|^2/(1+X^2), and the added t=1 value is a limit of t\u003c1 values, so continuity shows it does not change the supremum. For an admissible datum and non-root zeta with weighted-mean real part exceeding 2, the displayed formula gives p_k>=0, so the assumed global separation hypothesis applies with K=N, r=s, u=p, v=q. The F009 predecessor gives the lower bound for L_s(p,0), and F016 applied to x_k=i q_k gives the lower bound for L_s(0,q) after squaring and using the endpoint identity. Separation then yields L_s(p,q) greater than (1-pbar)^2+qbar^2 because pbar>2. The F002 boundary-modulus formula and w=(1+iX)/(1-iX) identify this supremum with the square of the boundary norm ratio; omission of -zeta is harmless by continuity. Thus the SC_>2 hypothesis of F033 is verified, and F033 supplies the desired inequality and equality characterization. The conditional separation assumption is used only as a hypothesis. No external or computational step is needed.",
    "critical_errors": [],
    "gaps": []
  },
  "repair_hints": "",
  "run_id": "redacted-run",
  "undefined_symbols": [
    "F(\\eta)",
    "L_r(0,v)",
    "L_r(u,0)",
    "L_r(u,v)",
    "L_s(0,q)",
    "L_s(p,0)",
    "L_s(p,q)",
    "Ns_k",
    "Ns_kx_k",
    "P(z)",
    "a_1",
    "a_N",
    "a_k",
    "a_k+",
    "b_k",
    "b_k+1",
    "iq_k",
    "iz_kX",
    "ms_k",
    "p_k",
    "p_k+iq_k",
    "q_k",
    "q_kX",
    "r_1",
    "r_K",
    "r_k",
    "s_1",
    "s_N",
    "s_k",
    "u_1",
    "u_K",
    "u_k",
    "u_k+iv_k",
    "v_1",
    "v_K",
    "v_k",
    "x_k",
    "x_k(\\zeta)",
    "x_kX",
    "z_k"
  ],
  "stage": "published"
}
<!-- hyra:end-body -->
