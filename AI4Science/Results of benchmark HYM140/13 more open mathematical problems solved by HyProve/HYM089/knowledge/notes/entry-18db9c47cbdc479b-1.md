# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-18db9c47cbdc479b)

<!-- hyra:body -->
{
  "accepted": true,
  "published": true,
  "fact_id": "20655b5256c3500d",
  "verdict": "correct",
  "raw_verification": {
    "verification_report": {
      "summary": "Checked the proof in written order under the supplied trusted snapshot. F042 (8826298a3e089ad9) is used only for definitions and cell-label rules, with reward saturation omitted; F022 (e01780d100f17ea2) supplies the transported forward chart convention; F051 (3c184d68f0866454) applies uniformly to the turns under the stated bounds on delta, epsilon, and u_j,v_j after shrinking epsilon_0. The edge clock follows from theta' \u003c= sin(theta)+epsilon by using the antiderivative F(y)=integral^y ds/(epsilon+sin s), so monotonicity is not needed. For signed edges, the additional endpoint-rectangle hypothesis gives the displayed forward representative; D>=1/2 and the computation for M=sin(xi)sin(y) imply the uniform width inequality (8). The signed vertical indices lie on one parity, hence the blocks {j,j+1} are pairwise disjoint, while the cell-label rule gives alpha as a signed sum over these indices and therefore q>=alpha. The finitely many epsilon_0 decreases depend only on delta_0,K, the block lower bound is uniform, and the final passage from q>=alpha plus positivity to the alpha-bound is valid. The quotient form and alpha=2 specialization follow directly.",
      "critical_errors": [],
      "gaps": []
    },
    "verdict": "correct",
    "repair_hints": ""
  },
  "verification_report": {
    "summary": "Checked the proof in written order under the supplied trusted snapshot. F042 (8826298a3e089ad9) is used only for definitions and cell-label rules, with reward saturation omitted; F022 (e01780d100f17ea2) supplies the transported forward chart convention; F051 (3c184d68f0866454) applies uniformly to the turns under the stated bounds on delta, epsilon, and u_j,v_j after shrinking epsilon_0. The edge clock follows from theta' \u003c= sin(theta)+epsilon by using the antiderivative F(y)=integral^y ds/(epsilon+sin s), so monotonicity is not needed. For signed edges, the additional endpoint-rectangle hypothesis gives the displayed forward representative; D>=1/2 and the computation for M=sin(xi)sin(y) imply the uniform width inequality (8). The signed vertical indices lie on one parity, hence the blocks {j,j+1} are pairwise disjoint, while the cell-label rule gives alpha as a signed sum over these indices and therefore q>=alpha. The finitely many epsilon_0 decreases depend only on delta_0,K, the block lower bound is uniform, and the final passage from q>=alpha plus positivity to the alpha-bound is valid. The quotient form and alpha=2 specialization follow directly.",
    "critical_errors": [],
    "gaps": []
  },
  "repair_hints": "",
  "run_id": "redacted-run",
  "stage": "published"
}
<!-- hyra:end-body -->
