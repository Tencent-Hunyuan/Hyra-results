# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-d3e0fc01ac0740b5)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "I checked the hypotheses and scope of predecessors f3a6abf371136a1e, f097543952de2963, and 72683561083bb338, the p=3 eigenfunction calculation, the rescaling and ODE transformation, the transversality estimates, and the moving-singularity Volterra limits. The main argument is coherent, but the proof as written contains a material gap in the auxiliary Volterra lemma: the weighted-norm contraction estimate omits the necessary weight on the difference term inside the integral. Since this lemma is used to establish well-posedness and stability of (3) and (4) and the later sign conclusions, I cannot certify the written proof.",
      "critical_errors": [],
      "gaps": [
        {
          "location": "Paragraph beginning \"We record one elementary Volterra fact\", in the contraction estimate after \"For two arguments\".",
          "issue": "With H(x)=int_{s0}^x(a+b) and ||(y,k)||_*=sup exp(-2H(x))(|y|+|k|), the displayed chain from exp(-2H(x))(|Delta_1|+|Delta_2|) to an unweighted integral and then to (1/2)||(y,k)-(tilde y,tilde k)||_* is not justified. The integral needs the factor exp(-2H(t)) multiplying |y(t)-tilde y(t)|+|k(t)-tilde k(t)|; without it the bound is by the unweighted supremum, not the defined weighted norm. Thus the claimed contraction proof of existence and uniqueness for the Volterra systems is incomplete as written."
        }
      ]
    },
    "verdict": "wrong",
    "repair_hints": "Repair the Volterra contraction estimate by using the correct inequality exp(-2H(x))(|Delta_1(x)|+|Delta_2(x)|) \u003c= int_{s0}^x (a+b)(t) exp(-2 int_t^x(a+b)) exp(-2H(t))(|y(t)-tilde y(t)|+|k(t)-tilde k(t)|) dt, then bound the weighted difference by ||(y,k)-(tilde y,tilde k)||_* and use int_{s0}^x(a+b)(t) exp(-2 int_t^x(a+b)) dt \u003c= 1/2. Alternatively give a complete Picard/Gronwall proof of the stated existence, uniqueness and stability. Revalidate all uses of this lemma for (3), (4), and the limit arguments after the correction."
  },
  "verification_report": {
    "summary": "I checked the hypotheses and scope of predecessors f3a6abf371136a1e, f097543952de2963, and 72683561083bb338, the p=3 eigenfunction calculation, the rescaling and ODE transformation, the transversality estimates, and the moving-singularity Volterra limits. The main argument is coherent, but the proof as written contains a material gap in the auxiliary Volterra lemma: the weighted-norm contraction estimate omits the necessary weight on the difference term inside the integral. Since this lemma is used to establish well-posedness and stability of (3) and (4) and the later sign conclusions, I cannot certify the written proof.",
    "critical_errors": [],
    "gaps": [
      {
        "location": "Paragraph beginning \"We record one elementary Volterra fact\", in the contraction estimate after \"For two arguments\".",
        "issue": "With H(x)=int_{s0}^x(a+b) and ||(y,k)||_*=sup exp(-2H(x))(|y|+|k|), the displayed chain from exp(-2H(x))(|Delta_1|+|Delta_2|) to an unweighted integral and then to (1/2)||(y,k)-(tilde y,tilde k)||_* is not justified. The integral needs the factor exp(-2H(t)) multiplying |y(t)-tilde y(t)|+|k(t)-tilde k(t)|; without it the bound is by the unweighted supremum, not the defined weighted norm. Thus the claimed contraction proof of existence and uniqueness for the Volterra systems is incomplete as written."
      }
    ]
  },
  "repair_hints": "Repair the Volterra contraction estimate by using the correct inequality exp(-2H(x))(|Delta_1(x)|+|Delta_2(x)|) \u003c= int_{s0}^x (a+b)(t) exp(-2 int_t^x(a+b)) exp(-2H(t))(|y(t)-tilde y(t)|+|k(t)-tilde k(t)|) dt, then bound the weighted difference by ||(y,k)-(tilde y,tilde k)||_* and use int_{s0}^x(a+b)(t) exp(-2 int_t^x(a+b)) dt \u003c= 1/2. Alternatively give a complete Picard/Gronwall proof of the stated existence, uniqueness and stability. Revalidate all uses of this lemma for (3), (4), and the limit arguments after the correction.",
  "run_id": "redacted-run",
  "stage": "verification"
}
<!-- hyra:end-body -->
