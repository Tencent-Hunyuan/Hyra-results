# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-416abdb6f98c4ea4)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "I checked the reduction to the canonical quadrant, the reversal-swap symmetry, and the lower bound from trusted fact 7b422ee3184c4adf; the smallness regime can be chosen so its hypotheses hold. The upper construction is not fully proved as written. Phase A asserts admissibility of the first leg before ruling out exit at Y=delta and contains a misstated monotonicity line. Phase B contains a more serious contraction estimate based on the false assertion Y=O(sqrt(epsilon)). Therefore the written proof does not establish the theorem.",
      "critical_errors": [
        {
          "location": "Upper construction, Phase B time estimate, paragraph beginning 'To control X, put Z=X-\\epsilon d', case d>0",
          "issue": "After writing J_{B,Y}=A(Z+\\epsilon d)-\\epsilon d with A=(\\sin X/X)\\cos Y, the proof absorbs the negative term into C\\epsilon Z and says this is justified because X,Y=O(\\sqrt{\\epsilon}). That size assertion is false during Phase B: Y runs from Y_0 to \\delta, while \\epsilon=S\\delta^2 and S is allowed to tend to 0 at fixed \\delta\u003c\\delta_0, so \\delta is not uniformly O(\\sqrt{\\epsilon}). The omitted term is (1-A)\\epsilon d with 1-A=O(X^2+Y^2), including an O(\\epsilon\\delta^2) contribution. At the endpoint Y=\\delta there are admissible choices in this regime, e.g. U=0 and V=2-\\theta with \\delta small enough, for which d>0 and Z=\\epsilon(V-d)\\asymp\\epsilon; then the omitted term is of order \\epsilon\\delta^2 and is not uniformly O(\\epsilon Z). Hence Z'\\le-cZ, then \\int Z^2dt=O(\\epsilon) and \\int X^2dt=O(\\sqrt S), are not established by the written argument."
        }
      ],
      "gaps": [
        {
          "location": "Upper construction, Phase A, paragraph defining Y_0 before (B)",
          "issue": "The proof says the Phase-A path reaches X=X_0 at a point in the strip before proving that it has not already hit the boundary Y=\\delta. The calculation of Y_0 from the invariant at X=X_0 presupposes this crossing. One needs an invariant comparison, for example monotonicity of F(X)=\\sin\\delta\\sin X+\\epsilon X and F(X_0)>H_A, to show Y\u003c\\delta for all X\\in[X_0,\\delta]."
        },
        {
          "location": "Upper construction, Phase A, sentence 'In particular X+Y decreases from \\delta-u>0 to X_0-Y_0>0'",
          "issue": "As written X+Y has endpoint values \\delta+u and X_0+Y_0, not \\delta-u and X_0-Y_0; the displayed values are those of X-Y. The monotonicity needed for the later bound E_A\\le C X^2 is (X-Y)'=-\\sin(X+Y)-\\epsilon\u003c0 together with X_0-Y_0>0, but this argument is not supplied."
        }
      ]
    },
    "verdict": "wrong",
    "repair_hints": "Repair the upper construction rather than changing the statement. First, prove Phase A stays in 0\u003c=Y\u003c=delta up to X_0 by comparing H_A with F(X)=sin(delta)sin X+epsilon X on [X_0,delta]. Correct the monotonicity sentence to X-Y: (X-Y)'=-sin(X+Y)-epsilon\u003c0 and X_0-Y_0>0 imply Y\u003c=X. For Phase B, replace the false Y=O(sqrt(epsilon)) estimate by a uniform lower bound for J_{B,Y}/(X-epsilon d), using X\u003c=X_0=O(sqrt(epsilon)), Y\u003c=delta, and the already proved positive lower bound on X-epsilon d in the d>0 case; alternatively avoid Z and bound integral_B X^2dt directly by X_0^2 T_B=O(epsilon log(1/epsilon)), with a uniform justification that this is O_{Lambda,theta}(sqrt S). Then rederive (TB) and the final logarithmic evaluation."
  },
  "verification_report": {
    "summary": "I checked the reduction to the canonical quadrant, the reversal-swap symmetry, and the lower bound from trusted fact 7b422ee3184c4adf; the smallness regime can be chosen so its hypotheses hold. The upper construction is not fully proved as written. Phase A asserts admissibility of the first leg before ruling out exit at Y=delta and contains a misstated monotonicity line. Phase B contains a more serious contraction estimate based on the false assertion Y=O(sqrt(epsilon)). Therefore the written proof does not establish the theorem.",
    "critical_errors": [
      {
        "location": "Upper construction, Phase B time estimate, paragraph beginning 'To control X, put Z=X-\\epsilon d', case d>0",
        "issue": "After writing J_{B,Y}=A(Z+\\epsilon d)-\\epsilon d with A=(\\sin X/X)\\cos Y, the proof absorbs the negative term into C\\epsilon Z and says this is justified because X,Y=O(\\sqrt{\\epsilon}). That size assertion is false during Phase B: Y runs from Y_0 to \\delta, while \\epsilon=S\\delta^2 and S is allowed to tend to 0 at fixed \\delta\u003c\\delta_0, so \\delta is not uniformly O(\\sqrt{\\epsilon}). The omitted term is (1-A)\\epsilon d with 1-A=O(X^2+Y^2), including an O(\\epsilon\\delta^2) contribution. At the endpoint Y=\\delta there are admissible choices in this regime, e.g. U=0 and V=2-\\theta with \\delta small enough, for which d>0 and Z=\\epsilon(V-d)\\asymp\\epsilon; then the omitted term is of order \\epsilon\\delta^2 and is not uniformly O(\\epsilon Z). Hence Z'\\le-cZ, then \\int Z^2dt=O(\\epsilon) and \\int X^2dt=O(\\sqrt S), are not established by the written argument."
      }
    ],
    "gaps": [
      {
        "location": "Upper construction, Phase A, paragraph defining Y_0 before (B)",
        "issue": "The proof says the Phase-A path reaches X=X_0 at a point in the strip before proving that it has not already hit the boundary Y=\\delta. The calculation of Y_0 from the invariant at X=X_0 presupposes this crossing. One needs an invariant comparison, for example monotonicity of F(X)=\\sin\\delta\\sin X+\\epsilon X and F(X_0)>H_A, to show Y\u003c\\delta for all X\\in[X_0,\\delta]."
      },
      {
        "location": "Upper construction, Phase A, sentence 'In particular X+Y decreases from \\delta-u>0 to X_0-Y_0>0'",
        "issue": "As written X+Y has endpoint values \\delta+u and X_0+Y_0, not \\delta-u and X_0-Y_0; the displayed values are those of X-Y. The monotonicity needed for the later bound E_A\\le C X^2 is (X-Y)'=-\\sin(X+Y)-\\epsilon\u003c0 together with X_0-Y_0>0, but this argument is not supplied."
      }
    ]
  },
  "repair_hints": "Repair the upper construction rather than changing the statement. First, prove Phase A stays in 0\u003c=Y\u003c=delta up to X_0 by comparing H_A with F(X)=sin(delta)sin X+epsilon X on [X_0,delta]. Correct the monotonicity sentence to X-Y: (X-Y)'=-sin(X+Y)-epsilon\u003c0 and X_0-Y_0>0 imply Y\u003c=X. For Phase B, replace the false Y=O(sqrt(epsilon)) estimate by a uniform lower bound for J_{B,Y}/(X-epsilon d), using X\u003c=X_0=O(sqrt(epsilon)), Y\u003c=delta, and the already proved positive lower bound on X-epsilon d in the d>0 case; alternatively avoid Z and bound integral_B X^2dt directly by X_0^2 T_B=O(epsilon log(1/epsilon)), with a uniform justification that this is O_{Lambda,theta}(sqrt S). Then rederive (TB) and the final logarithmic evaluation.",
  "run_id": "redacted-run",
  "stage": "verification"
}
<!-- hyra:end-body -->
