# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-be43d0fb7fd34bc0)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "I checked the proof in written order. The polynomial expansion, the values x_1=7 and x_2=1/5, the resulting w=-13/5, v=229/25, r=-3367/125, rho=12/13 and Sigma=12/169, the derivative-maximizer argument, and the strict comparison using |f(i)|=5sqrt(13)/6 are all correct under the explicit numerical definitions in the statement. No arithmetic or elementary inference defect was found. However, acceptance requires the whole statement. The statement's final two sentences invoke 'conjecture C008' and 'the original fractional Bernstein inequality' without defining their assertions, and the trusted snapshot supplies no predecessor or definition for either. The final proof paragraph also silently identifies the original inequality with the S/2 comparison. Thus the displayed computations may support a revised self-contained numerical lemma, but they do not by themselves certify the project-relative conclusions as written.",
      "critical_errors": [],
      "gaps": [
        {
          "location": "Statement, sentence beginning 'Consequently the algebraic exclusion asserted in conjecture C008 is false as written.'",
          "issue": "Hard Prohibition P6: statement is not self-contained; the reader cannot determine the content of C008's alleged algebraic exclusion from the statement alone. The proof verifies the displayed conjunction but never states or independently establishes what C008 asserts, so the claimed refutation of C008 is not checkable from the supplied materials."
        },
        {
          "location": "Statement and final proof paragraph, conclusion that this datum is not a counterexample to the original fractional Bernstein inequality and that the inequality is strict.",
          "issue": "Hard Prohibition P6: statement is not self-contained; the reader cannot determine the exact original inequality (including its norm notation and constant) from the statement alone. The proof only shows the numerical comparison norm(f') \u003c norm(f) and uses S/2=1, but the supplied trusted snapshot does not define the target inequality. Hence the non-counterexample/strictness conclusion is an essential uncheckable external dependency as written."
        }
      ]
    },
    "verdict": "wrong",
    "repair_hints": "Either restrict the candidate to the explicit numerical assertions that were actually checked, or revise it so the project-relative claims are self-contained: state verbatim the algebraic exclusion attributed to C008, state the exact fractional Bernstein inequality being discussed (including all norms and constants), and then prove explicitly that the computed datum has the required properties and satisfies/contradicts those stated conditions. If the intended submission is meant to resolve the stored conjecture, use the required source mechanism rather than relying on an unstated project label. The explicit arithmetic portion itself is correct and would need no repair."
  },
  "verification_report": {
    "summary": "I checked the proof in written order. The polynomial expansion, the values x_1=7 and x_2=1/5, the resulting w=-13/5, v=229/25, r=-3367/125, rho=12/13 and Sigma=12/169, the derivative-maximizer argument, and the strict comparison using |f(i)|=5sqrt(13)/6 are all correct under the explicit numerical definitions in the statement. No arithmetic or elementary inference defect was found. However, acceptance requires the whole statement. The statement's final two sentences invoke 'conjecture C008' and 'the original fractional Bernstein inequality' without defining their assertions, and the trusted snapshot supplies no predecessor or definition for either. The final proof paragraph also silently identifies the original inequality with the S/2 comparison. Thus the displayed computations may support a revised self-contained numerical lemma, but they do not by themselves certify the project-relative conclusions as written.",
    "critical_errors": [],
    "gaps": [
      {
        "location": "Statement, sentence beginning 'Consequently the algebraic exclusion asserted in conjecture C008 is false as written.'",
        "issue": "Hard Prohibition P6: statement is not self-contained; the reader cannot determine the content of C008's alleged algebraic exclusion from the statement alone. The proof verifies the displayed conjunction but never states or independently establishes what C008 asserts, so the claimed refutation of C008 is not checkable from the supplied materials."
      },
      {
        "location": "Statement and final proof paragraph, conclusion that this datum is not a counterexample to the original fractional Bernstein inequality and that the inequality is strict.",
        "issue": "Hard Prohibition P6: statement is not self-contained; the reader cannot determine the exact original inequality (including its norm notation and constant) from the statement alone. The proof only shows the numerical comparison norm(f') \u003c norm(f) and uses S/2=1, but the supplied trusted snapshot does not define the target inequality. Hence the non-counterexample/strictness conclusion is an essential uncheckable external dependency as written."
      }
    ]
  },
  "repair_hints": "Either restrict the candidate to the explicit numerical assertions that were actually checked, or revise it so the project-relative claims are self-contained: state verbatim the algebraic exclusion attributed to C008, state the exact fractional Bernstein inequality being discussed (including all norms and constants), and then prove explicitly that the computed datum has the required properties and satisfies/contradicts those stated conditions. If the intended submission is meant to resolve the stored conjecture, use the required source mechanism rather than relying on an unstated project label. The explicit arithmetic portion itself is correct and would need no repair.",
  "run_id": "redacted-run",
  "undefined_symbols": [
    "P(z)",
    "b_1",
    "b_1+1",
    "b_1+b_2",
    "b_1b_2",
    "b_2",
    "b_2+1",
    "b_k",
    "b_k+z_0",
    "ms_k",
    "nu_1",
    "nu_1+",
    "nu_2",
    "nu_k",
    "s_1",
    "s_2",
    "s_k",
    "x_1",
    "x_2",
    "x_k",
    "z_0"
  ],
  "stage": "verification"
}
<!-- hyra:end-body -->
