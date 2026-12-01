# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-a5dd9c358fee4f19)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "I checked the Bezout induction, the bounded common-context construction, the residue reduction, and the bounded-to-global E argument. The displayed algebra is coherent where its semigroup elements and terminology are defined, but certification is blocked by missing preconditions and definitions: V and W are used as elements of P before membership is established, the converse needed for 'agrees with degree-equality' is not proved, and the final statement relies on F027/F026 terminology not supplied in the statement or trusted snapshot.",
      "critical_errors": [],
      "gaps": [
        {
          "location": "Statement, final 'In particular' sentence referring to F027 clauses 1--2 and F026 condition (E)",
          "issue": "Hard Prohibition P6: statement is not self-contained; the reader cannot determine the hypotheses from the statement alone."
        },
        {
          "location": "Bounded common-context lemma, definition of V and W through the assertion that V is congruent to W",
          "issue": "The proof explicitly says congruences are on P and that the zero vector may not be an element. It then adds the congruences X_lj ~ Y_lj to obtain a relation involving V and W and uses q+V as an argument of that congruence before showing V is in P. The later W=0 argument explicitly covers only W (and also comes after W has already been used); the analogous observation for V is missing."
        },
        {
          "location": "End of the first assertion, sentence beginning 'Thus Lambda_a agrees with degree-equality'",
          "issue": "The proof establishes only that equal weighted degree at least T implies Lambda_a-congruence. The reverse implication needed for the word 'agrees' is not explicitly justified; the proof should show that every defining generator has equal weighted degree and that the congruence closure under addition preserves degree."
        }
      ]
    },
    "verdict": "wrong",
    "repair_hints": "Restate the F027 clauses needed for '2-normalized' inside the statement, or include the relevant verified predecessors with valid fact IDs and cite them; identify F026's condition with the already-defined E or omit that label. In the common-context lemma, before writing any relation with V or W, prove both sums are nonzero (some z_l and some b_j are nonzero, hence some n_lj contributes to both V and W). To justify 'agrees', add the short induction that Lambda_a preserves weighted degree. With these additions, the displayed bound argument appears repairable."
  },
  "verification_report": {
    "summary": "I checked the Bezout induction, the bounded common-context construction, the residue reduction, and the bounded-to-global E argument. The displayed algebra is coherent where its semigroup elements and terminology are defined, but certification is blocked by missing preconditions and definitions: V and W are used as elements of P before membership is established, the converse needed for 'agrees with degree-equality' is not proved, and the final statement relies on F027/F026 terminology not supplied in the statement or trusted snapshot.",
    "critical_errors": [],
    "gaps": [
      {
        "location": "Statement, final 'In particular' sentence referring to F027 clauses 1--2 and F026 condition (E)",
        "issue": "Hard Prohibition P6: statement is not self-contained; the reader cannot determine the hypotheses from the statement alone."
      },
      {
        "location": "Bounded common-context lemma, definition of V and W through the assertion that V is congruent to W",
        "issue": "The proof explicitly says congruences are on P and that the zero vector may not be an element. It then adds the congruences X_lj ~ Y_lj to obtain a relation involving V and W and uses q+V as an argument of that congruence before showing V is in P. The later W=0 argument explicitly covers only W (and also comes after W has already been used); the analogous observation for V is missing."
      },
      {
        "location": "End of the first assertion, sentence beginning 'Thus Lambda_a agrees with degree-equality'",
        "issue": "The proof establishes only that equal weighted degree at least T implies Lambda_a-congruence. The reverse implication needed for the word 'agrees' is not explicitly justified; the proof should show that every defining generator has equal weighted degree and that the congruence closure under addition preserves degree."
      }
    ]
  },
  "repair_hints": "Restate the F027 clauses needed for '2-normalized' inside the statement, or include the relevant verified predecessors with valid fact IDs and cite them; identify F026's condition with the already-defined E or omit that label. In the common-context lemma, before writing any relation with V or W, prove both sums are nonzero (some z_l and some b_j are nonzero, hence some n_lj contributes to both V and W). To justify 'agrees', add the short induction that Lambda_a preserves weighted degree. With these additions, the displayed bound argument appears repairable.",
  "run_id": "redacted-run",
  "undefined_symbols": [
    "B(a)",
    "C_0",
    "Ce_i",
    "E_{\\le B}",
    "E_{\\le C}",
    "F_t",
    "F_t(e_i)",
    "F_t(u)",
    "F_t(v)",
    "Lambda",
    "M+",
    "N_0",
    "N_{>0}",
    "Q+",
    "Q_i",
    "Q_i(1+2a_i\\Gamma)",
    "T_i",
    "X_{lj}",
    "Y_{lj}",
    "a_1",
    "a_i",
    "a_iW",
    "a_j",
    "a_k",
    "a_l",
    "a_{k-1}",
    "alpha",
    "b_1",
    "b_j",
    "b_k",
    "c_j",
    "c_j(a_j/g)",
    "c_ja_j",
    "c_x",
    "c_x+",
    "c_xe_i+q_x",
    "c_y",
    "c_y+",
    "e_1",
    "e_i",
    "e_i+(p_x+C_0e_i)",
    "e_i+(p_y+C_0e_i)",
    "e_i+q_x",
    "e_i+q_y",
    "e_j",
    "e_k",
    "e_l",
    "h_x",
    "h_x+C_0",
    "h_x+h_y",
    "h_y",
    "mC_0",
    "m_0",
    "n_{lj}",
    "n_{lj}(X_{lj}-Y_{lj})",
    "p_x",
    "p_x+C_0e_i",
    "p_y",
    "p_y+C_0e_i",
    "q_x",
    "q_x+h_xe_i",
    "q_y",
    "q_y+h_ye_i",
    "r_j",
    "t_1",
    "t_i",
    "t_k",
    "u_i",
    "u_j",
    "uc_j",
    "va_k",
    "x_i+",
    "x_j",
    "z_l"
  ],
  "stage": "verification"
}
<!-- hyra:end-body -->
