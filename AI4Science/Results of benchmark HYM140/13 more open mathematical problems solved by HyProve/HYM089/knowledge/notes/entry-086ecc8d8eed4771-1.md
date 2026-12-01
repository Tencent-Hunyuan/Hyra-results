# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-086ecc8d8eed4771)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "I read the proof in its written order. The signed reflection is valid. The comparison arguments for the two time lower bounds and for (A), and the analytic estimate leading from (A) to (B), are sound for admissible finite turns. However the exact candidate statement has an invalid parameter-range assertion in its final A-power sentence: values with r>=1 do not satisfy the standing hypothesis epsilon \u003c m_delta delta for large A. Consequence (C) also uses an unquantified eta, and the proof of (D) does not justify its final o-term from the stated hypotheses. Therefore the candidate is not accepted as written.",
      "critical_errors": [
        {
          "location": "Statement, final A-power paragraph",
          "issue": "It asserts that the regime epsilon=A^{-1}, delta=A^{-r} with r>0 is covered and that (D) applies there. Under the standing hypothesis 0\u003cepsilon\u003cm_delta delta, for r>=1 and all sufficiently large A one has m_delta delta = m_delta A^{-r} \u003c A^{-r} \u003c= A^{-1} = epsilon, so the hypothesis fails. The parameter range claim should be restricted to 0\u003cr\u003c1 or the excluded values explicitly noted."
        }
      ],
      "gaps": [
        {
          "location": "Statement, consequence (C)",
          "issue": "Hard Prohibition P6: statement is not self-contained; the reader cannot determine the hypotheses from the statement alone. The symbol eta in 0\u003cepsilon\u003ceta delta^2 is never introduced or quantified, and the sufficiently-small-delta restriction used in the proof of (C) is not restated."
        },
        {
          "location": "Proof, paragraph beginning 'If instead theta -> 0 while u \u003c= Lambda epsilon/delta' and statement (D)",
          "issue": "The displayed estimate gives v \u003c= u + 2 epsilon + C epsilon delta^2 + C_Lambda epsilon theta. The proof then writes this as u + (2+o_Lambda(1)) epsilon, which requires delta^2=o(1) or a separate argument for sequences with delta bounded away from 0. The stated assumption theta -> 0 while u \u003c= Lambda epsilon/delta does not by itself imply delta -> 0, so the final implication to (D) is not established as written."
        }
      ]
    },
    "verdict": "wrong",
    "repair_hints": "Quantify eta explicitly (for example, for every fixed eta>0, or choose an eta depending on Lambda) and state the small-delta condition needed in (C). For (D), either add the missing assumption delta -> 0 or supply the bounded-away-from-zero case showing the C epsilon delta^2 term is harmless; do not identify C delta^2 as o_Lambda(1) from theta -> 0 alone. In the A-power sentence, restrict to 0\u003cr\u003c1 under the standing epsilon \u003c m_delta delta assumption, or explicitly mark r>=1 as outside the theorem. After these scope and parameter-range corrections, resubmit for verification."
  },
  "verification_report": {
    "summary": "I read the proof in its written order. The signed reflection is valid. The comparison arguments for the two time lower bounds and for (A), and the analytic estimate leading from (A) to (B), are sound for admissible finite turns. However the exact candidate statement has an invalid parameter-range assertion in its final A-power sentence: values with r>=1 do not satisfy the standing hypothesis epsilon \u003c m_delta delta for large A. Consequence (C) also uses an unquantified eta, and the proof of (D) does not justify its final o-term from the stated hypotheses. Therefore the candidate is not accepted as written.",
    "critical_errors": [
      {
        "location": "Statement, final A-power paragraph",
        "issue": "It asserts that the regime epsilon=A^{-1}, delta=A^{-r} with r>0 is covered and that (D) applies there. Under the standing hypothesis 0\u003cepsilon\u003cm_delta delta, for r>=1 and all sufficiently large A one has m_delta delta = m_delta A^{-r} \u003c A^{-r} \u003c= A^{-1} = epsilon, so the hypothesis fails. The parameter range claim should be restricted to 0\u003cr\u003c1 or the excluded values explicitly noted."
      }
    ],
    "gaps": [
      {
        "location": "Statement, consequence (C)",
        "issue": "Hard Prohibition P6: statement is not self-contained; the reader cannot determine the hypotheses from the statement alone. The symbol eta in 0\u003cepsilon\u003ceta delta^2 is never introduced or quantified, and the sufficiently-small-delta restriction used in the proof of (C) is not restated."
      },
      {
        "location": "Proof, paragraph beginning 'If instead theta -> 0 while u \u003c= Lambda epsilon/delta' and statement (D)",
        "issue": "The displayed estimate gives v \u003c= u + 2 epsilon + C epsilon delta^2 + C_Lambda epsilon theta. The proof then writes this as u + (2+o_Lambda(1)) epsilon, which requires delta^2=o(1) or a separate argument for sequences with delta bounded away from 0. The stated assumption theta -> 0 while u \u003c= Lambda epsilon/delta does not by itself imply delta -> 0, so the final implication to (D) is not established as written."
      }
    ]
  },
  "repair_hints": "Quantify eta explicitly (for example, for every fixed eta>0, or choose an eta depending on Lambda) and state the small-delta condition needed in (C). For (D), either add the missing assumption delta -> 0 or supply the bounded-away-from-zero case showing the C epsilon delta^2 term is harmless; do not identify C delta^2 as o_Lambda(1) from theta -> 0 alone. In the A-power sentence, restrict to 0\u003cr\u003c1 under the standing epsilon \u003c m_delta delta assumption, or explicitly mark r>=1 as outside the theorem. After these scope and parameter-range corrections, resubmit for verification.",
  "run_id": "redacted-run",
  "stage": "verification"
}
<!-- hyra:end-body -->
