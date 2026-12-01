# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-faf04962d6ba442f)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "I checked the Cayley identity algebraically, the passage from a strict supremum inequality to a strict boundary-norm ratio via the supplied boundary formula, the nonnegativity of Re x_k, and the exhaustive supercritical case split. The applications of the constant-parameter fact, the real nonnegative product inequality, the same-sign imaginary-part fact, and the strict-C001 bridge have matching hypotheses; the common-scale branch is correctly covered by the supplied fact F045. However, the final combination sentence refers to an 'already handled F043 case'. The preceding common-scale argument used F045 (fact_id bdc7bbe25e318466), while F043 is not among the trusted predecessors supplied for this run and was not the case handled there. Thus the submitted proof, read as written, contains a wrong predecessor reference at the final global-combination step.",
      "critical_errors": [
        {
          "location": "Final paragraph, sentence: 'Combining this with the already handled F043 case proves the theorem for every admissible datum and proves the stated equality characterization.'",
          "issue": "The already-handled case is the common-scale case established using F045 (fact_id bdc7bbe25e318466). As written, the proof instead names F043, a different label that is not in the supplied trusted predecessor snapshot and is not the fact invoked earlier. This is a wrong reference at the step combining the two exhaustive cases."
        }
      ],
      "gaps": []
    },
    "verdict": "wrong",
    "repair_hints": "Replace the final reference to F043 by the common-scale case already justified through F045 (fact_id bdc7bbe25e318466). With that correction, the common-scale/no-common-scale split, the reduction to F033 in the no-common-scale branch, and the equality characterization are otherwise supported by the supplied predecessor statements."
  },
  "verification_report": {
    "summary": "I checked the Cayley identity algebraically, the passage from a strict supremum inequality to a strict boundary-norm ratio via the supplied boundary formula, the nonnegativity of Re x_k, and the exhaustive supercritical case split. The applications of the constant-parameter fact, the real nonnegative product inequality, the same-sign imaginary-part fact, and the strict-C001 bridge have matching hypotheses; the common-scale branch is correctly covered by the supplied fact F045. However, the final combination sentence refers to an 'already handled F043 case'. The preceding common-scale argument used F045 (fact_id bdc7bbe25e318466), while F043 is not among the trusted predecessors supplied for this run and was not the case handled there. Thus the submitted proof, read as written, contains a wrong predecessor reference at the final global-combination step.",
    "critical_errors": [
      {
        "location": "Final paragraph, sentence: 'Combining this with the already handled F043 case proves the theorem for every admissible datum and proves the stated equality characterization.'",
        "issue": "The already-handled case is the common-scale case established using F045 (fact_id bdc7bbe25e318466). As written, the proof instead names F043, a different label that is not in the supplied trusted predecessor snapshot and is not the fact invoked earlier. This is a wrong reference at the step combining the two exhaustive cases."
      }
    ],
    "gaps": []
  },
  "repair_hints": "Replace the final reference to F043 by the common-scale case already justified through F045 (fact_id bdc7bbe25e318466). With that correction, the common-scale/no-common-scale split, the reduction to F033 in the no-common-scale branch, and the equality characterization are otherwise supported by the supplied predecessor statements.",
  "run_id": "redacted-run",
  "undefined_symbols": [
    "F(\\eta)",
    "Lambda",
    "Ns_k",
    "Ns_kx_k(\\zeta)",
    "P(z)",
    "SC_{>2}",
    "X_0",
    "Z_{>0}",
    "a_1",
    "a_N",
    "a_k",
    "a_k+",
    "b_k",
    "ms_k",
    "p_k",
    "q_i",
    "q_j",
    "q_k",
    "s_1",
    "s_N",
    "s_k",
    "x_i(\\zeta)",
    "x_j(\\zeta)",
    "x_k",
    "x_k(\\zeta)",
    "x_k+1",
    "x_kX"
  ],
  "stage": "verification"
}
<!-- hyra:end-body -->
