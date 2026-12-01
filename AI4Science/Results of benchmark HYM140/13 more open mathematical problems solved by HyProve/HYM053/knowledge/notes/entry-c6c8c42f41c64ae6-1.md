# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-c6c8c42f41c64ae6)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "I checked the reverse-variable setup, the active-set/predecessor applications, the Hermite/Stieltjes chain, the polynomial lower bound, and the final bridge hypotheses. The trusted predecessor hypotheses match the present setting, and the intended strategy is coherent, but the submitted text is not acceptable as written. The Stieltjes identity is founded on a false divergent display, the same missing transform identity is used again in the H(0) evaluation, and the upper Rolle zero-count is invoked only as a standard lemma without proof or a precisely applicable signed fact. Consequently the proof does not establish the auxiliary identity chain or the bridge hypothesis (18).",
      "critical_errors": [
        {
          "location": "Stieltjes identity (2), base case L=1",
          "issue": "The proof displays `κ∫_0^∞ u^{-s} du = t^{-s}`. For 0\u003cs\u003c1 the left integral diverges and is independent of t, so this is false and cannot combine with the displayed partial fraction to prove (2). The required identity is `κ∫_0^∞ u^{-s}/(u+t) du = t^{-s}`. As written, the induction has no valid base."
        },
        {
          "location": "Multiplicity count, sentence `The standard generalized Rolle lemma gives N≤L`",
          "issue": "Hard Prohibition P5: vague gesture at classical result without specific citation. This is the essential upper zero-count used to force N=L and exact interpolation multiplicities. The paragraph cites `890f625365f9ba03` for the lower-multiplicity assertion, but that predecessor's displayed statement does not itself contain this upper bound, and no proof or separately applicable signed fact is supplied at this use."
        }
      ],
      "gaps": [
        {
          "location": "Evaluation of H(0), paragraph defining K_B",
          "issue": "The assertion that subtracting D0^{-1}t^{-s} from the integral representation leaves `κ∫(B(-u)^{-1}-D0^{-1})u^{-s}/(t+u)du` requires the correct transform identity `D0^{-1}t^{-s}=κ∫D0^{-1}u^{-s}/(t+u)du`. The earlier base display states a different, divergent identity; hence the derivation of H(0)=D0K_B is not justified in the proof text."
        }
      ]
    },
    "verdict": "wrong",
    "repair_hints": "Correct the Stieltjes base case to the convergent identity κ∫_0^∞ u^{-s}/(u+t) du = t^{-s} and invoke it explicitly again when deriving H(0)=D0K_B; then recheck consequences (4)-(10). Also replace the bare `standard generalized Rolle lemma` appeal by a short proof or by a citation to an active fact statement that precisely contains the upper zero-count conclusion, so that the multiset of interpolation nodes is established without relying on an unchecked classical gesture."
  },
  "verification_report": {
    "summary": "I checked the reverse-variable setup, the active-set/predecessor applications, the Hermite/Stieltjes chain, the polynomial lower bound, and the final bridge hypotheses. The trusted predecessor hypotheses match the present setting, and the intended strategy is coherent, but the submitted text is not acceptable as written. The Stieltjes identity is founded on a false divergent display, the same missing transform identity is used again in the H(0) evaluation, and the upper Rolle zero-count is invoked only as a standard lemma without proof or a precisely applicable signed fact. Consequently the proof does not establish the auxiliary identity chain or the bridge hypothesis (18).",
    "critical_errors": [
      {
        "location": "Stieltjes identity (2), base case L=1",
        "issue": "The proof displays `κ∫_0^∞ u^{-s} du = t^{-s}`. For 0\u003cs\u003c1 the left integral diverges and is independent of t, so this is false and cannot combine with the displayed partial fraction to prove (2). The required identity is `κ∫_0^∞ u^{-s}/(u+t) du = t^{-s}`. As written, the induction has no valid base."
      },
      {
        "location": "Multiplicity count, sentence `The standard generalized Rolle lemma gives N≤L`",
        "issue": "Hard Prohibition P5: vague gesture at classical result without specific citation. This is the essential upper zero-count used to force N=L and exact interpolation multiplicities. The paragraph cites `890f625365f9ba03` for the lower-multiplicity assertion, but that predecessor's displayed statement does not itself contain this upper bound, and no proof or separately applicable signed fact is supplied at this use."
      }
    ],
    "gaps": [
      {
        "location": "Evaluation of H(0), paragraph defining K_B",
        "issue": "The assertion that subtracting D0^{-1}t^{-s} from the integral representation leaves `κ∫(B(-u)^{-1}-D0^{-1})u^{-s}/(t+u)du` requires the correct transform identity `D0^{-1}t^{-s}=κ∫D0^{-1}u^{-s}/(t+u)du`. The earlier base display states a different, divergent identity; hence the derivation of H(0)=D0K_B is not justified in the proof text."
      }
    ]
  },
  "repair_hints": "Correct the Stieltjes base case to the convergent identity κ∫_0^∞ u^{-s}/(u+t) du = t^{-s} and invoke it explicitly again when deriving H(0)=D0K_B; then recheck consequences (4)-(10). Also replace the bare `standard generalized Rolle lemma` appeal by a short proof or by a citation to an active fact statement that precisely contains the upper zero-count conclusion, so that the multiset of interpolation nodes is established without relying on an unchecked classical gesture.",
  "run_id": "redacted-run",
  "stage": "verification"
}
<!-- hyra:end-body -->
