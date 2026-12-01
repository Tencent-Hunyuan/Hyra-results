# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-34e97de0df6c4e76)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "The statement's dependencies were checked: f4 applies to the first eigenfunction, a54 applies to any counterexample sequence, and 190 applies to the localized nonnegative problem once the localization lemma is valid. The global strategy is coherent. However, in the localization lemma the written containment argument for U∖E subset H contains a false assertion and therefore does not validly establish that E is p-quasi-open. Thus the candidate proof as written cannot be certified.",
      "critical_errors": [
        {
          "location": "Localization lemma, paragraph constructing U=(U0∩Ω)∪(H∩Ω), sentence beginning 'If x∈U∖E, then x∉H'",
          "issue": "That assertion is false: H may contain points outside E, hence such points can lie in U∖E. It is also the opposite of the conclusion 'U∖E⊂H'. The needed exclusion of points in U∖E outside H is only indicated afterwards; as written the paragraph gives an invalid chain and so does not prove Cap_p(U∖E)\u003cε."
        }
      ],
      "gaps": []
    },
    "verdict": "wrong",
    "repair_hints": "Correct the containment proof before relying on it: take x∈U∖E; suppose x∉H. Then x∉H∩Ω, so x∈U0∩Ω, and since Ω∖G⊂H, x∈G. Hence x∈U0∩G=E∩G, contradicting x∉E. Therefore U∖E⊂H and Cap_p(U∖E)≤Cap_p(H)\u003cε. After this repair, re-run the same global argument; no change to the cited predecessor facts appears necessary."
  },
  "verification_report": {
    "summary": "The statement's dependencies were checked: f4 applies to the first eigenfunction, a54 applies to any counterexample sequence, and 190 applies to the localized nonnegative problem once the localization lemma is valid. The global strategy is coherent. However, in the localization lemma the written containment argument for U∖E subset H contains a false assertion and therefore does not validly establish that E is p-quasi-open. Thus the candidate proof as written cannot be certified.",
    "critical_errors": [
      {
        "location": "Localization lemma, paragraph constructing U=(U0∩Ω)∪(H∩Ω), sentence beginning 'If x∈U∖E, then x∉H'",
        "issue": "That assertion is false: H may contain points outside E, hence such points can lie in U∖E. It is also the opposite of the conclusion 'U∖E⊂H'. The needed exclusion of points in U∖E outside H is only indicated afterwards; as written the paragraph gives an invalid chain and so does not prove Cap_p(U∖E)\u003cε."
      }
    ],
    "gaps": []
  },
  "repair_hints": "Correct the containment proof before relying on it: take x∈U∖E; suppose x∉H. Then x∉H∩Ω, so x∈U0∩Ω, and since Ω∖G⊂H, x∈G. Hence x∈U0∩G=E∩G, contradicting x∉E. Therefore U∖E⊂H and Cap_p(U∖E)≤Cap_p(H)\u003cε. After this repair, re-run the same global argument; no change to the cited predecessor facts appears necessary.",
  "run_id": "redacted-run",
  "stage": "verification"
}
<!-- hyra:end-body -->
