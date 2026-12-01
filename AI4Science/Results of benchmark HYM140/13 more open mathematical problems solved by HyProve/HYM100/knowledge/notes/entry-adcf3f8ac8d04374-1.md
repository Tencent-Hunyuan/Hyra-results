# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-adcf3f8ac8d04374)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "I checked the hypotheses, the application of active fact a47c6a4bf935eb07 to obtain the positive grading identity, the induction descent lemma, the cancellation argument, and the final application of active fact 581a3477d2a06792. The descent lemma and the two substitutions following (3) are otherwise correctly organized, and F007 matches the stated hypotheses once cancellation is proved. However, the written cancellation step contains a false theorem application: with m=d(x)=d(y) and n=d(z), identity (1) gives m z = n x and m z = n y, but not n z = m z. This invalid assertion is included in the displayed chain 'By (1), nz=mz=nx=ny', so the proof as written cannot be accepted.",
      "critical_errors": [
        {
          "location": "Cancellation paragraph, sentence before equations (4) and (5): 'By (1), nz=mz=nx=ny.'",
          "issue": "Equation (1) applied to the pairs (x,z) and (y,z) yields n x = m z and n y = m z. It does not yield n z = m z. The latter is actually false in the proof's own setting: for nonempty S choose s, set x=y=2s and z=s; then m=2d(s)>1 and n=d(s)>0, and applying d to n z = m z would force n^2=m n=2n^2. Thus this is a misuse of active fact a47c6a4bf935eb07 and an unsupported equality in the written proof."
        }
      ],
      "gaps": []
    },
    "verdict": "wrong",
    "repair_hints": "At the disputed sentence, replace the displayed chain by the valid consequence of (1): m z = n x and m z = n y (equivalently, m z = n x = n y). Delete the extra equality n z=m z, which is unproved and not used in the subsequent substitutions. Then re-run verification of the corrected proof."
  },
  "verification_report": {
    "summary": "I checked the hypotheses, the application of active fact a47c6a4bf935eb07 to obtain the positive grading identity, the induction descent lemma, the cancellation argument, and the final application of active fact 581a3477d2a06792. The descent lemma and the two substitutions following (3) are otherwise correctly organized, and F007 matches the stated hypotheses once cancellation is proved. However, the written cancellation step contains a false theorem application: with m=d(x)=d(y) and n=d(z), identity (1) gives m z = n x and m z = n y, but not n z = m z. This invalid assertion is included in the displayed chain 'By (1), nz=mz=nx=ny', so the proof as written cannot be accepted.",
    "critical_errors": [
      {
        "location": "Cancellation paragraph, sentence before equations (4) and (5): 'By (1), nz=mz=nx=ny.'",
        "issue": "Equation (1) applied to the pairs (x,z) and (y,z) yields n x = m z and n y = m z. It does not yield n z = m z. The latter is actually false in the proof's own setting: for nonempty S choose s, set x=y=2s and z=s; then m=2d(s)>1 and n=d(s)>0, and applying d to n z = m z would force n^2=m n=2n^2. Thus this is a misuse of active fact a47c6a4bf935eb07 and an unsupported equality in the written proof."
      }
    ],
    "gaps": []
  },
  "repair_hints": "At the disputed sentence, replace the displayed chain by the valid consequence of (1): m z = n x and m z = n y (equivalently, m z = n x = n y). Delete the extra equality n z=m z, which is unproved and not used in the subsequent substitutions. Then re-run verification of the corrected proof.",
  "run_id": "redacted-run",
  "undefined_symbols": [
    "N_{>0}"
  ],
  "stage": "verification"
}
<!-- hyra:end-body -->
