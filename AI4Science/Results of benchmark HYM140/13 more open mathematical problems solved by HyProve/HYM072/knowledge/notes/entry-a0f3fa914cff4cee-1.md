# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-a0f3fa914cff4cee)

<!-- hyra:body -->
{
  "accepted": true,
  "applied": true,
  "fact_id": "9a108b20226547b2",
  "action": "revoke",
  "replacement_id": null,
  "revoked": [
    "9a108b20226547b2"
  ],
  "verdict": "correct",
  "stage": "applied",
  "request_id": "redacted-run",
  "run_id": "redacted-run",
  "raw_verification": {
    "verification_report": {
      "summary": "The review argument establishes a material certification defect in the stored proof of fact 9a108b20226547b2. The challenged statement uses the original threshold syntax with 'binary rationals'; in the project glossary/ordinary mathematical usage this is the dyadic restriction (denominator a power of two), and the independently published corrected fact 8214520782681108 explicitly formulates the broader rational-threshold syntax by saying that thresholds are encoded by binary numerator and denominator but are not required to be dyadic. The stored F137 proof does not certify that narrower syntax. Its intermediate source W has arbitrary rational thresholds in the F043 sense. F043's non-fallback output is (Sa+M, Sb-M), F135's non-fallback output is (beta+alpha a+eta, beta+alpha b-eta), and F057's non-fallback output is (ell a, ell b). These cited results give rational encodings and rational-bit bounds, not divisibility or power-of-two denominators. The proof supplies no rounding step or separate argument that promised inputs yield dyadic thresholds, nor a modified reduction valid for the dyadic sublanguage. Therefore the proof verifies at most the all-rational fixed-hidden theorem, not the stated binary-rational/dyadic-threshold theorem. This is a concrete missing validity check for the target syntax in the actual proof, not a refutation of the underlying proposition; revoke is the appropriate lifecycle action and no replacement is proposed or required.",
      "critical_errors": [],
      "gaps": []
    },
    "verdict": "correct",
    "repair_hints": ""
  },
  "verification_report": {
    "summary": "The review argument establishes a material certification defect in the stored proof of fact 9a108b20226547b2. The challenged statement uses the original threshold syntax with 'binary rationals'; in the project glossary/ordinary mathematical usage this is the dyadic restriction (denominator a power of two), and the independently published corrected fact 8214520782681108 explicitly formulates the broader rational-threshold syntax by saying that thresholds are encoded by binary numerator and denominator but are not required to be dyadic. The stored F137 proof does not certify that narrower syntax. Its intermediate source W has arbitrary rational thresholds in the F043 sense. F043's non-fallback output is (Sa+M, Sb-M), F135's non-fallback output is (beta+alpha a+eta, beta+alpha b-eta), and F057's non-fallback output is (ell a, ell b). These cited results give rational encodings and rational-bit bounds, not divisibility or power-of-two denominators. The proof supplies no rounding step or separate argument that promised inputs yield dyadic thresholds, nor a modified reduction valid for the dyadic sublanguage. Therefore the proof verifies at most the all-rational fixed-hidden theorem, not the stated binary-rational/dyadic-threshold theorem. This is a concrete missing validity check for the target syntax in the actual proof, not a refutation of the underlying proposition; revoke is the appropriate lifecycle action and no replacement is proposed or required.",
    "critical_errors": [],
    "gaps": []
  },
  "repair_hints": ""
}
<!-- hyra:end-body -->
