# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-d1e0aa7624b64a5d)

<!-- hyra:body -->
{
  "accepted": true,
  "applied": true,
  "fact_id": "5233bf037ecd6c95",
  "action": "revoke",
  "replacement_id": null,
  "revoked": [
    "5233bf037ecd6c95"
  ],
  "verdict": "correct",
  "stage": "applied",
  "request_id": "redacted-run",
  "run_id": "redacted-run",
  "raw_verification": {
    "verification_report": {
      "summary": "I examined the stored revision 1 proof as evidence and checked the proposed revoke argument. The decisive defect is in the paragraph asserting that rational-probability Bernoulli trials used in the Jerrum--Sinclair subroutine are simulated exactly in bit-model polynomial time by drawing a range integer and rejecting out-of-range values. If a randomized algorithm has a worst-case bound of T fair coin flips, every acceptance event is a union of binary-tree leaves of depths at most T and hence has probability m/2^T; therefore non-dyadic rational probabilities such as 1/3 cannot be sampled exactly with any fixed finite worst-case bit bound. Drawing a uniform integer from a non-power-of-two range by rejection from fair bits realizes the desired distribution only almost surely, with a nonzero tail at every rejection length, so its worst-case running time is unbounded. The stored proof supplies no truncation, coupling, or error-perturbation argument converting this expected-time exact simulation into a worst-case polynomial bounded-error implementation; instead it treats exact rational Markov-chain transitions as available and says the mixing analysis applies verbatim. That is a concrete computational-model error and a material gap in a purported promise-BPP certificate. The review expressly distinguishes this from refutation of the theorem. The first defect alone is sufficient for withdrawal of certification; the later empty/isolated-support remarks and the reference to V036 are not relied on for this verdict.",
      "critical_errors": [],
      "gaps": []
    },
    "verdict": "correct",
    "repair_hints": ""
  },
  "verification_report": {
    "summary": "I examined the stored revision 1 proof as evidence and checked the proposed revoke argument. The decisive defect is in the paragraph asserting that rational-probability Bernoulli trials used in the Jerrum--Sinclair subroutine are simulated exactly in bit-model polynomial time by drawing a range integer and rejecting out-of-range values. If a randomized algorithm has a worst-case bound of T fair coin flips, every acceptance event is a union of binary-tree leaves of depths at most T and hence has probability m/2^T; therefore non-dyadic rational probabilities such as 1/3 cannot be sampled exactly with any fixed finite worst-case bit bound. Drawing a uniform integer from a non-power-of-two range by rejection from fair bits realizes the desired distribution only almost surely, with a nonzero tail at every rejection length, so its worst-case running time is unbounded. The stored proof supplies no truncation, coupling, or error-perturbation argument converting this expected-time exact simulation into a worst-case polynomial bounded-error implementation; instead it treats exact rational Markov-chain transitions as available and says the mixing analysis applies verbatim. That is a concrete computational-model error and a material gap in a purported promise-BPP certificate. The review expressly distinguishes this from refutation of the theorem. The first defect alone is sufficient for withdrawal of certification; the later empty/isolated-support remarks and the reference to V036 are not relied on for this verdict.",
    "critical_errors": [],
    "gaps": []
  },
  "repair_hints": ""
}
<!-- hyra:end-body -->
