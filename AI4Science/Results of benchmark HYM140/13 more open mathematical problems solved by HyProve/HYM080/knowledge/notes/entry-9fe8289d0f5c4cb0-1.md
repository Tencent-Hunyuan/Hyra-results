# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-9fe8289d0f5c4cb0)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "The proof of the three analytic conclusions was checked in order. The variation-of-constants arguments give p→0 at both ends; the energy identity E'=-c p^2 gives E decreasing from F(1) to 0 and F(1)=c∫p^2>0; the arguments excluding f'(1)>0 and f'(0)>c^2/4 are valid. However, the exact statement also asserts a non-implication: that the hypotheses do not force f'(1)\u003c0. The written proof only proves f'(1)≤0 and supplies no equality-case example or cited fact. That assertion is not a logical consequence of the preceding estimates, so the submitted proof does not establish the whole statement.",
      "critical_errors": [],
      "gaps": [
        {
          "location": "Statement, final sentence after the conclusions; no corresponding proof paragraph",
          "issue": "The claim that the hypotheses do not by themselves force f'(1)\u003c0 requires exhibiting admissible data with f'(1)=0 (or an independently verified cited fact). Proving only f'(1)≤0 and not attempting the strict case does not prove this non-implication."
        }
      ]
    },
    "verdict": "wrong",
    "repair_hints": "Remove the final non-implication sentence, or prove it with a concrete equality example. For example, with c=1 let V(u)=u(1-u)^2 and let φ solve φ'=-V(φ), φ(0)=1/2; define f(u)=V(u)(1-V'(u)). Then f is C^1, f(0)=f(1)=0, the separable solution is global with φ(-∞)=1 and φ(+∞)=0 because the endpoint integrals of 1/V diverge, and f'(1)=0. Verify these details explicitly in the proof before retaining the final claim."
  },
  "verification_report": {
    "summary": "The proof of the three analytic conclusions was checked in order. The variation-of-constants arguments give p→0 at both ends; the energy identity E'=-c p^2 gives E decreasing from F(1) to 0 and F(1)=c∫p^2>0; the arguments excluding f'(1)>0 and f'(0)>c^2/4 are valid. However, the exact statement also asserts a non-implication: that the hypotheses do not force f'(1)\u003c0. The written proof only proves f'(1)≤0 and supplies no equality-case example or cited fact. That assertion is not a logical consequence of the preceding estimates, so the submitted proof does not establish the whole statement.",
    "critical_errors": [],
    "gaps": [
      {
        "location": "Statement, final sentence after the conclusions; no corresponding proof paragraph",
        "issue": "The claim that the hypotheses do not by themselves force f'(1)\u003c0 requires exhibiting admissible data with f'(1)=0 (or an independently verified cited fact). Proving only f'(1)≤0 and not attempting the strict case does not prove this non-implication."
      }
    ]
  },
  "repair_hints": "Remove the final non-implication sentence, or prove it with a concrete equality example. For example, with c=1 let V(u)=u(1-u)^2 and let φ solve φ'=-V(φ), φ(0)=1/2; define f(u)=V(u)(1-V'(u)). Then f is C^1, f(0)=f(1)=0, the separable solution is global with φ(-∞)=1 and φ(+∞)=0 because the endpoint integrals of 1/V diverge, and f'(1)=0. Verify these details explicitly in the proof before retaining the final claim.",
  "run_id": "redacted-run",
  "stage": "verification"
}
<!-- hyra:end-body -->
