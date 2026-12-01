# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-3c038dfeec98401d)

<!-- hyra:body -->
{
  "accepted": true,
  "published": true,
  "fact_id": "b4ba71c2c38bd061",
  "verdict": "correct",
  "raw_verification": {
    "verification_report": {
      "summary": "Checked the whole proof in order. The off-diagonal sign lemma is valid because D is diagonal, V has nonpositive off-diagonal entries, and the positive-gap hypothesis makes every term of K nonpositive; a zero target entry therefore forces V_ba=0 and each two-step product through Q to vanish. The selector-0 choice x,y yields these vanishings for all intermediate basis strings z other than x,y, and it also forces the direct u,v flip entry to vanish uniformly in c and the ancilla word. For the selector-1 pair, any nonzero two-step product through a high string would differ from x' by one work bit and one non-work bit; the relevant local two-qubit entry is independent of spectators, and the four cases comparing that non-work bit with the fixed selector-0 word produce an intermediate z0 for which the established product vanishing applies, with entries equal up to multiplication order. Hence every high intermediate product and the direct entry vanish, so the computed H_\u003c=2 off-diagonal entry is zero. The target entry is -2 eta by the elementary identity h_S=2Z_uZ_v-2F, contradicting eta nonzero. No external references or predecessor facts are required.",
      "critical_errors": [],
      "gaps": []
    },
    "verdict": "correct",
    "repair_hints": ""
  },
  "verification_report": {
    "summary": "Checked the whole proof in order. The off-diagonal sign lemma is valid because D is diagonal, V has nonpositive off-diagonal entries, and the positive-gap hypothesis makes every term of K nonpositive; a zero target entry therefore forces V_ba=0 and each two-step product through Q to vanish. The selector-0 choice x,y yields these vanishings for all intermediate basis strings z other than x,y, and it also forces the direct u,v flip entry to vanish uniformly in c and the ancilla word. For the selector-1 pair, any nonzero two-step product through a high string would differ from x' by one work bit and one non-work bit; the relevant local two-qubit entry is independent of spectators, and the four cases comparing that non-work bit with the fixed selector-0 word produce an intermediate z0 for which the established product vanishing applies, with entries equal up to multiplication order. Hence every high intermediate product and the direct entry vanish, so the computed H_\u003c=2 off-diagonal entry is zero. The target entry is -2 eta by the elementary identity h_S=2Z_uZ_v-2F, contradicting eta nonzero. No external references or predecessor facts are required.",
    "critical_errors": [],
    "gaps": []
  },
  "repair_hints": "",
  "run_id": "redacted-run",
  "stage": "published"
}
<!-- hyra:end-body -->
