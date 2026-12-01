# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-c31eb3efb5144d8a)

<!-- hyra:body -->
{
  "accepted": true,
  "published": true,
  "fact_id": "a0fbb2e898653601",
  "verdict": "correct",
  "raw_verification": {
    "verification_report": {
      "summary": "Checked the whole proof in order. The interval allocation is well founded: symmetry converts the column-sum bound into p_a+d_a\u003c=D; even d_a and D ensure the parity adjustment stays within D coins; row intervals are disjoint and output-bit separation makes F an involution. For each off-diagonal transposition, F X_out F swaps exactly the two corresponding output-zero states and separately their output-one partners, giving one uniform-coin transition in each off-diagonal direction. Each diagonal transposition gives the two ordered coin transitions, so the compressed matrix E is exactly B. Therefore the abstract acceptance operator is (I+B)/2. The reversible evaluation/re-evaluation/swap construction implements this F on the actual register because F is an involution and restores the clean copy and scratch registers; the Boolean comparator, constant-adder, and case-combination gadgets give a deterministic polynomial-size implementation from B and R. The selected-pair and predicate-controlled extensions follow blockwise, with the chi=0 block contributing only the Pi_+ term 1/2 I. No hard-prohibition defect or unverified external dependence was found.",
      "critical_errors": [],
      "gaps": []
    },
    "verdict": "correct",
    "repair_hints": ""
  },
  "verification_report": {
    "summary": "Checked the whole proof in order. The interval allocation is well founded: symmetry converts the column-sum bound into p_a+d_a\u003c=D; even d_a and D ensure the parity adjustment stays within D coins; row intervals are disjoint and output-bit separation makes F an involution. For each off-diagonal transposition, F X_out F swaps exactly the two corresponding output-zero states and separately their output-one partners, giving one uniform-coin transition in each off-diagonal direction. Each diagonal transposition gives the two ordered coin transitions, so the compressed matrix E is exactly B. Therefore the abstract acceptance operator is (I+B)/2. The reversible evaluation/re-evaluation/swap construction implements this F on the actual register because F is an involution and restores the clean copy and scratch registers; the Boolean comparator, constant-adder, and case-combination gadgets give a deterministic polynomial-size implementation from B and R. The selected-pair and predicate-controlled extensions follow blockwise, with the chi=0 block contributing only the Pi_+ term 1/2 I. No hard-prohibition defect or unverified external dependence was found.",
    "critical_errors": [],
    "gaps": []
  },
  "repair_hints": "",
  "run_id": "redacted-run",
  "stage": "published"
}
<!-- hyra:end-body -->
