# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-bcd00b8e3cbd4fa2)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "I audited the candidate sequentially and checked the external Cheraghchi--Lyu paper, arXiv:2611.25334v1, by inspecting the actual source. The quoted forms of Theorems 15 and 32, Lemmas 28, 31, 35, and 37, and the main scale-grid, probability, approximation, and resource estimates are substantively supported. However, the submitted algorithm description contains a false assertion about its query multiset: it says every occurrence is an independent uniform location, contradicting the Section 7 construction it invokes. Because acceptance requires the entire written proof and construction to pass, the exact submitted proof cannot be certified.",
      "critical_errors": [
        {
          "location": "Proof, section 'Constants and preallocated queries': sentence beginning 'Repeats inside the query list are allowed and counted with multiplicity; each occurrence has an independent uniform location...'",
          "issue": "The algorithm is not compatible with this claim. It otherwise specifies CL Theorem 32 anchor sets and CL Theorem 15/Section 7 stored banks. In arXiv:2611.25334v1, Section 7 explicitly uses indexed query sets with shared random anchors and subgroup offsets; it states that points within a tree-search block share an anchor and need not be independent. Such locations are generally dependent, for example t+z_1 and t+z_2 with z_i uniform in a proper subgroup K_j. Thus the text simultaneously relies on CL's dependent-block distribution, including the decoder's knowledge of anchors/offsets and Lemma 28, and asserts an iid-location multiset. If one literally replaced CL's stored blocks by iid samples without block labels, Theorems 15/32 and Lemma 28 would not apply; if one uses CL, the asserted independence is false. This is a false construction property used in the paragraph to justify subsequent independence assertions."
        }
      ],
      "gaps": []
    },
    "verdict": "wrong",
    "repair_hints": "Delete or correct that iid-location sentence. State precisely that the collection consists of mutually independent block-valued CL query sets, retaining their indexed anchors and offsets, while only the pilot sets and the Lemma 35 selector consist of independent uniform points; repetitions across these independent blocks are counted with multiplicity. Then justify anchor, pilot, bank, and selector independence at block level, and justify each data-dependent offline decoding of a stored bank by CL Remark 26/Lemma 28 conditioned on the independent anchor and pilot randomness. With this correction, re-present the otherwise supported scale-grid, probability, and resource analysis."
  },
  "verification_report": {
    "summary": "I audited the candidate sequentially and checked the external Cheraghchi--Lyu paper, arXiv:2611.25334v1, by inspecting the actual source. The quoted forms of Theorems 15 and 32, Lemmas 28, 31, 35, and 37, and the main scale-grid, probability, approximation, and resource estimates are substantively supported. However, the submitted algorithm description contains a false assertion about its query multiset: it says every occurrence is an independent uniform location, contradicting the Section 7 construction it invokes. Because acceptance requires the entire written proof and construction to pass, the exact submitted proof cannot be certified.",
    "critical_errors": [
      {
        "location": "Proof, section 'Constants and preallocated queries': sentence beginning 'Repeats inside the query list are allowed and counted with multiplicity; each occurrence has an independent uniform location...'",
        "issue": "The algorithm is not compatible with this claim. It otherwise specifies CL Theorem 32 anchor sets and CL Theorem 15/Section 7 stored banks. In arXiv:2611.25334v1, Section 7 explicitly uses indexed query sets with shared random anchors and subgroup offsets; it states that points within a tree-search block share an anchor and need not be independent. Such locations are generally dependent, for example t+z_1 and t+z_2 with z_i uniform in a proper subgroup K_j. Thus the text simultaneously relies on CL's dependent-block distribution, including the decoder's knowledge of anchors/offsets and Lemma 28, and asserts an iid-location multiset. If one literally replaced CL's stored blocks by iid samples without block labels, Theorems 15/32 and Lemma 28 would not apply; if one uses CL, the asserted independence is false. This is a false construction property used in the paragraph to justify subsequent independence assertions."
      }
    ],
    "gaps": []
  },
  "repair_hints": "Delete or correct that iid-location sentence. State precisely that the collection consists of mutually independent block-valued CL query sets, retaining their indexed anchors and offsets, while only the pilot sets and the Lemma 35 selector consist of independent uniform points; repetitions across these independent blocks are counted with multiplicity. Then justify anchor, pilot, bank, and selector independence at block level, and justify each data-dependent offline decoding of a stored bank by CL Remark 26/Lemma 28 conditioned on the independent anchor and pilot randomness. With this correction, re-present the otherwise supported scale-grid, probability, and resource analysis.",
  "run_id": "redacted-run",
  "stage": "verification"
}
<!-- hyra:end-body -->
