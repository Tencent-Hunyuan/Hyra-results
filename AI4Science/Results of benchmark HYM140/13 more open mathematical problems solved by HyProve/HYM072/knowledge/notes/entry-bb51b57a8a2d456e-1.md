# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-bb51b57a8a2d456e)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "I checked the coordinate change, sector decomposition, explicit branch projector, two-branch contraction, pairing argument, support grouping and variational upper bound. The core estimates are mathematically repairable, but the submitted statement/proof is not acceptable as written: the general clause reuses n for the vertex set after n has been defined as a scalar in (0,1), and two proof steps as written are inaccurate or incomplete. Therefore the candidate fails the zero-finding rule.",
      "critical_errors": [
        {
          "location": "Section 1, paragraph beginning 'The normalized ground vector is explicit.'",
          "issue": "With the standard Pauli convention used in the statement (X flips and Z is diagonal), the positive vector (T0,T1)=(1−n,1+n) is not a ground vector of 2γX−Z; that ground vector has component ratio −n. The displayed positive vector is a ground vector of 2γZ−X. Likewise (W0,W1) is not a ground vector of γX−2Z under the same convention; it is a ground vector of γZ−2X. The Fourier transforms, not the displayed vectors themselves, give the stated eigenvectors of the X−Z forms."
        }
      ],
      "gaps": [
        {
          "location": "Statement, general C012-list paragraph: '... on work vertices [n] ...'.",
          "issue": "Hard Prohibition P6: statement is not self-contained; the reader cannot determine the hypotheses from the statement alone. The symbol n was already fixed as n=(A−1)/(2γ) with 0\u003cn\u003c1, so it cannot simultaneously denote the integer size of a vertex set [n]. A new vertex-count parameter is needed."
        },
        {
          "location": "Section 1, paragraph after the displayed one-branch eigenvalue sets.",
          "issue": "The list of gaps above ε is incomplete. For example the block {±A±B} also gives gap 2A, and the block {±1±B} also gives gap A+1; other positive combinations are omitted. Although these omitted values are larger than Δ, the proof of the 'full' one-branch spectral gap (6) should say so explicitly or compare all eigenvalue differences."
        }
      ]
    },
    "verdict": "wrong",
    "repair_hints": "Rename the number of work vertices in the general clause, e.g. use [N], so that it is distinct from the scalar n=(A−1)/(2γ). Correct the eigenvector wording: in the original computational coordinates the displayed positive T and W vectors diagonalize 2γZ−X and γZ−2X, while their Fourier transforms diagonalize 2γX−Z and γX−2Z. Finally, in the derivation of (6), check all eigenvalue gaps or explicitly state why omitted gaps such as 2A and A+1 exceed Δ. After these repairs, the same algebraic route can be rechecked for publication."
  },
  "verification_report": {
    "summary": "I checked the coordinate change, sector decomposition, explicit branch projector, two-branch contraction, pairing argument, support grouping and variational upper bound. The core estimates are mathematically repairable, but the submitted statement/proof is not acceptable as written: the general clause reuses n for the vertex set after n has been defined as a scalar in (0,1), and two proof steps as written are inaccurate or incomplete. Therefore the candidate fails the zero-finding rule.",
    "critical_errors": [
      {
        "location": "Section 1, paragraph beginning 'The normalized ground vector is explicit.'",
        "issue": "With the standard Pauli convention used in the statement (X flips and Z is diagonal), the positive vector (T0,T1)=(1−n,1+n) is not a ground vector of 2γX−Z; that ground vector has component ratio −n. The displayed positive vector is a ground vector of 2γZ−X. Likewise (W0,W1) is not a ground vector of γX−2Z under the same convention; it is a ground vector of γZ−2X. The Fourier transforms, not the displayed vectors themselves, give the stated eigenvectors of the X−Z forms."
      }
    ],
    "gaps": [
      {
        "location": "Statement, general C012-list paragraph: '... on work vertices [n] ...'.",
        "issue": "Hard Prohibition P6: statement is not self-contained; the reader cannot determine the hypotheses from the statement alone. The symbol n was already fixed as n=(A−1)/(2γ) with 0\u003cn\u003c1, so it cannot simultaneously denote the integer size of a vertex set [n]. A new vertex-count parameter is needed."
      },
      {
        "location": "Section 1, paragraph after the displayed one-branch eigenvalue sets.",
        "issue": "The list of gaps above ε is incomplete. For example the block {±A±B} also gives gap 2A, and the block {±1±B} also gives gap A+1; other positive combinations are omitted. Although these omitted values are larger than Δ, the proof of the 'full' one-branch spectral gap (6) should say so explicitly or compare all eigenvalue differences."
      }
    ]
  },
  "repair_hints": "Rename the number of work vertices in the general clause, e.g. use [N], so that it is distinct from the scalar n=(A−1)/(2γ). Correct the eigenvector wording: in the original computational coordinates the displayed positive T and W vectors diagonalize 2γZ−X and γZ−2X, while their Fourier transforms diagonalize 2γX−Z and γX−2Z. Finally, in the derivation of (6), check all eigenvalue gaps or explicitly state why omitted gaps such as 2A and A+1 exceed Δ. After these repairs, the same algebraic route can be rechecked for publication.",
  "run_id": "redacted-run",
  "stage": "verification"
}
<!-- hyra:end-body -->
