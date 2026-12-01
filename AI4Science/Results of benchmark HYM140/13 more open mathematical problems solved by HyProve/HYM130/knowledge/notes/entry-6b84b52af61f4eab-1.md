# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-6b84b52af61f4eab)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "I read the statement and proof in order. The statement is self-contained and the proof architecture is plausible, but the submitted proof is not certifiable under the supplied evidence. The only justification for concavity of phi=F^(1/d) is an uncited invocation of the Brunn-Minkowski inequality, with no supplied predecessor fact and no specific checked external theorem reference in the proof. In addition, the quantile estimate divides by s=r(v) before treating the possible case s=0 and before explicitly proving s>0 for 0\u003cv\u003c1.",
      "critical_errors": [
        {
          "location": "Paragraph following the superlevel-set inclusion, beginning The Brunn-Minkowski inequality therefore implies",
          "issue": "Hard Prohibition P5: vague gesture at classical result without specific citation. The proof needs the Brunn-Minkowski inequality for compact convex superlevel sets, but the trusted snapshot contains no predecessor proving it and the proof supplies no specific external paper/theorem/arXiv reference. This step is the sole justification for concavity of phi, on which the rest of the argument depends."
        }
      ],
      "gaps": [
        {
          "location": "Paragraph beginning Fix v in (0,1] and put s=r(v)",
          "issue": "The argument uses t/s and derives r(v)\u003c=a/A_d(v) for every v in (0,1], but s=r(v) can be zero: for example, if min_D h=0, then r(1)=0. The proof also omits the needed justification that r(v)>0 for 0\u003cv\u003c1 before division. A separate trivial case s=0 must be given, and for 0\u003cv\u003c1 positivity should be derived explicitly from the already-asserted concavity of phi, phi(0)=1, and monotonicity."
        }
      ]
    },
    "verdict": "wrong",
    "repair_hints": "Replace the Brunn-Minkowski gesture with an approved signed fact or a specific checked external theorem citation whose hypotheses match compact subsets of R^d and this convex combination, or include a proof of the needed inequality. Then repair the quantile step: handle r(v)=0 separately (or work almost everywhere and state so), define/extend F consistently for s>H if distribution identities are stated for all s>=0, and explicitly establish r(v)>0 for 0\u003cv\u003c1 before dividing by r(v)."
  },
  "verification_report": {
    "summary": "I read the statement and proof in order. The statement is self-contained and the proof architecture is plausible, but the submitted proof is not certifiable under the supplied evidence. The only justification for concavity of phi=F^(1/d) is an uncited invocation of the Brunn-Minkowski inequality, with no supplied predecessor fact and no specific checked external theorem reference in the proof. In addition, the quantile estimate divides by s=r(v) before treating the possible case s=0 and before explicitly proving s>0 for 0\u003cv\u003c1.",
    "critical_errors": [
      {
        "location": "Paragraph following the superlevel-set inclusion, beginning The Brunn-Minkowski inequality therefore implies",
        "issue": "Hard Prohibition P5: vague gesture at classical result without specific citation. The proof needs the Brunn-Minkowski inequality for compact convex superlevel sets, but the trusted snapshot contains no predecessor proving it and the proof supplies no specific external paper/theorem/arXiv reference. This step is the sole justification for concavity of phi, on which the rest of the argument depends."
      }
    ],
    "gaps": [
      {
        "location": "Paragraph beginning Fix v in (0,1] and put s=r(v)",
        "issue": "The argument uses t/s and derives r(v)\u003c=a/A_d(v) for every v in (0,1], but s=r(v) can be zero: for example, if min_D h=0, then r(1)=0. The proof also omits the needed justification that r(v)>0 for 0\u003cv\u003c1 before division. A separate trivial case s=0 must be given, and for 0\u003cv\u003c1 positivity should be derived explicitly from the already-asserted concavity of phi, phi(0)=1, and monotonicity."
      }
    ]
  },
  "repair_hints": "Replace the Brunn-Minkowski gesture with an approved signed fact or a specific checked external theorem citation whose hypotheses match compact subsets of R^d and this convex combination, or include a proof of the needed inequality. Then repair the quantile step: handle r(v)=0 separately (or work almost everywhere and state so), define/extend F consistently for s>H if distribution identities are stated for all s>=0, and explicitly establish r(v)>0 for 0\u003cv\u003c1 before dividing by r(v).",
  "run_id": "redacted-run",
  "stage": "verification"
}
<!-- hyra:end-body -->
