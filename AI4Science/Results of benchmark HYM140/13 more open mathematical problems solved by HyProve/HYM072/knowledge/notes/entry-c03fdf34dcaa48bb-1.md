# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-c03fdf34dcaa48bb)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "The submitted statement cannot be certified as written. It first fixes a=ceil(k/2) and b=k-a, so a>=b for every k>=2; it then uses the same names for instance thresholds and imposes a\u003cb with g=b-a>0. The proof silently switches to a_in,b_in for input thresholds and a_out,b_out for output thresholds. Thus the proof addresses a different disambiguated claim, not the candidate statement; under the literal target definition obtained 'in the same way', the displayed output thresholds would also not be authorized. This notation/promise mismatch prevents acceptance.",
      "critical_errors": [],
      "gaps": [
        {
          "location": "Statement, first paragraph and definition of StoqLH_k(P_B,P_G)",
          "issue": "Hard Prohibition P6: statement is not self-contained; the reader cannot determine the hypotheses from the statement alone. The symbols a,b are first bound to ceil(k/2) and k-a (floor(k/2)), then reused as instance thresholds promised to satisfy a\u003cb and g=b-a>=1/P_G(N). For k>=2 this is impossible under the first binding. Consequently the proof's definitions of a_in,b_in and of K via g=b_in-a_in are absent from the candidate statement, and the target's permitted thresholds are likewise ambiguous."
        }
      ]
    },
    "verdict": "wrong",
    "repair_hints": "Rename the locality split parameters, for example alpha:=ceil(k/2), beta:=k-alpha, k':=alpha+1, and state separately that an instance supplies rational thresholds A,B with A\u003cB and B-A>=1/P_G(N). Define StoqLH_k' with instance-supplied thresholds as well, so that the constructed a_out,b_out are legal target thresholds. If instead thresholds are intended to be fixed by locality, choose values satisfying A\u003cB and redo the reduction; the current fixed choice does not. Then resubmit the proof with every occurrence of these symbols disambiguated."
  },
  "verification_report": {
    "summary": "The submitted statement cannot be certified as written. It first fixes a=ceil(k/2) and b=k-a, so a>=b for every k>=2; it then uses the same names for instance thresholds and imposes a\u003cb with g=b-a>0. The proof silently switches to a_in,b_in for input thresholds and a_out,b_out for output thresholds. Thus the proof addresses a different disambiguated claim, not the candidate statement; under the literal target definition obtained 'in the same way', the displayed output thresholds would also not be authorized. This notation/promise mismatch prevents acceptance.",
    "critical_errors": [],
    "gaps": [
      {
        "location": "Statement, first paragraph and definition of StoqLH_k(P_B,P_G)",
        "issue": "Hard Prohibition P6: statement is not self-contained; the reader cannot determine the hypotheses from the statement alone. The symbols a,b are first bound to ceil(k/2) and k-a (floor(k/2)), then reused as instance thresholds promised to satisfy a\u003cb and g=b-a>=1/P_G(N). For k>=2 this is impossible under the first binding. Consequently the proof's definitions of a_in,b_in and of K via g=b_in-a_in are absent from the candidate statement, and the target's permitted thresholds are likewise ambiguous."
      }
    ]
  },
  "repair_hints": "Rename the locality split parameters, for example alpha:=ceil(k/2), beta:=k-alpha, k':=alpha+1, and state separately that an instance supplies rational thresholds A,B with A\u003cB and B-A>=1/P_G(N). Define StoqLH_k' with instance-supplied thresholds as well, so that the constructed a_out,b_out are legal target thresholds. If instead thresholds are intended to be fixed by locality, choose values satisfying A\u003cB and redo the reduction; the current fixed choice does not. Then resubmit the proof with every occurrence of these symbols disambiguated.",
  "run_id": "redacted-run",
  "stage": "verification"
}
<!-- hyra:end-body -->
