# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-d63c6aee91e64cdb)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "The support-projector argument and maximally-entangled-state argument were checked. They do establish, from the assumed identity for the chosen perturbations, that Q is positive semidefinite and that H has an ancilla compression equal to beta I + c Z_1Z_2. The stand-alone graph contradiction is also essentially available. I cannot certify the submitted statement as written: the statement/proof make claims about C014 and C006 whose formal content is absent from the trusted snapshot, and the graph section contains a false displayed compression identity. Hence the verdict is wrong, although the indicated repairs leave the core no-go argument intact.",
      "critical_errors": [
        {
          "location": "Proof, graph paragraph beginning 'With direct work edges absent and (3) holding'",
          "issue": "Using the convention stated earlier for (h_*)_{ua} (u is the first tensor factor), the equality \u003c1_a|(h_*)_{ua}|1_a> = 5I_u-5Z_u is false. The |00|,|01|,|10|,|11| diagonal is 3/2,-1,0,10, so fixing the fresh second factor to 1 gives diag(-1,10) on the work qubit, i.e. -|0>\u003c0| + 10|1>\u003c1| = (9/2)I-(11/2)Z, not 5I-5Z."
        },
        {
          "location": "Proof, final paragraph beginning 'Since strong C014 would have to provide'",
          "issue": "The inference to the falsity of strong C014, and the later claim about not refuting C006, uses the exact statement and input conventions of those conjectures. No statement or definition of C014/C006 is supplied in the trusted premise snapshot; this is an unresolved reference at the point of use, not a checked consequence of the supplied formal hypotheses."
        }
      ],
      "gaps": [
        {
          "location": "Statement, sentences beginning 'Consequently the strong conjecture C014...' and 'This does not refute C006...'",
          "issue": "Hard Prohibition P6: statement is not self-contained; the reader cannot determine the hypotheses from the statement alone."
        }
      ]
    },
    "verdict": "wrong",
    "repair_hints": "Publish the self-contained non-existence theorem only, or include the exact formal definitions of the conjectures as explicit hypotheses and avoid relying on prompt/notebook text as a mathematical source; if invoking a rational-bound version of C014, specialize explicitly to a rational admissible c (for example c equal to the alleged fixed rational coefficient or c=1). In the graph section, replace the work-to-fresh compression formula by -P_0+10P_1=(9/2)I-(11/2)Z, or omit the coefficient and use the already established fact that this compression is a diagonal one-local operator; the subsequent no-Z_1Z_2 conclusion then survives."
  },
  "verification_report": {
    "summary": "The support-projector argument and maximally-entangled-state argument were checked. They do establish, from the assumed identity for the chosen perturbations, that Q is positive semidefinite and that H has an ancilla compression equal to beta I + c Z_1Z_2. The stand-alone graph contradiction is also essentially available. I cannot certify the submitted statement as written: the statement/proof make claims about C014 and C006 whose formal content is absent from the trusted snapshot, and the graph section contains a false displayed compression identity. Hence the verdict is wrong, although the indicated repairs leave the core no-go argument intact.",
    "critical_errors": [
      {
        "location": "Proof, graph paragraph beginning 'With direct work edges absent and (3) holding'",
        "issue": "Using the convention stated earlier for (h_*)_{ua} (u is the first tensor factor), the equality \u003c1_a|(h_*)_{ua}|1_a> = 5I_u-5Z_u is false. The |00|,|01|,|10|,|11| diagonal is 3/2,-1,0,10, so fixing the fresh second factor to 1 gives diag(-1,10) on the work qubit, i.e. -|0>\u003c0| + 10|1>\u003c1| = (9/2)I-(11/2)Z, not 5I-5Z."
      },
      {
        "location": "Proof, final paragraph beginning 'Since strong C014 would have to provide'",
        "issue": "The inference to the falsity of strong C014, and the later claim about not refuting C006, uses the exact statement and input conventions of those conjectures. No statement or definition of C014/C006 is supplied in the trusted premise snapshot; this is an unresolved reference at the point of use, not a checked consequence of the supplied formal hypotheses."
      }
    ],
    "gaps": [
      {
        "location": "Statement, sentences beginning 'Consequently the strong conjecture C014...' and 'This does not refute C006...'",
        "issue": "Hard Prohibition P6: statement is not self-contained; the reader cannot determine the hypotheses from the statement alone."
      }
    ]
  },
  "repair_hints": "Publish the self-contained non-existence theorem only, or include the exact formal definitions of the conjectures as explicit hypotheses and avoid relying on prompt/notebook text as a mathematical source; if invoking a rational-bound version of C014, specialize explicitly to a rational admissible c (for example c equal to the alleged fixed rational coefficient or c=1). In the graph section, replace the work-to-fresh compression formula by -P_0+10P_1=(9/2)I-(11/2)Z, or omit the coefficient and use the already established fact that this compression is a diagonal one-local operator; the subsequent no-Z_1Z_2 conclusion then survives.",
  "run_id": "redacted-run",
  "stage": "verification"
}
<!-- hyra:end-body -->
