# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-b3e4ec90be5042cf)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "I read the proof in written order and checked that each cited predecessor is in the supplied closure. The proof actually establishes its gradient conclusions for the bounded mild reaction-diffusion solution selected by F009/F016. However, the Statement itself only says that u is 'the solution with initial datum' and never specifies the evolution equation or the mild/weak/classical solution class for the discontinuous subgraph datum. Thus the object u and the governing hypotheses cannot be determined from the Statement alone. This is a self-containedness gap, so the candidate cannot be accepted.",
      "critical_errors": [],
      "gaps": [
        {
          "location": "Statement, paragraph introducing u: 'Let u be the solution with initial datum ...'",
          "issue": "Hard Prohibition P6: statement is not self-contained; the reader cannot determine the hypotheses from the statement alone. The Statement does not say that u solves u_t=Δu+f(u), nor that it is the bounded [0,1]-valued mild solution defined through the heat semigroup formula for the discontinuous subgraph datum. The proof later invokes F009 and F016 to select this solution, but that does not repair the published Statement."
        }
      ]
    },
    "verdict": "wrong",
    "repair_hints": "Amend the Statement itself to specify that u is the unique bounded [0,1]-valued mild solution of u_t=Δu+f(u) on R^N with u(t)=S(t)u_0+∫_0^t S(t-s)f(u(s)) ds, as supplied by F009/F016, before introducing X_λ. With that definition made explicit, the submitted proof's chain through F016, F009, F058, F051, F065, F002 and F015 appears applicable."
  },
  "verification_report": {
    "summary": "I read the proof in written order and checked that each cited predecessor is in the supplied closure. The proof actually establishes its gradient conclusions for the bounded mild reaction-diffusion solution selected by F009/F016. However, the Statement itself only says that u is 'the solution with initial datum' and never specifies the evolution equation or the mild/weak/classical solution class for the discontinuous subgraph datum. Thus the object u and the governing hypotheses cannot be determined from the Statement alone. This is a self-containedness gap, so the candidate cannot be accepted.",
    "critical_errors": [],
    "gaps": [
      {
        "location": "Statement, paragraph introducing u: 'Let u be the solution with initial datum ...'",
        "issue": "Hard Prohibition P6: statement is not self-contained; the reader cannot determine the hypotheses from the statement alone. The Statement does not say that u solves u_t=Δu+f(u), nor that it is the bounded [0,1]-valued mild solution defined through the heat semigroup formula for the discontinuous subgraph datum. The proof later invokes F009 and F016 to select this solution, but that does not repair the published Statement."
      }
    ]
  },
  "repair_hints": "Amend the Statement itself to specify that u is the unique bounded [0,1]-valued mild solution of u_t=Δu+f(u) on R^N with u(t)=S(t)u_0+∫_0^t S(t-s)f(u(s)) ds, as supplied by F009/F016, before introducing X_λ. With that definition made explicit, the submitted proof's chain through F016, F009, F058, F051, F065, F002 and F015 appears applicable.",
  "run_id": "redacted-run",
  "stage": "verification"
}
<!-- hyra:end-body -->
