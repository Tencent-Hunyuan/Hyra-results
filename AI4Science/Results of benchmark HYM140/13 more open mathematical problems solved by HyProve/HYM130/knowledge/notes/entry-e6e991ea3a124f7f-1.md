# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-e6e991ea3a124f7f)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "The construction of W, its smoothness/convexity/evenness, the whitening chain rule, and the sign-orbit argument were checked substantially. The proof is nevertheless not accepted as written because the quantitative complement estimate used immediately before (24) is not justified by the stated large-n requirements: the displayed bookkeeping on O^c undercounts the terms contributed by P^c and the other exceptional events.",
      "critical_errors": [],
      "gaps": [
        {
          "location": "Equation (21), paragraph beginning 'It remains to bound the mass outside O and the contribution K>R'",
          "issue": "Let A=P(Z'\u003cn/2), B=P(Z'>2n), C=P(S_act>2M), D=(lambda+1)e^{-H/2}, E=P(Band), and a=c/128. From (20), the contribution of P^c is A+D, and O^c also contains the events Z'>2n, S_act>2M, and Band, so union bound gives gamma(O^c)\u003c=A+B+C+D+E. The estimates actually cited in (21), namely (10), (5), and (8), yield only A+B+C\u003c3a, D\u003ca, E\u003ca, hence gamma(O^c)\u003c5a, not 4a. The prose also says P^c contributes two a-terms plus the three other events, which is five terms, while the display has four. Thus the bound gamma(O^c)\u003cc/32 used in (24) is not established as written; an additional eventual smallness requirement or a recomputation with the weaker bound is needed."
        }
      ]
    },
    "verdict": "wrong",
    "repair_hints": "Repair the complement estimate before invoking it in (24). Either enlarge N_0 by an explicitly stated eventual requirement that A+B+C+E is small enough to make gamma(O^c)\u003cc/32, or keep the stated hypotheses and replace (21) by the bound gamma(O^c)\u003c5c/128 that follows from (10), (5), and (8); then recompute (24) as 4(5c/128+c/128+c/128)=7c/32\u003cc."
  },
  "verification_report": {
    "summary": "The construction of W, its smoothness/convexity/evenness, the whitening chain rule, and the sign-orbit argument were checked substantially. The proof is nevertheless not accepted as written because the quantitative complement estimate used immediately before (24) is not justified by the stated large-n requirements: the displayed bookkeeping on O^c undercounts the terms contributed by P^c and the other exceptional events.",
    "critical_errors": [],
    "gaps": [
      {
        "location": "Equation (21), paragraph beginning 'It remains to bound the mass outside O and the contribution K>R'",
        "issue": "Let A=P(Z'\u003cn/2), B=P(Z'>2n), C=P(S_act>2M), D=(lambda+1)e^{-H/2}, E=P(Band), and a=c/128. From (20), the contribution of P^c is A+D, and O^c also contains the events Z'>2n, S_act>2M, and Band, so union bound gives gamma(O^c)\u003c=A+B+C+D+E. The estimates actually cited in (21), namely (10), (5), and (8), yield only A+B+C\u003c3a, D\u003ca, E\u003ca, hence gamma(O^c)\u003c5a, not 4a. The prose also says P^c contributes two a-terms plus the three other events, which is five terms, while the display has four. Thus the bound gamma(O^c)\u003cc/32 used in (24) is not established as written; an additional eventual smallness requirement or a recomputation with the weaker bound is needed."
      }
    ]
  },
  "repair_hints": "Repair the complement estimate before invoking it in (24). Either enlarge N_0 by an explicitly stated eventual requirement that A+B+C+E is small enough to make gamma(O^c)\u003cc/32, or keep the stated hypotheses and replace (21) by the bound gamma(O^c)\u003c5c/128 that follows from (10), (5), and (8); then recompute (24) as 4(5c/128+c/128+c/128)=7c/32\u003cc.",
  "run_id": "redacted-run",
  "stage": "verification"
}
<!-- hyra:end-body -->
