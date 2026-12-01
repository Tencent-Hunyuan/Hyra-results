# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-b01fccfa041a4646)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "I checked the construction, the F009/F017/F028/F014 predecessor hypotheses, the comparison estimate (1), the semigroup decompositions, and the eventual estimates leading to divergence of the vertical-derivative summand. Those later estimates work for large t after adding a missing time restriction to kernel inequality (5). However, (5) is stated with insufficient hypotheses and is false as written, so the submitted proof cannot be accepted as an entire Markdown proof. Setting H(r)=Phi_*(r)/phi_*(r), the inequality in (5) divided by its exponential factor is H(a/sqrt(2t))/H((a+c)/sqrt(2t)). Take t=1/200, a=1/10, c=1, so the stated assumptions hold and the arguments of H are 1 and 11. The Mills bounds quoted in the proof give H(1)>=1/2 and H(11)\u003c=1/11, hence H(1)/H(11)>=11/2>4, contradicting the asserted constant 4. This defect is local to the overbroad auxiliary claim: all uses of (5) occur after t has been chosen large, where the inequality is valid after adding t>=1/2 (indeed then the polynomial Mills factor is at most 3). No predecessor defect was found.",
      "critical_errors": [
        {
          "location": "Kernel inequality (5), immediately after display (4)",
          "issue": "As stated for every t>0 with only a>=sqrt(2t) and 0\u003c=c\u003c=1, the inequality P_t(a)/P_t(a+c)\u003c=4 exp(ac/(2t)+c^2/(4t)) is false. With H=Phi_*/phi_*, its normalized form is H(a/sqrt(2t))/H((a+c)/sqrt(2t))\u003c=4. At t=1/200, a=1/10, c=1 the normalized left side is H(1)/H(11); the Mills bounds stated by the author yield H(1)>=1/2 and H(11)\u003c=1/11, so the left side is at least 11/2>4. The derivation omits a condition ensuring (a+c)/sqrt(2t)\u003c=2a/sqrt(2t), such as c\u003c=a; t>=1/2 suffices with the other assumptions."
        }
      ],
      "gaps": []
    },
    "verdict": "wrong",
    "repair_hints": "Restrict display (5) to the regime actually used. For example, add t>=1/2: writing r=a/sqrt(2t) and r'=(a+c)/sqrt(2t), one then has r>=1 and r'\u003c=2r; the quoted Mills bounds give the prefactor (1+r'^2)/(rr')=r'/r+1/(rr')\u003c=3\u003c4. This validates (5) for all sufficiently large t without changing the later proof. Alternatively add the exact condition a>=c, which also holds at every later use, and include the displayed bound for the prefactor explicitly."
  },
  "verification_report": {
    "summary": "I checked the construction, the F009/F017/F028/F014 predecessor hypotheses, the comparison estimate (1), the semigroup decompositions, and the eventual estimates leading to divergence of the vertical-derivative summand. Those later estimates work for large t after adding a missing time restriction to kernel inequality (5). However, (5) is stated with insufficient hypotheses and is false as written, so the submitted proof cannot be accepted as an entire Markdown proof. Setting H(r)=Phi_*(r)/phi_*(r), the inequality in (5) divided by its exponential factor is H(a/sqrt(2t))/H((a+c)/sqrt(2t)). Take t=1/200, a=1/10, c=1, so the stated assumptions hold and the arguments of H are 1 and 11. The Mills bounds quoted in the proof give H(1)>=1/2 and H(11)\u003c=1/11, hence H(1)/H(11)>=11/2>4, contradicting the asserted constant 4. This defect is local to the overbroad auxiliary claim: all uses of (5) occur after t has been chosen large, where the inequality is valid after adding t>=1/2 (indeed then the polynomial Mills factor is at most 3). No predecessor defect was found.",
    "critical_errors": [
      {
        "location": "Kernel inequality (5), immediately after display (4)",
        "issue": "As stated for every t>0 with only a>=sqrt(2t) and 0\u003c=c\u003c=1, the inequality P_t(a)/P_t(a+c)\u003c=4 exp(ac/(2t)+c^2/(4t)) is false. With H=Phi_*/phi_*, its normalized form is H(a/sqrt(2t))/H((a+c)/sqrt(2t))\u003c=4. At t=1/200, a=1/10, c=1 the normalized left side is H(1)/H(11); the Mills bounds stated by the author yield H(1)>=1/2 and H(11)\u003c=1/11, so the left side is at least 11/2>4. The derivation omits a condition ensuring (a+c)/sqrt(2t)\u003c=2a/sqrt(2t), such as c\u003c=a; t>=1/2 suffices with the other assumptions."
      }
    ],
    "gaps": []
  },
  "repair_hints": "Restrict display (5) to the regime actually used. For example, add t>=1/2: writing r=a/sqrt(2t) and r'=(a+c)/sqrt(2t), one then has r>=1 and r'\u003c=2r; the quoted Mills bounds give the prefactor (1+r'^2)/(rr')=r'/r+1/(rr')\u003c=3\u003c4. This validates (5) for all sufficiently large t without changing the later proof. Alternatively add the exact condition a>=c, which also holds at every later use, and include the displayed bound for the prefactor explicitly.",
  "run_id": "redacted-run",
  "stage": "verification"
}
<!-- hyra:end-body -->
