# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-f50eefc0aaa94f1f)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "I checked the statement scope, predecessor applications and the displayed estimates. The F054 reduction and most quantitative bounds are applicable. However the high-field branch uses a strict lower bound for an energy difference that does not follow from the variational upper bound used to obtain it; at R=0 it is outright false. Since this strict comparison supplies the margin after the R-dependent loss, the proof as written does not establish the target for all allowed R.",
      "critical_errors": [
        {
          "location": "High-field branch x >= x0, immediately after the empty-port variational estimate: the assertion for the empty-port energy, E_empty \u003c= -2xL+R e_00 \u003c -2xL-R/3, and the next displayed line E_{A_u}-E_empty > L r_1(x)+R(e_min-e_00).",
          "issue": "From E_{A_u} >= A0 := L r_1(x)-2xL+R e_min and E_empty \u003c= B0 := -2xL+R e_00 one may infer only E_{A_u}-E_empty >= A0-B0, not > A0-B0; the trial vector gives an upper bound on E_empty, and no strict inequality below B0 is established. Moreover B0 \u003c -2xL-R/3 is false when R=0, although R=0 is allowed. Indeed for R=0 the ideal Hamiltonians reduce to the pure field, so E_empty=-2xL and E_{A_u}=L r_1(x)-2xL, giving equality E_{A_u}-E_empty=L r_1(x), contradicting the displayed strict inequality. The subsequent high-field contradiction depends on this unjustified strictness plus R \u003c= L/1000."
        }
      ],
      "gaps": []
    },
    "verdict": "wrong",
    "repair_hints": "Repair the high-field branch by using non-strict inequalities and keep strictness from the numeric margin. For example, E_empty \u003c= -2xL+R e_00 \u003c= -2xL-R/3 with \u003c= (valid for R=0 as equality in the second step) gives E_{A_u}-E_empty >= L r_1(x)+R(e_min+1/3) >= L r_1(x)-4R. Then x >= x0 and R \u003c= L/1000 imply E_{A_u}-E_empty >= L(r_1(x0)-1/250); inequality (9) makes this strictly larger than the bound L(5-sqrt(65))/4 forced by (5), so the contradiction still follows. Alternatively, replace the disputed '>' by '>=' and handle the R=0 boundary explicitly while noting e_min-e_00 >= -4."
  },
  "verification_report": {
    "summary": "I checked the statement scope, predecessor applications and the displayed estimates. The F054 reduction and most quantitative bounds are applicable. However the high-field branch uses a strict lower bound for an energy difference that does not follow from the variational upper bound used to obtain it; at R=0 it is outright false. Since this strict comparison supplies the margin after the R-dependent loss, the proof as written does not establish the target for all allowed R.",
    "critical_errors": [
      {
        "location": "High-field branch x >= x0, immediately after the empty-port variational estimate: the assertion for the empty-port energy, E_empty \u003c= -2xL+R e_00 \u003c -2xL-R/3, and the next displayed line E_{A_u}-E_empty > L r_1(x)+R(e_min-e_00).",
        "issue": "From E_{A_u} >= A0 := L r_1(x)-2xL+R e_min and E_empty \u003c= B0 := -2xL+R e_00 one may infer only E_{A_u}-E_empty >= A0-B0, not > A0-B0; the trial vector gives an upper bound on E_empty, and no strict inequality below B0 is established. Moreover B0 \u003c -2xL-R/3 is false when R=0, although R=0 is allowed. Indeed for R=0 the ideal Hamiltonians reduce to the pure field, so E_empty=-2xL and E_{A_u}=L r_1(x)-2xL, giving equality E_{A_u}-E_empty=L r_1(x), contradicting the displayed strict inequality. The subsequent high-field contradiction depends on this unjustified strictness plus R \u003c= L/1000."
      }
    ],
    "gaps": []
  },
  "repair_hints": "Repair the high-field branch by using non-strict inequalities and keep strictness from the numeric margin. For example, E_empty \u003c= -2xL+R e_00 \u003c= -2xL-R/3 with \u003c= (valid for R=0 as equality in the second step) gives E_{A_u}-E_empty >= L r_1(x)+R(e_min+1/3) >= L r_1(x)-4R. Then x >= x0 and R \u003c= L/1000 imply E_{A_u}-E_empty >= L(r_1(x0)-1/250); inequality (9) makes this strictly larger than the bound L(5-sqrt(65))/4 forced by (5), so the contradiction still follows. Alternatively, replace the disputed '>' by '>=' and handle the R=0 boundary explicitly while noting e_min-e_00 >= -4.",
  "run_id": "redacted-run",
  "stage": "verification"
}
<!-- hyra:end-body -->
