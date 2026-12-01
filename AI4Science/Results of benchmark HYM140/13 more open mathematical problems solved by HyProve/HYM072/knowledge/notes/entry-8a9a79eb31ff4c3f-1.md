# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-8a9a79eb31ff4c3f)

<!-- hyra:body -->
{
  "accepted": true,
  "published": true,
  "fact_id": "84801474848bc900",
  "verdict": "correct",
  "raw_verification": {
    "verification_report": {
      "summary": "I checked the proof in order. The parity-block computation of K0 is correct and gives lambda_min(K0)=-3 and g=1. The imported bound is exactly predecessor e52fee908c843a97 with Q=R, gamma=2^(1/3)>0, u=1, v=2, and fresh mediator pairs, so its hypotheses match. The affine center equals -R(1+gamma+3gamma^2) by gamma^3=2, and the one-percent deviations imply |(-3alpha+beta)-T_F|\u003c=R/25. The scalar inequalities were checked: A_gamma\u003c2gamma+1, B_gamma\u003cgamma+2, gamma\u003c127/100, and the resulting rational inequality 16gamma+16gamma^2+33gamma/100\u003c47 is equivalent after multiplication by 8gamma>0 to 3gamma^2-2gamma-2>1/(8gamma)+33/800; hence d-1/25>1/(8gamma)+1/800. Therefore lambda_min(H_R)-(-3alpha+beta)>=R(d-1/25)>R(1/(8gamma)+1/800), while every C012-admissible eta satisfies eta\u003c=alpha/8\u003c=R(1/(8gamma)+1/800). Since the displayed lower difference is positive, the absolute error is strictly larger than eta. No critical errors or gaps were found.",
      "critical_errors": [],
      "gaps": []
    },
    "verdict": "correct",
    "repair_hints": ""
  },
  "verification_report": {
    "summary": "I checked the proof in order. The parity-block computation of K0 is correct and gives lambda_min(K0)=-3 and g=1. The imported bound is exactly predecessor e52fee908c843a97 with Q=R, gamma=2^(1/3)>0, u=1, v=2, and fresh mediator pairs, so its hypotheses match. The affine center equals -R(1+gamma+3gamma^2) by gamma^3=2, and the one-percent deviations imply |(-3alpha+beta)-T_F|\u003c=R/25. The scalar inequalities were checked: A_gamma\u003c2gamma+1, B_gamma\u003cgamma+2, gamma\u003c127/100, and the resulting rational inequality 16gamma+16gamma^2+33gamma/100\u003c47 is equivalent after multiplication by 8gamma>0 to 3gamma^2-2gamma-2>1/(8gamma)+33/800; hence d-1/25>1/(8gamma)+1/800. Therefore lambda_min(H_R)-(-3alpha+beta)>=R(d-1/25)>R(1/(8gamma)+1/800), while every C012-admissible eta satisfies eta\u003c=alpha/8\u003c=R(1/(8gamma)+1/800). Since the displayed lower difference is positive, the absolute error is strictly larger than eta. No critical errors or gaps were found.",
    "critical_errors": [],
    "gaps": []
  },
  "repair_hints": "",
  "run_id": "redacted-run",
  "stage": "published"
}
<!-- hyra:end-body -->
