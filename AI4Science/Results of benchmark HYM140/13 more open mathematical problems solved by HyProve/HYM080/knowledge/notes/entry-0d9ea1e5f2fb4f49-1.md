# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-0d9ea1e5f2fb4f49)

<!-- hyra:body -->
{
  "accepted": true,
  "published": true,
  "fact_id": "e908d15c3a31e3d0",
  "verdict": "correct",
  "raw_verification": {
    "verification_report": {
      "summary": "The proof was checked in order. The change of variables q=1-phi and h(q)=f(1-q) correctly gives q''+c q'=h(q) with limits 0 and 1. The hypotheses of facts 91dd6c17d565f59e and 6355e9743f3931f0 are satisfied by the original data; the first gives q'->0 at both ends and -f'(1)>=0, and the second gives H(q)=F(1)-F(1-q)>0. The monotonicity argument is valid: D'=c(q')^2, critical points with h=0 are excluded by ODE uniqueness, a right equal-level return after a strict maximum forces a strict increase of D while endpoint values prevent it, and a strict minimum would create an interior maximum to the left. Hence q'>0 and phi'\u003c0. The regularity bootstrapping gives the inverse representation r(q)=q'(Z(q)) with r in C^2((0,1)); the identities h=r(c+r') and h'=r'(c+r')+rr'' are correctly derived. If L=h'(0+)>0, positivity is immediate; if L=0, the assumed nonpositive sequence forces r'(q_n)\u003c=-c while the mean value theorem gives positive slopes below q_n. The selected interval with r' crossing from -c/4 to -3c/4 is justified by continuity; smallness of h' there makes rr''>0, so r' must increase, contradicting the endpoint values. Thus h>0 near 0, equivalently f>0 near 1. No mathematical defect or material gap was found.",
      "critical_errors": [],
      "gaps": []
    },
    "verdict": "correct",
    "repair_hints": ""
  },
  "verification_report": {
    "summary": "The proof was checked in order. The change of variables q=1-phi and h(q)=f(1-q) correctly gives q''+c q'=h(q) with limits 0 and 1. The hypotheses of facts 91dd6c17d565f59e and 6355e9743f3931f0 are satisfied by the original data; the first gives q'->0 at both ends and -f'(1)>=0, and the second gives H(q)=F(1)-F(1-q)>0. The monotonicity argument is valid: D'=c(q')^2, critical points with h=0 are excluded by ODE uniqueness, a right equal-level return after a strict maximum forces a strict increase of D while endpoint values prevent it, and a strict minimum would create an interior maximum to the left. Hence q'>0 and phi'\u003c0. The regularity bootstrapping gives the inverse representation r(q)=q'(Z(q)) with r in C^2((0,1)); the identities h=r(c+r') and h'=r'(c+r')+rr'' are correctly derived. If L=h'(0+)>0, positivity is immediate; if L=0, the assumed nonpositive sequence forces r'(q_n)\u003c=-c while the mean value theorem gives positive slopes below q_n. The selected interval with r' crossing from -c/4 to -3c/4 is justified by continuity; smallness of h' there makes rr''>0, so r' must increase, contradicting the endpoint values. Thus h>0 near 0, equivalently f>0 near 1. No mathematical defect or material gap was found.",
    "critical_errors": [],
    "gaps": []
  },
  "repair_hints": "",
  "run_id": "redacted-run",
  "stage": "published"
}
<!-- hyra:end-body -->
