# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-eee02988b15f4a1c)

<!-- hyra:body -->
{
  "accepted": true,
  "published": true,
  "fact_id": "2ae3c8b63a8137b6",
  "verdict": "correct",
  "raw_verification": {
    "verification_report": {
      "summary": "I checked the two endpoint invariants and their use to obtain equation (1), including S=W and positivity. The duration inequalities are valid for the absolutely continuous coordinate functions: restricted to the relevant level intervals the positive-variation/area-formula argument applies, equivalently d/dt log tan(y/2)=cos x\u003c=1 and d/dt log tan(x/2)=-cos y\u003c=1 with the relevant coordinate confined to (0,pi). The Taylor estimates with a uniform constant on 0\u003ct\u003ctheta are elementary and give (4). Equation (1) and sin t >= t(1-O(theta^2)) yield R_0\u003c=epsilon*pi*(1+O(theta^2)); the parametrization by S=W gives P\u003c=R_0^2/4, hence P\u003c=epsilon^2*pi^2/4*(1+O(theta^2)) after enlarging the harmless constant. Substitution gives Sigma>=2L+log(64/pi^2)-O(theta^2)=2L+b-O(theta^2), so for any rho>0 a sufficiently small theta_0 and epsilon_0=1 prove the asserted lower bound. Since b-a=2 log(4/pi)>0, taking rho=(b-a)/2 contradicts any hypothesized upper bound 2L+a+K*epsilon^beta along a sequence with epsilon_n->0 and theta_n->0. The final label 'C004' is descriptive; the needed comparison is explicitly established from the definitions of a and b.",
      "critical_errors": [],
      "gaps": []
    },
    "verdict": "correct",
    "repair_hints": ""
  },
  "verification_report": {
    "summary": "I checked the two endpoint invariants and their use to obtain equation (1), including S=W and positivity. The duration inequalities are valid for the absolutely continuous coordinate functions: restricted to the relevant level intervals the positive-variation/area-formula argument applies, equivalently d/dt log tan(y/2)=cos x\u003c=1 and d/dt log tan(x/2)=-cos y\u003c=1 with the relevant coordinate confined to (0,pi). The Taylor estimates with a uniform constant on 0\u003ct\u003ctheta are elementary and give (4). Equation (1) and sin t >= t(1-O(theta^2)) yield R_0\u003c=epsilon*pi*(1+O(theta^2)); the parametrization by S=W gives P\u003c=R_0^2/4, hence P\u003c=epsilon^2*pi^2/4*(1+O(theta^2)) after enlarging the harmless constant. Substitution gives Sigma>=2L+log(64/pi^2)-O(theta^2)=2L+b-O(theta^2), so for any rho>0 a sufficiently small theta_0 and epsilon_0=1 prove the asserted lower bound. Since b-a=2 log(4/pi)>0, taking rho=(b-a)/2 contradicts any hypothesized upper bound 2L+a+K*epsilon^beta along a sequence with epsilon_n->0 and theta_n->0. The final label 'C004' is descriptive; the needed comparison is explicitly established from the definitions of a and b.",
    "critical_errors": [],
    "gaps": []
  },
  "repair_hints": "",
  "run_id": "redacted-run",
  "stage": "published"
}
<!-- hyra:end-body -->
