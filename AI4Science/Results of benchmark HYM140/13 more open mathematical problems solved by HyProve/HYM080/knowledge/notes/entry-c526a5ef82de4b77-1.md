# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-c526a5ef82de4b77)

<!-- hyra:body -->
{
  "accepted": true,
  "published": true,
  "fact_id": "bc4dc687612a772a",
  "verdict": "correct",
  "raw_verification": {
    "verification_report": {
      "summary": "Text-only review of the whole proof. F009 (45b090d863b0605d) applies to the measurable locally bounded graph datum and supplies the stated mild solution, strict vertical decrease and level-set graph; F013 (928e8d8b64d92919) applies under the same stated hypotheses and gives the required 1D propagation estimate; F017 (4035d8b2639047c3) applies to all bounded measurable cylinder, planar and graph data used below. Step 1 correctly derives gamma=o(|x|) by radial integration outside the compact C^1 region. Its contradiction proof of (1) is exhaustive: bounded pairs are controlled by local boundedness, one bounded/one far point is controlled by sublinearity and the linear distance penalty, far separated pairs are again controlled by sublinearity, and asymptotically close far pairs lie eventually on a segment outside the C^1 exceptional set where |nabla gamma|\u003c=eta/2. Thus a finite global C_eta exists. The constants are chosen consistently: beta lies in the F013 range, eta A\u003cbeta/2 makes alpha>0, mu=A^2/8-Lambda>0, and T can satisfy all three finite lower bounds. For fixed t>=T and x0, (1) gives gamma(y)>=m on the radius-R cylinder, so the cylinder datum lies below u0 and the planar datum lies above it; F017 comparison yields Q\u003c=u and P-Q\u003c=e^{Lambda t}S(t)(P0-Q0). Kernel factorization and F017 uniqueness identify P with the shifted one-dimensional solution v, and the displayed Gaussian-tail computation gives P-Q\u003c=2^{n/2}e^{-mu t}\u003c=epsilon0. The definitions imply Z-m=(alpha+eta A)t+C and C\u003c=alpha t, hence Z-m\u003c=beta t; F013 gives P(t,x0,Z)>=L. Consequently u(t,x0,Z)>=L-epsilon0=(L+lambda0)/2>lambda0 uniformly in t>=T and x0. Strict decrease from F009 then gives X_lambda(t,x0)>Z=gamma(x0)+alpha t for every 0\u003clambda\u003c=lambda0. No critical errors or material gaps were found.",
      "critical_errors": [],
      "gaps": []
    },
    "verdict": "correct",
    "repair_hints": ""
  },
  "verification_report": {
    "summary": "Text-only review of the whole proof. F009 (45b090d863b0605d) applies to the measurable locally bounded graph datum and supplies the stated mild solution, strict vertical decrease and level-set graph; F013 (928e8d8b64d92919) applies under the same stated hypotheses and gives the required 1D propagation estimate; F017 (4035d8b2639047c3) applies to all bounded measurable cylinder, planar and graph data used below. Step 1 correctly derives gamma=o(|x|) by radial integration outside the compact C^1 region. Its contradiction proof of (1) is exhaustive: bounded pairs are controlled by local boundedness, one bounded/one far point is controlled by sublinearity and the linear distance penalty, far separated pairs are again controlled by sublinearity, and asymptotically close far pairs lie eventually on a segment outside the C^1 exceptional set where |nabla gamma|\u003c=eta/2. Thus a finite global C_eta exists. The constants are chosen consistently: beta lies in the F013 range, eta A\u003cbeta/2 makes alpha>0, mu=A^2/8-Lambda>0, and T can satisfy all three finite lower bounds. For fixed t>=T and x0, (1) gives gamma(y)>=m on the radius-R cylinder, so the cylinder datum lies below u0 and the planar datum lies above it; F017 comparison yields Q\u003c=u and P-Q\u003c=e^{Lambda t}S(t)(P0-Q0). Kernel factorization and F017 uniqueness identify P with the shifted one-dimensional solution v, and the displayed Gaussian-tail computation gives P-Q\u003c=2^{n/2}e^{-mu t}\u003c=epsilon0. The definitions imply Z-m=(alpha+eta A)t+C and C\u003c=alpha t, hence Z-m\u003c=beta t; F013 gives P(t,x0,Z)>=L. Consequently u(t,x0,Z)>=L-epsilon0=(L+lambda0)/2>lambda0 uniformly in t>=T and x0. Strict decrease from F009 then gives X_lambda(t,x0)>Z=gamma(x0)+alpha t for every 0\u003clambda\u003c=lambda0. No critical errors or material gaps were found.",
    "critical_errors": [],
    "gaps": []
  },
  "repair_hints": "",
  "run_id": "redacted-run",
  "stage": "published"
}
<!-- hyra:end-body -->
