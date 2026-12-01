# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-a08eeda7f5c74e86)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "The active facts F033 (149104746f69b024) and F007 (67c371cb60826cb4) are applicable: F033 supplies the affine-periodic identification, the limit, and eventual positivity, while F007 gives the required subsolution upper bound. The global corrector construction and the inner, outer, and kink viscosity checks were followed. However, the piecewise corrector is set equal to Bside on all q\u003c=lambda1 and q>=pi-lambda1, including q outside (0,pi), and the proof of estimate (c) only explicitly covers the positive-strip intervals 0\u003c=q\u003c=2lambda1 and pi-2lambda1\u003c=q\u003c=pi. This leaves Bside points in the inner charts without the estimate used later for E0.",
      "critical_errors": [],
      "gaps": [
        {
          "location": "Estimate (c), paragraph beginning 'For (c) consider q\u003c=2lambda1', and its later use in 'on Bside branches this is (c)'",
          "issue": "The corrector h is defined as Bside(y) for every q\u003c=lambda1 and every q>=pi-lambda1, so the cell-inequality check needs A1+k L0Bside\u003c=1-etaB D on q\u003c0 and q>pi as well. Such points occur in the layers (for example, intermediate y with s negative giving q\u003c0, or s positive giving q>pi). In these ranges D can exceed 1 and A1 can be negative, so the earlier open-strip facts 0\u003cq\u003cpi do not automatically apply. The proof of (c) checks q=0 and then uses continuity only for 0\u003cq\u003c=2lambda1, with the symmetric interval near pi; it does not give the required argument for q\u003c0 or q>pi. Thus the subsequent proof of E0\u003c=1-eta D and the viscosity inequality on the Bside pieces is not fully justified."
        }
      ]
    },
    "verdict": "wrong",
    "repair_hints": "Add the missing outside-strip cases to the proof of (c). For q\u003c0 one has s\u003c0; writing r=-s gives D=r(1+cos y)/(1+r), which is increasing in r, while L0Bside is independent of s, and q=0 corresponds to r=y/sin y. Hence the q=0 quotient bound implies the needed inequality for all q\u003c0. For q>pi use the analogous monotonicity with s>0 and D=s(1-cos y)/(1+s), or the stated symmetry. Then explicitly invoke this enlarged estimate when deriving E0\u003c=1-eta D on the Bside branches."
  },
  "verification_report": {
    "summary": "The active facts F033 (149104746f69b024) and F007 (67c371cb60826cb4) are applicable: F033 supplies the affine-periodic identification, the limit, and eventual positivity, while F007 gives the required subsolution upper bound. The global corrector construction and the inner, outer, and kink viscosity checks were followed. However, the piecewise corrector is set equal to Bside on all q\u003c=lambda1 and q>=pi-lambda1, including q outside (0,pi), and the proof of estimate (c) only explicitly covers the positive-strip intervals 0\u003c=q\u003c=2lambda1 and pi-2lambda1\u003c=q\u003c=pi. This leaves Bside points in the inner charts without the estimate used later for E0.",
    "critical_errors": [],
    "gaps": [
      {
        "location": "Estimate (c), paragraph beginning 'For (c) consider q\u003c=2lambda1', and its later use in 'on Bside branches this is (c)'",
        "issue": "The corrector h is defined as Bside(y) for every q\u003c=lambda1 and every q>=pi-lambda1, so the cell-inequality check needs A1+k L0Bside\u003c=1-etaB D on q\u003c0 and q>pi as well. Such points occur in the layers (for example, intermediate y with s negative giving q\u003c0, or s positive giving q>pi). In these ranges D can exceed 1 and A1 can be negative, so the earlier open-strip facts 0\u003cq\u003cpi do not automatically apply. The proof of (c) checks q=0 and then uses continuity only for 0\u003cq\u003c=2lambda1, with the symmetric interval near pi; it does not give the required argument for q\u003c0 or q>pi. Thus the subsequent proof of E0\u003c=1-eta D and the viscosity inequality on the Bside pieces is not fully justified."
      }
    ]
  },
  "repair_hints": "Add the missing outside-strip cases to the proof of (c). For q\u003c0 one has s\u003c0; writing r=-s gives D=r(1+cos y)/(1+r), which is increasing in r, while L0Bside is independent of s, and q=0 corresponds to r=y/sin y. Hence the q=0 quotient bound implies the needed inequality for all q\u003c0. For q>pi use the analogous monotonicity with s>0 and D=s(1-cos y)/(1+s), or the stated symmetry. Then explicitly invoke this enlarged estimate when deriving E0\u003c=1-eta D on the Bside branches.",
  "run_id": "redacted-run",
  "stage": "verification"
}
<!-- hyra:end-body -->
