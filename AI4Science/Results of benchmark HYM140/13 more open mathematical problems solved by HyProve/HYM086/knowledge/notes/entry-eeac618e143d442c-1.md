# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-eeac618e143d442c)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "The chartwise contraction argument for a unique nearest point is plausible, but the proof then treats the chart-dependent graph coordinate P as a global R^{N-1}-valued map. That global Lipschitz/W^{1,infinity} claim is not justified, and it is used to prove the global Lipschitz continuity of grad d, the Hessian bound, W^{2,infinity}, the boundary extension, and the p-Laplacian estimate. Thus the submitted proof is not sufficient as written.",
      "critical_errors": [
        {
          "location": "Paragraph beginning 'The finite chart construction and the Lebesgue number give a global Lipschitz bound for P on Omega_{r0}'",
          "issue": "P(x) has not been defined as an intrinsic R^{N-1}-valued function: it is the graph coordinate of Y(x) in a local Euclidean chart chosen for x. A deterministic choice of one of the finitely many charts can make this raw coordinate function discontinuous at chart-overlap seams; already on a flat boundary, two translated overlapping charts give P-coordinates differing by the distance between their origins. For close points, saying they 'lie in a common chart' only permits introducing new common coordinates; it does not show that the already selected coordinates defining P agree. Hence the local-plus-far argument does not establish P in W^{1,infinity}(Omega_{r0};R^{N-1})."
        }
      ],
      "gaps": [
        {
          "location": "Paragraph beginning 'The right-hand side is a Lipschitz function of x' through the sentence extending the vector field to the closure",
          "issue": "The displayed formula for grad d is also chart-dependent. To prove a global Lipschitz bound one must compare this ambient vector field using transition maps: in overlapping or nearby cases work in one fixed chart for both points; in the remaining case use boundedness of the unit field. The written argument instead cites the unestablished global Lipschitz/P-in-W^{1,infinity} assertion, so it does not establish global Lipschitz continuity of grad d, |D^2 d| \u003c= K1 a.e., or the Lipschitz extension to the closure."
        }
      ]
    },
    "verdict": "wrong",
    "repair_hints": "Replace the global P claim by a patching argument for the ambient nearest-point map Y or directly for V=grad d. Choose r0 and finitely many chart-collars so that any two sufficiently close points have a single chart in which both satisfy the contraction estimates; prove local Lipschitz bounds for Y and V in that chart, then handle non-close pairs by |Y(x)-Y(y)| \u003c= diam(Omega) and |V(x)-V(y)| \u003c= 2. Use the finite cover to take a maximum constant, define the boundary extension by limits/inner normals, and only then infer W^{2,infinity}, the Hessian bound and the p-Laplacian estimate. Also make explicit any needed chart-margin estimates, e.g. that the common chart gives |y'|\u003cR/4 for both nearby points, rather than treating 'same chart' as a global coordinate statement."
  },
  "verification_report": {
    "summary": "The chartwise contraction argument for a unique nearest point is plausible, but the proof then treats the chart-dependent graph coordinate P as a global R^{N-1}-valued map. That global Lipschitz/W^{1,infinity} claim is not justified, and it is used to prove the global Lipschitz continuity of grad d, the Hessian bound, W^{2,infinity}, the boundary extension, and the p-Laplacian estimate. Thus the submitted proof is not sufficient as written.",
    "critical_errors": [
      {
        "location": "Paragraph beginning 'The finite chart construction and the Lebesgue number give a global Lipschitz bound for P on Omega_{r0}'",
        "issue": "P(x) has not been defined as an intrinsic R^{N-1}-valued function: it is the graph coordinate of Y(x) in a local Euclidean chart chosen for x. A deterministic choice of one of the finitely many charts can make this raw coordinate function discontinuous at chart-overlap seams; already on a flat boundary, two translated overlapping charts give P-coordinates differing by the distance between their origins. For close points, saying they 'lie in a common chart' only permits introducing new common coordinates; it does not show that the already selected coordinates defining P agree. Hence the local-plus-far argument does not establish P in W^{1,infinity}(Omega_{r0};R^{N-1})."
      }
    ],
    "gaps": [
      {
        "location": "Paragraph beginning 'The right-hand side is a Lipschitz function of x' through the sentence extending the vector field to the closure",
        "issue": "The displayed formula for grad d is also chart-dependent. To prove a global Lipschitz bound one must compare this ambient vector field using transition maps: in overlapping or nearby cases work in one fixed chart for both points; in the remaining case use boundedness of the unit field. The written argument instead cites the unestablished global Lipschitz/P-in-W^{1,infinity} assertion, so it does not establish global Lipschitz continuity of grad d, |D^2 d| \u003c= K1 a.e., or the Lipschitz extension to the closure."
      }
    ]
  },
  "repair_hints": "Replace the global P claim by a patching argument for the ambient nearest-point map Y or directly for V=grad d. Choose r0 and finitely many chart-collars so that any two sufficiently close points have a single chart in which both satisfy the contraction estimates; prove local Lipschitz bounds for Y and V in that chart, then handle non-close pairs by |Y(x)-Y(y)| \u003c= diam(Omega) and |V(x)-V(y)| \u003c= 2. Use the finite cover to take a maximum constant, define the boundary extension by limits/inner normals, and only then infer W^{2,infinity}, the Hessian bound and the p-Laplacian estimate. Also make explicit any needed chart-margin estimates, e.g. that the common chart gives |y'|\u003cR/4 for both nearby points, rather than treating 'same chart' as a global coordinate statement.",
  "run_id": "redacted-run",
  "stage": "verification"
}
<!-- hyra:end-body -->
