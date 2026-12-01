# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-fba5c566bad34de1)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "I checked the smoothing construction, normalization and covariance, moment estimate, and the application of active F067. The positive selector argument is sound: the displayed tail bounds justify finite S, and F067 applies with B=S/2. However the final scope-exclusion paragraph does not prove the strong repeated-product assertions stated after the selector conclusion. The proof gives convincing fixed-block arguments for several families, but its product-level reductions are missing key steps and, for F031/F033, are essentially absent. Since the statement claims exclusions for every repeated product as measures in displayed coordinates, these are material gaps; acceptance of the proof as written is not warranted.",
      "critical_errors": [],
      "gaps": [
        {
          "location": "Step 4, F020/F025 paragraph, sentence beginning 'For repeated products, the same argument fixes all other blocks at zero and varies this block'",
          "issue": "The fixed two-dimensional argument used that an orthogonal product in R^2 has exactly two orthogonal factor directions. A coordinate slice of a possible orthogonal product in R^{2m} is generally a sum over projections of all 2m factor directions and need not itself be an F020/F025 block. The proof must first analyze the Hessian of the whole product, show that every positive-curvature direction lies in the span of the displayed y coordinates and every zero-curvature direction lies in the span of the displayed x coordinates, and only then restrict to a displayed pair. As written, the exclusion of mu^{tensor m} from F020/F025 is not established."
        },
        {
          "location": "Step 4, sentence 'The block is not one of the d=100 blocks of F031/F033, whose block dimension is fixed at 100'",
          "issue": "This only excludes the fixed two-dimensional factor from being a single F031/F033 block. The statement also asserts that the repeated products are outside F031/F033 as measures in displayed coordinates. For 2m>=100, F031 products with B>=1 and one-dimensional padding are dimensionally possible, and for 2m a multiple of 100 the F033 product dimension is possible. No comparison of mu^{tensor m} with such products is given. A Hessian-rank or quartic-cross-derivative comparison is needed to exclude these regroupings (and the epsilon=0 F033 case also needs a separate argument)."
        },
        {
          "location": "Step 4, final C020 paragraph, sentence 'the product case follows by fixing all other blocks at zero'",
          "issue": "This reduction presumes that a C020/F075 product decomposition is the displayed two-dimensional decomposition. The statement's final sentence is stronger: it says the C020 exclusion holds for mu^{tensor m} as measures in displayed coordinates. If a C020 block has dimension d_j+1>2 or otherwise groups several displayed coordinates, restricting one displayed pair to zero outside coordinates is not directly a comparison with one C020 block. The proof needs to rule out such groupings before taking the slice, or use a product-level invariant such as the full Hessian rank at the origin."
        }
      ]
    },
    "verdict": "wrong",
    "repair_hints": "Prove the repeated-product exclusions explicitly instead of reducing to the fixed block. For F020/F025, use the Hessian of the full product at 0: the positive eigenspace is the span of the displayed y coordinates and the kernel is the span of the displayed x coordinates, so any orthogonal one-dimensional factorization would have positive factor directions in the global y-subspace and null-curvature directions in the global x-subspace; then a displayed pair would have no mixed derivative, contradicting the computed nonzero derivative. For F031/F033, compare the full product at the origin: the candidate Hessian has rank m, whereas an F033 block product has zero Hessian at 0. For F031, if it applies then 2m>=100; when 50\u003c=m\u003c100 one has B=1 and r=2m-100\u003cm, and when m>=100 one has r\u003c100\u003c=m, so the padding rank r is always smaller than m; the quartic 100-blocks have zero Hessian at 0. Also handle any epsilon=0 F033 interpretation via the one-dimensional-product exclusion. For C020/F075, either first exclude block decompositions that split a displayed pair and then apply the positive-definite-origin-Hessian obstruction, or more simply compare full Hessian ranks at 0 under a diagonal whitening. Alternatively weaken the statement to the displayed-block-only exclusions that the proof actually establishes."
  },
  "verification_report": {
    "summary": "I checked the smoothing construction, normalization and covariance, moment estimate, and the application of active F067. The positive selector argument is sound: the displayed tail bounds justify finite S, and F067 applies with B=S/2. However the final scope-exclusion paragraph does not prove the strong repeated-product assertions stated after the selector conclusion. The proof gives convincing fixed-block arguments for several families, but its product-level reductions are missing key steps and, for F031/F033, are essentially absent. Since the statement claims exclusions for every repeated product as measures in displayed coordinates, these are material gaps; acceptance of the proof as written is not warranted.",
    "critical_errors": [],
    "gaps": [
      {
        "location": "Step 4, F020/F025 paragraph, sentence beginning 'For repeated products, the same argument fixes all other blocks at zero and varies this block'",
        "issue": "The fixed two-dimensional argument used that an orthogonal product in R^2 has exactly two orthogonal factor directions. A coordinate slice of a possible orthogonal product in R^{2m} is generally a sum over projections of all 2m factor directions and need not itself be an F020/F025 block. The proof must first analyze the Hessian of the whole product, show that every positive-curvature direction lies in the span of the displayed y coordinates and every zero-curvature direction lies in the span of the displayed x coordinates, and only then restrict to a displayed pair. As written, the exclusion of mu^{tensor m} from F020/F025 is not established."
      },
      {
        "location": "Step 4, sentence 'The block is not one of the d=100 blocks of F031/F033, whose block dimension is fixed at 100'",
        "issue": "This only excludes the fixed two-dimensional factor from being a single F031/F033 block. The statement also asserts that the repeated products are outside F031/F033 as measures in displayed coordinates. For 2m>=100, F031 products with B>=1 and one-dimensional padding are dimensionally possible, and for 2m a multiple of 100 the F033 product dimension is possible. No comparison of mu^{tensor m} with such products is given. A Hessian-rank or quartic-cross-derivative comparison is needed to exclude these regroupings (and the epsilon=0 F033 case also needs a separate argument)."
      },
      {
        "location": "Step 4, final C020 paragraph, sentence 'the product case follows by fixing all other blocks at zero'",
        "issue": "This reduction presumes that a C020/F075 product decomposition is the displayed two-dimensional decomposition. The statement's final sentence is stronger: it says the C020 exclusion holds for mu^{tensor m} as measures in displayed coordinates. If a C020 block has dimension d_j+1>2 or otherwise groups several displayed coordinates, restricting one displayed pair to zero outside coordinates is not directly a comparison with one C020 block. The proof needs to rule out such groupings before taking the slice, or use a product-level invariant such as the full Hessian rank at the origin."
      }
    ]
  },
  "repair_hints": "Prove the repeated-product exclusions explicitly instead of reducing to the fixed block. For F020/F025, use the Hessian of the full product at 0: the positive eigenspace is the span of the displayed y coordinates and the kernel is the span of the displayed x coordinates, so any orthogonal one-dimensional factorization would have positive factor directions in the global y-subspace and null-curvature directions in the global x-subspace; then a displayed pair would have no mixed derivative, contradicting the computed nonzero derivative. For F031/F033, compare the full product at the origin: the candidate Hessian has rank m, whereas an F033 block product has zero Hessian at 0. For F031, if it applies then 2m>=100; when 50\u003c=m\u003c100 one has B=1 and r=2m-100\u003cm, and when m>=100 one has r\u003c100\u003c=m, so the padding rank r is always smaller than m; the quartic 100-blocks have zero Hessian at 0. Also handle any epsilon=0 F033 interpretation via the one-dimensional-product exclusion. For C020/F075, either first exclude block decompositions that split a displayed pair and then apply the positive-definite-origin-Hessian obstruction, or more simply compare full Hessian ranks at 0 under a diagonal whitening. Alternatively weaken the statement to the displayed-block-only exclusions that the proof actually establishes.",
  "run_id": "redacted-run",
  "stage": "verification"
}
<!-- hyra:end-body -->
