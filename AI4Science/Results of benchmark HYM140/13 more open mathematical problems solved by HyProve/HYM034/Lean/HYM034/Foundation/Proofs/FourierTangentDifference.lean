module

public import HYM034.Foundation.Proofs.FourierPerturbations

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace HYM034.Foundation.Construction

/-- Quantitative change of the squared tangent in the analytic algebra. -/
theorem tangentSquare_difference_bound {s c N H : ℝ} {a b u v : ℤ → ℂ}
    (hs : 0 ≤ s) (hN : 0 ≤ N) (hH : 0 ≤ H)
    (ha : WeightedFourierSummable s a) (hb : WeightedFourierSummable s b)
    (hu : WeightedFourierSummable s u) (hv : WeightedFourierSummable s v)
    (haN : fourierNorm s a ≤ N) (hbN : fourierNorm s b ≤ N)
    (huN : fourierNorm s u ≤ N) (hvN : fourierNorm s v ≤ N)
    (huH : fourierNorm s (fun k => u k - a k) ≤ H)
    (hvH : fourierNorm s (fun k => v k - b k) ≤ H) :
    fourierNorm s (fun k => tangentSquareRemainder c u v k - tangentSquareRemainder c a b k) ≤
      4 * N * H := by
  have hua := fourierConvolution_difference_bound hs hu hu ha ha
  have hvb := fourierConvolution_difference_bound hs hv hv hb hb
  have h₁ : fourierNorm s (fun k => fourierConvolution u u k - fourierConvolution a a k) ≤ 2 * N * H := by
    calc
      _ ≤ fourierNorm s (fun k => u k - a k) * fourierNorm s u +
          fourierNorm s a * fourierNorm s (fun k => u k - a k) := hua
      _ ≤ H * N + N * H := by gcongr <;> exact fourierNorm_nonneg _ _
      _ = _ := by ring
  have h₂ : fourierNorm s (fun k => fourierConvolution v v k - fourierConvolution b b k) ≤ 2 * N * H := by
    calc
      _ ≤ fourierNorm s (fun k => v k - b k) * fourierNorm s v +
          fourierNorm s b * fourierNorm s (fun k => v k - b k) := hvb
      _ ≤ H * N + N * H := by gcongr <;> exact fourierNorm_nonneg _ _
      _ = _ := by ring
  have he : (fun k => tangentSquareRemainder c u v k - tangentSquareRemainder c a b k) =
      (fun k => (fourierConvolution u u k - fourierConvolution a a k) +
        (fourierConvolution v v k - fourierConvolution b b k)) := by
    funext k
    unfold tangentSquareRemainder tangentSquareCoeff
    ring
  rw [he]
  have hsum := fourierNorm_add
    (weightedFourierSummable_sub (weightedFourierSummable_convolution hs hu hu)
      (weightedFourierSummable_convolution hs ha ha))
    (weightedFourierSummable_sub (weightedFourierSummable_convolution hs hv hv)
      (weightedFourierSummable_convolution hs hb hb))
  linarith

end HYM034.Foundation.Construction
