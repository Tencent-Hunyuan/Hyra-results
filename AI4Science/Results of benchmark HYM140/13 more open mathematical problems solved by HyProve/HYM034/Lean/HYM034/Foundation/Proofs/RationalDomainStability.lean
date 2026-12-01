module

public import HYM034.Foundation.Proofs.RationalDifference
public import HYM034.Foundation.Proofs.FourierTangentDifference

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace HYM034.Foundation.Construction

theorem fourierNorm_le_reference {s : ℝ} {a b : ℤ → ℂ}
    (ha : WeightedFourierSummable s a) (hb : WeightedFourierSummable s b) :
    fourierNorm s a ≤ fourierNorm s b + fourierNorm s (fun k => a k - b k) := by
  have h := fourierNorm_add hb (weightedFourierSummable_sub ha hb)
  simpa only [add_sub_cancel] using h

/-- Explicit distance margins guarantee the two analytic denominators stay
inside the domain on which the actual rational estimates were proved. -/
theorem rational_domain_stability {s H : ℝ} {a b u v : ℤ → ℂ}
    (hs : 0 ≤ s) (hH : 0 ≤ H)
    (ha : WeightedFourierSummable s a) (hb : WeightedFourierSummable s b)
    (hu : WeightedFourierSummable s u) (hv : WeightedFourierSummable s v)
    (har : RealFourierCoefficients a) (hbr : RealFourierCoefficients b)
    (hur : RealFourierCoefficients u) (hvr : RealFourierCoefficients v)
    (hua : fourierNorm s (fun k => u k - a k) ≤ H)
    (hvb : fourierNorm s (fun k => v k - b k) ≤ H)
    (hW : fourierNorm s (localWFourier a b) + 2 * H ≤ 1 / 2)
    (hQ : fourierNorm s (localQFourier a b) + 7 * H ≤ 1 / 2) :
    fourierNorm s (localWFourier u v) ≤ 1 / 2 ∧
      fourierNorm s (localQFourier u v) ≤ 1 / 2 := by
  have haW : WeightedFourierSummable s (localWFourier a b) := weightedFourierSummable_sub hb ha
  have huW : WeightedFourierSummable s (localWFourier u v) := weightedFourierSummable_sub hv hu
  have hwd : fourierNorm s (fun k => localWFourier u v k - localWFourier a b k) ≤ 2 * H := by
    have he : (fun k => localWFourier u v k - localWFourier a b k) =
        (fun k => (v k - b k) - (u k - a k)) := by funext k; unfold localWFourier; ring
    rw [he]
    exact (fourierNorm_sub (weightedFourierSummable_sub hv hb)
      (weightedFourierSummable_sub hu ha)).trans (by linarith)
  have huw : fourierNorm s (localWFourier u v) ≤ 1 / 2 := by
    have h := fourierNorm_le_reference huW haW
    linarith
  have haw : fourierNorm s (localWFourier a b) ≤ 1 / 2 := by linarith
  have hqa := (localQFourier_properties hs ha hb har hbr (by linarith)).2.2.1
  have hqu := (localQFourier_properties hs hu hv hur hvr (by linarith)).2.2.1
  have hqd := (rational_denominator_difference_bounds hs ha hb hu hv har hbr hur hvr haw huw).2.2
  have hdist : max (fourierNorm s (fun k => u k - a k))
      (fourierNorm s (fun k => v k - b k)) ≤ H := max_le hua hvb
  have h := fourierNorm_le_reference hqu hqa
  exact ⟨huw, by linarith⟩

theorem tangent_domain_stability {s c δ N H : ℝ} {a b u v : ℤ → ℂ}
    (hs : 0 ≤ s) (hN : 0 ≤ N) (hH : 0 ≤ H)
    (ha : WeightedFourierSummable s a) (hb : WeightedFourierSummable s b)
    (hu : WeightedFourierSummable s u) (hv : WeightedFourierSummable s v)
    (haN : fourierNorm s a ≤ N) (hbN : fourierNorm s b ≤ N)
    (huN : fourierNorm s u ≤ N) (hvN : fourierNorm s v ≤ N)
    (hua : fourierNorm s (fun k => u k - a k) ≤ H)
    (hvb : fourierNorm s (fun k => v k - b k) ≤ H)
    (hgap : δ + 4 * N * H ≤ c - fourierNorm s (tangentSquareRemainder c a b)) :
    δ ≤ c - fourierNorm s (tangentSquareRemainder c u v) := by
  have hdiff := tangentSquare_difference_bound (c := c) hs hN hH ha hb hu hv haN hbN huN hvN hua hvb
  have h := fourierNorm_le_reference (weightedFourierSummable_tangentSquareRemainder hs hu hv c)
    (weightedFourierSummable_tangentSquareRemainder hs ha hb c)
  linarith

end HYM034.Foundation.Construction
