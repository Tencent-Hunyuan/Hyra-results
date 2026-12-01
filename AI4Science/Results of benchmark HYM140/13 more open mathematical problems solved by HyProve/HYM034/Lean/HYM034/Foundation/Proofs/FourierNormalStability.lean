module

public import HYM034.Foundation.Proofs.FourierTangentDifference
public import HYM034.Foundation.Proofs.FourierFrame
public import HYM034.Foundation.Proofs.RationalDifference

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace HYM034.Foundation.Construction

theorem tangentInverse_difference_bound {s c δ N H : ℝ} {a b u v : ℤ → ℂ}
    (hs : 0 ≤ s) (hc : 0 < c) (hδ : 0 < δ) (hN : 0 ≤ N) (hH : 0 ≤ H)
    (ha : WeightedFourierSummable s a) (hb : WeightedFourierSummable s b)
    (hu : WeightedFourierSummable s u) (hv : WeightedFourierSummable s v)
    (haN : fourierNorm s a ≤ N) (hbN : fourierNorm s b ≤ N)
    (huN : fourierNorm s u ≤ N) (hvN : fourierNorm s v ≤ N)
    (huH : fourierNorm s (fun k => u k - a k) ≤ H)
    (hvH : fourierNorm s (fun k => v k - b k) ≤ H)
    (hgap : δ ≤ c - fourierNorm s (tangentSquareRemainder c a b))
    (hgap' : δ ≤ c - fourierNorm s (tangentSquareRemainder c u v)) :
    fourierNorm s (fun k => tangentSquareInverse c u v k - tangentSquareInverse c a b k) ≤
      4 * N * H * (δ⁻¹) ^ 2 := by
  have hr := weightedFourierSummable_tangentSquareRemainder hs ha hb c
  have hq := weightedFourierSummable_tangentSquareRemainder hs hu hv c
  have hd := tangentSquare_difference_bound (c := c) hs hN hH ha hb hu hv haN hbN huN hvN huH hvH
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hc
  have hl : fourierNorm s (tangentSquareRemainder c a b) < ‖(c : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
    linarith
  have hl' : fourierNorm s (tangentSquareRemainder c u v) < ‖(c : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
    linarith
  have hi := fourierReciprocalNear_difference_bound hs hc' hr hq hl hl'
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc] at hi
  change fourierNorm s (fun k => tangentSquareInverse c a b k - tangentSquareInverse c u v k) ≤ _ at hi
  rw [fourierNorm_sub_comm s (tangentSquareInverse c a b) (tangentSquareInverse c u v)] at hi
  have h₁ : (c - fourierNorm s (tangentSquareRemainder c a b))⁻¹ ≤ δ⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le hδ hgap
  have h₂ : (c - fourierNorm s (tangentSquareRemainder c u v))⁻¹ ≤ δ⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le hδ hgap'
  have h₁0 : 0 ≤ (c - fourierNorm s (tangentSquareRemainder c a b))⁻¹ :=
    inv_nonneg.mpr (by linarith)
  have h₂0 : 0 ≤ (c - fourierNorm s (tangentSquareRemainder c u v))⁻¹ :=
    inv_nonneg.mpr (by linarith)
  have hd0 := fourierNorm_nonneg s (fun k => tangentSquareRemainder c u v k - tangentSquareRemainder c a b k)
  calc
    _ ≤ (c - fourierNorm s (tangentSquareRemainder c a b))⁻¹ *
        fourierNorm s (fun k => tangentSquareRemainder c u v k - tangentSquareRemainder c a b k) *
          (c - fourierNorm s (tangentSquareRemainder c u v))⁻¹ := hi
    _ ≤ δ⁻¹ * (4 * N * H) * δ⁻¹ := by gcongr
    _ = _ := by ring

/-- A uniform gap in the two tangent denominators controls the change of
the normal frame. This is the estimate needed when updating the curve. -/
theorem normalCoeff_difference_bound {s c δ N H : ℝ} {a b u v : ℤ → ℂ}
    (hs : 0 ≤ s) (hc : 0 < c) (hδ : 0 < δ) (hN : 0 ≤ N) (hH : 0 ≤ H)
    (ha : WeightedFourierSummable s a) (hb : WeightedFourierSummable s b)
    (hu : WeightedFourierSummable s u) (hv : WeightedFourierSummable s v)
    (har : RealFourierCoefficients a) (hbr : RealFourierCoefficients b)
    (hur : RealFourierCoefficients u) (hvr : RealFourierCoefficients v)
    (haN : fourierNorm s a ≤ N) (hbN : fourierNorm s b ≤ N)
    (huN : fourierNorm s u ≤ N) (hvN : fourierNorm s v ≤ N)
    (huH : fourierNorm s (fun k => u k - a k) ≤ H)
    (hvH : fourierNorm s (fun k => v k - b k) ≤ H)
    (hgap : δ ≤ c - fourierNorm s (tangentSquareRemainder c a b))
    (hgap' : δ ≤ c - fourierNorm s (tangentSquareRemainder c u v)) :
    max (fourierNorm s (fun k => normalFirstCoeff c u v k - normalFirstCoeff c a b k))
      (fourierNorm s (fun k => normalSecondCoeff c u v k - normalSecondCoeff c a b k)) ≤
        (δ⁻¹ + 4 * N ^ 2 * (δ⁻¹) ^ 2) * H := by
  obtain ⟨hi, hib, _, _, _⟩ := tangentSquareInverse_properties hs hc ha hb har hbr (by linarith)
  obtain ⟨hj, hjb, _, _, _⟩ := tangentSquareInverse_properties hs hc hu hv hur hvr (by linarith)
  have hiδ : fourierNorm s (tangentSquareInverse c a b) ≤ δ⁻¹ := by
    apply hib.trans
    simpa only [one_div] using one_div_le_one_div_of_le hδ hgap
  have hjδ : fourierNorm s (tangentSquareInverse c u v) ≤ δ⁻¹ := by
    apply hjb.trans
    simpa only [one_div] using one_div_le_one_div_of_le hδ hgap'
  have hdiff := tangentInverse_difference_bound hs hc hδ hN hH ha hb hu hv
    haN hbN huN hvN huH hvH hgap hgap'
  have hp : ∀ (f g : ℤ → ℂ), WeightedFourierSummable s f → WeightedFourierSummable s g →
      fourierNorm s g ≤ N → fourierNorm s (fun k => f k - g k) ≤ H →
      fourierNorm s (fun k => fourierConvolution f (tangentSquareInverse c u v) k -
        fourierConvolution g (tangentSquareInverse c a b) k) ≤
          (δ⁻¹ + 4 * N ^ 2 * (δ⁻¹) ^ 2) * H := by
    intro f g hf hg hgN hfg
    have hprod := fourierConvolution_difference_bound hs hf hj hg hi
    have hn₁ := fourierNorm_nonneg s (tangentSquareInverse c u v)
    have hn₂ := fourierNorm_nonneg s (fun k => tangentSquareInverse c u v k - tangentSquareInverse c a b k)
    have hn₃ := fourierNorm_nonneg s (fun k => f k - g k)
    calc
      _ ≤ fourierNorm s (fun k => f k - g k) * fourierNorm s (tangentSquareInverse c u v) +
          fourierNorm s g * fourierNorm s (fun k => tangentSquareInverse c u v k - tangentSquareInverse c a b k) := hprod
      _ ≤ H * δ⁻¹ + N * (4 * N * H * (δ⁻¹) ^ 2) := by gcongr
      _ = _ := by ring
  apply max_le
  · have he : (fun k => normalFirstCoeff c u v k - normalFirstCoeff c a b k) =
        (fun k => -1 * (fourierConvolution v (tangentSquareInverse c u v) k -
          fourierConvolution b (tangentSquareInverse c a b) k)) := by
      funext k
      unfold normalFirstCoeff
      ring
    rw [he, fourierNorm_const_mul]
    simpa only [norm_neg, norm_one, one_mul] using hp v b hv hb hbN hvH
  · exact hp u a hu ha haN huH

end HYM034.Foundation.Construction
