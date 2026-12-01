module

public import HYM034.Foundation.Proofs.FourierDerivatives

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace HYM034.Foundation.Construction

theorem complexFourierSeries_iteratedDeriv (n : ℕ) {s δ : ℝ} {a : ℤ → ℂ}
    (hδ : 0 < δ) (ha : WeightedFourierSummable (s + δ) a) :
    Set.EqOn (iteratedDeriv n (complexFourierSeries a))
      (complexFourierSeries (fourierDerivativeCoeff n a)) (fourierStrip s) := by
  induction n with
  | zero =>
      simp only [iteratedDeriv_zero]
      intro z _
      congr 1
      funext k
      simp [fourierDerivativeCoeff]
  | succ n ih =>
      intro z hz
      rw [iteratedDeriv_succ, (ih.deriv (isOpen_fourierStrip s)) hz]
      have ha' : WeightedFourierSummable ((s + δ / 2) + δ / 2) a := by
        convert ha using 1
        ring
      have hb := weightedFourierSummable_derivative n (half_pos hδ) ha'
      have hz' : z ∈ fourierStrip (s + δ / 2) := by
        change |2 * Real.pi * z.im| < s + δ / 2
        exact hz.trans (lt_add_of_pos_right s (half_pos hδ))
      rw [complexFourierSeries_deriv hb hz']
      congr 1
      funext k
      simp only [fourierDerivativeCoeff, pow_succ]
      ring

/-- A bound on the actual iterated complex derivative, not just on a formal
coefficient sequence. -/
theorem complexFourierSeries_iteratedDeriv_bound (n : ℕ) {s δ : ℝ} {a : ℤ → ℂ}
    (hδ : 0 < δ) (ha : WeightedFourierSummable (s + δ) a)
    {z : ℂ} (hz : z ∈ fourierStrip s) :
    ‖iteratedDeriv n (complexFourierSeries a) z‖ ≤
      fourierDerivativeBound n δ * ∑' k, fourierWeight (s + δ) a k := by
  rw [complexFourierSeries_iteratedDeriv n hδ ha hz]
  exact (complexFourierSeries_norm_le (weightedFourierSummable_derivative n hδ ha) hz.le).trans
    (fourierDerivativeSum_bound n hδ ha)

end HYM034.Foundation.Construction
