module

public import HYM034.Foundation.Proofs.PlaneFourier
public import HYM034.Foundation.Proofs.CurveLinearSolver

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff

namespace HYM034.Foundation.Construction

def projectedCorrection (ξ : ℝ) (S a b : ℤ → ℂ) : ℝ → Plane :=
  planeFourierSeries (triangularU ξ S a (zeroMeanCoeff b))
    (triangularV ξ S a (zeroMeanCoeff b))

/-- Bounds for every derivative of one fixed explicit correction, rather than
separate existential solutions for the equation and the derivative estimates. -/
theorem projectedCorrection_iteratedDeriv_bound {ξ C s δ : ℝ} {k : ℕ} {S a b : ℤ → ℂ}
    (hC : 0 < C) (hB : DiophantineLowerBound ξ C k) (hk : 1 ≤ k)
    (hs : 0 < s) (hδ : 0 < δ)
    (hS : WeightedFourierSummable (s + 2 * δ) S)
    (ha : WeightedFourierSummable (s + 2 * δ) a)
    (hb : WeightedFourierSummable (s + 2 * δ) b) (n : ℕ) (x : ℝ) :
    ‖iteratedDeriv n (projectedCorrection ξ S a b) x‖ ≤
      fourierDerivativeBound n (s / 2) * projectedSolverBound C s δ k S a b := by
  obtain ⟨hU, hV, _, hu, hv⟩ := triangular_coefficient_bounds hC hB hk hs.le hδ hS ha
    (weightedFourierSummable_zeroMean hb)
  have hV0 := weightedFourierSummable_mono (show s ≤ s + δ by linarith) hV
  have hn : max (fourierNorm s (triangularU ξ S a (zeroMeanCoeff b)))
      (fourierNorm s (triangularV ξ S a (zeroMeanCoeff b))) ≤
      projectedSolverBound C s δ k S a b :=
    max_le_max hu ((fourierNorm_mono (show s ≤ s + δ by linarith) hV).trans hv)
  have hU' : WeightedFourierSummable (s / 2 + s / 2) (triangularU ξ S a (zeroMeanCoeff b)) := by
    simpa only [add_halves] using hU
  have hV' : WeightedFourierSummable (s / 2 + s / 2) (triangularV ξ S a (zeroMeanCoeff b)) := by
    simpa only [add_halves] using hV0
  have hd := planeFourierSeries_iteratedDeriv_bound (half_pos hs) (half_pos hs) hU' hV' n x
  simp only [add_halves] at hd
  exact hd.trans (mul_le_mul_of_nonneg_left hn (by unfold fourierDerivativeBound; positivity))

/-- The explicit smooth periodic correction satisfies the projected equation
and all derivative estimates simultaneously. -/
theorem projectedCorrection_properties {ξ C s δ : ℝ} {k : ℕ} {S a b : ℤ → ℂ}
    (hC : 0 < C) (hB : DiophantineLowerBound ξ C k) (hk : 1 ≤ k)
    (hs : 0 < s) (hδ : 0 < δ)
    (hS : WeightedFourierSummable (s + 2 * δ) S)
    (ha : WeightedFourierSummable (s + 2 * δ) a)
    (hb : WeightedFourierSummable (s + 2 * δ) b)
    (hSr : RealFourierCoefficients S) (hS0 : S 0 ≠ 0) :
    ContDiff ℝ ∞ (projectedCorrection ξ S a b) ∧
      Function.Periodic (projectedCorrection ξ S a b) 1 ∧
      (∀ x, planeFourierSeries a b x +
        shearLinear (realFourierSeries S x) (projectedCorrection ξ S a b x) -
          projectedCorrection ξ S a b (x + ξ) = (0, (b 0).re)) ∧
      (∀ n x, ‖iteratedDeriv n (projectedCorrection ξ S a b) x‖ ≤
        fourierDerivativeBound n (s / 2) * projectedSolverBound C s δ k S a b) := by
  obtain ⟨hU, hV, _, _, _⟩ := triangular_coefficient_bounds hC hB hk hs.le hδ hS ha
    (weightedFourierSummable_zeroMean hb)
  refine ⟨planeFourierSeries_contDiff hs hU
    (weightedFourierSummable_mono (show s ≤ s + δ by linarith) hV),
    planeFourierSeries_periodic _ _, ?_,
    projectedCorrection_iteratedDeriv_bound hC hB hk hs hδ hS ha hb⟩
  intro x
  obtain ⟨_, _, _, _, he⟩ := triangular_cohomology_explicit hC hB hk hs.le hδ hS ha
    (weightedFourierSummable_zeroMean hb) hS0 (zeroMeanCoeff_zero b)
  obtain ⟨heu, hev⟩ := he (x : ℂ) (real_mem_fourierStrip hs x)
  have hu' := congrArg Complex.re heu
  have hv' := congrArg Complex.re hev
  have hreal : (fourierSeries S x).im = 0 :=
    Complex.conj_eq_iff_im.mp (fourierSeries_real hSr x)
  rw [complexFourierSeries_zeroMean hb (by simpa using (show 0 ≤ s + 2 * δ by linarith))] at hv'
  simp only [Complex.sub_re, Complex.mul_re, ← Complex.ofReal_add, complexFourierSeries_real,
    hreal, zero_mul, sub_zero] at hu' hv'
  ext <;> simp [projectedCorrection, planeFourierSeries, shearLinear, fstL, sndL,
    realFourierSeries] <;> linarith

end HYM034.Foundation.Construction
