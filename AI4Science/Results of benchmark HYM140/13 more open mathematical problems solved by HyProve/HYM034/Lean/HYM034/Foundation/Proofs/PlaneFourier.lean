module

public import HYM034.Foundation.Proofs.FourierNorm
public import HYM034.Foundation.Proofs.SmoothRotationCohomology

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff

namespace HYM034.Foundation.Construction

def planeFourierSeries (a b : ℤ → ℂ) (x : ℝ) : Plane :=
  (realFourierSeries a x, realFourierSeries b x)

theorem plane_iteratedDeriv_prod {f g : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (n : ℕ) :
    iteratedDeriv n (fun x => (f x, g x)) =
      fun x => (iteratedDeriv n f x, iteratedDeriv n g x) := by
  induction n with
  | zero => simp only [iteratedDeriv_zero]
  | succ n ih =>
      rw [iteratedDeriv_succ, ih]
      funext x
      simpa only [iteratedDeriv_succ] using!
        (((ContDiff.differentiable_iteratedDeriv n hf (ENat.natCast_lt_of_coe_top_le_withTop le_rfl n) x).hasDerivAt).prodMk
          (ContDiff.differentiable_iteratedDeriv n hg (ENat.natCast_lt_of_coe_top_le_withTop le_rfl n) x).hasDerivAt).deriv

theorem planeFourierSeries_contDiff {s : ℝ} {a b : ℤ → ℂ}
    (hs : 0 < s) (ha : WeightedFourierSummable s a) (hb : WeightedFourierSummable s b) :
    ContDiff ℝ ∞ (planeFourierSeries a b) :=
  (realFourierSeries_contDiff hs ha).prodMk (realFourierSeries_contDiff hs hb)

theorem planeFourierSeries_periodic (a b : ℤ → ℂ) :
    Function.Periodic (planeFourierSeries a b) 1 := by
  intro x
  apply Prod.ext <;> apply congrArg Complex.re <;> exact fourierSeries_periodic _ x

/-- Every actual derivative is controlled by the two absolute Fourier norms. -/
theorem planeFourierSeries_iteratedDeriv_bound {s δ : ℝ} {a b : ℤ → ℂ}
    (hs : 0 < s) (hδ : 0 < δ)
    (ha : WeightedFourierSummable (s + δ) a) (hb : WeightedFourierSummable (s + δ) b)
    (n : ℕ) (x : ℝ) :
    ‖iteratedDeriv n (planeFourierSeries a b) x‖ ≤
      fourierDerivativeBound n δ * max (fourierNorm (s + δ) a) (fourierNorm (s + δ) b) := by
  unfold planeFourierSeries
  rw [plane_iteratedDeriv_prod
    (realFourierSeries_contDiff (add_pos hs hδ) ha)
    (realFourierSeries_contDiff (add_pos hs hδ) hb), Prod.norm_mk]
  have hD : 0 ≤ fourierDerivativeBound n δ := by unfold fourierDerivativeBound; positivity
  apply max_le
  · exact (realFourierSeries_iteratedDeriv_bound n hs hδ ha x).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hD)
  · exact (realFourierSeries_iteratedDeriv_bound n hs hδ hb x).trans
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hD)

end HYM034.Foundation.Construction
