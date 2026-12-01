module

public import HYM034.Foundation.Proofs.FourierNorm
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open MeasureTheory

namespace HYM034.Foundation.Construction

theorem integral_unitRotation (k : ℤ) :
    (∫ x in (0 : ℝ)..1, unitRotation (k * x)) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · simp [hk, unitRotation]
  · have hc : Complex.I * (2 * Real.pi * (k : ℝ) : ℝ) ≠ 0 := by
      apply mul_ne_zero Complex.I_ne_zero
      exact_mod_cast mul_ne_zero (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) Real.pi_ne_zero)
        (Int.cast_ne_zero.mpr hk)
    have he : (fun x : ℝ => unitRotation (k * x)) =
        (fun x : ℝ => Complex.exp ((Complex.I * (2 * Real.pi * (k : ℝ) : ℝ)) * x)) := by
      funext x
      unfold unitRotation
      congr 1
      push_cast
      ring
    rw [he, integral_exp_mul_complex hc]
    have hperiod : Complex.exp (Complex.I * (2 * Real.pi * (k : ℝ) : ℝ)) = 1 := by
      simpa [unitRotation] using unitRotation_add_int 0 k
    push_cast at hperiod
    simp [hk, hperiod]

/-- The coefficient of frequency zero is the actual integral over one period.
Absolute summability justifies interchanging the infinite sum and integral. -/
theorem integral_fourierSeries {s : ℝ} {a : ℤ → ℂ}
    (hs : 0 ≤ s) (ha : WeightedFourierSummable s a) :
    (∫ x in (0 : ℝ)..1, fourierSeries a x) = a 0 := by
  let f : ℤ → ℝ → ℂ := fun k x => a k * unitRotation (k * x)
  have hint : ∀ k, Integrable (f k) (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    intro k
    have hc : Continuous (f k) := by dsimp [f, unitRotation]; fun_prop
    exact (hc.intervalIntegrable 0 1).1
  have hnormint : ∀ k, (∫ x in Set.Ioc (0 : ℝ) 1, ‖f k x‖) = ‖a k‖ := by
    intro k
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    simp [f, norm_unitRotation]
  have hsum : Summable (fun k => ∫ x in Set.Ioc (0 : ℝ) 1, ‖f k x‖) := by
    simpa only [hnormint] using ha.norm hs
  have hi := (hasSum_integral_of_summable_integral_norm hint hsum).tsum_eq
  have hterm : ∀ k, (∫ x in Set.Ioc (0 : ℝ) 1, f k x) = if k = 0 then a 0 else 0 := by
    intro k
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    dsimp [f]
    rw [intervalIntegral.integral_const_mul, integral_unitRotation]
    split_ifs with hk <;> simp [hk]
  rw [show (∫ x in (0 : ℝ)..1, fourierSeries a x) =
      ∫ x in Set.Ioc (0 : ℝ) 1, ∑' k, f k x by
        rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]; rfl]
  rw [← hi]
  simp only [hterm]
  simp

end HYM034.Foundation.Construction
