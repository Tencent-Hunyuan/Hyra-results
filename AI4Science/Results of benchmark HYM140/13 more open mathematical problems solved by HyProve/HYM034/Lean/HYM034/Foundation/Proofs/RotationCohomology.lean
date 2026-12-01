module

public import HYM034.Foundation.Proofs.RotationCohomologyBounds

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace HYM034.Foundation.Construction

theorem norm_unitRotation (t : ℝ) : ‖unitRotation t‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _

theorem unitRotation_add (s t : ℝ) :
    unitRotation (s + t) = unitRotation s * unitRotation t := by
  unfold unitRotation
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem unitRotation_add_int (s : ℝ) (k : ℤ) : unitRotation (s + k) = unitRotation s := by
  simpa only [add_sub_cancel_right] using (unitRotation_sub_int (s + k) k).symm

def fourierSeries (a : ℤ → ℂ) (x : ℝ) : ℂ :=
  ∑' k : ℤ, a k * unitRotation (k * x)

theorem weightedFourierSummable_series_summable {s : ℝ} {a : ℤ → ℂ}
    (hs : 0 ≤ s) (ha : WeightedFourierSummable s a) (x : ℝ) :
    Summable (fun k : ℤ => a k * unitRotation (k * x)) := by
  apply ha.of_norm_bounded
  intro k
  rw [norm_mul, norm_unitRotation, mul_one]
  unfold fourierWeight
  calc
    ‖a k‖ = ‖a k‖ * 1 := (mul_one _).symm
    _ ≤ ‖a k‖ * Real.exp (s * k.natAbs) :=
      mul_le_mul_of_nonneg_left (Real.one_le_exp_iff.mpr (by positivity)) (norm_nonneg _)

theorem fourierSeries_periodic (a : ℤ → ℂ) (x : ℝ) :
    fourierSeries a (x + 1) = fourierSeries a x := by
  apply tsum_congr
  intro k
  rw [mul_add, mul_one, unitRotation_add_int]

theorem rotationCohomology_term {ξ C : ℝ} {K : ℕ} {a : ℤ → ℂ}
    (hC : 0 < C) (hB : DiophantineLowerBound ξ C K) (ha0 : a 0 = 0)
    (k : ℤ) (x : ℝ) :
    rotationCohomologyCoeff ξ a k * unitRotation (k * (x + ξ)) -
      rotationCohomologyCoeff ξ a k * unitRotation (k * x) =
        a k * unitRotation (k * x) := by
  by_cases hk : k = 0
  · simp [hk, ha0, rotationCohomologyCoeff]
  · have hd := discrete_small_divisor_int_ne_zero hC hB k hk
    rw [rotationCohomologyCoeff, ite_eq_right hk, mul_add, unitRotation_add]
    field_simp

/-- An exact solution of the discrete rotation cohomological equation, with
absolute convergence justified by the weighted coefficient estimate. This is
the linear equation; the nonlinear KAM iteration is a separate task. -/
theorem rotationCohomology_equation {ξ C s δ : ℝ} {K : ℕ} {a : ℤ → ℂ}
    (hC : 0 < C) (hB : DiophantineLowerBound ξ C K) (hK : 1 ≤ K)
    (hs : 0 ≤ s) (hδ : 0 < δ)
    (ha : WeightedFourierSummable (s + δ) a) (ha0 : a 0 = 0) (x : ℝ) :
    fourierSeries (rotationCohomologyCoeff ξ a) (x + ξ) -
      fourierSeries (rotationCohomologyCoeff ξ a) x = fourierSeries a x := by
  have hb := weightedFourierSummable_cohomology hC hB hK hδ ha
  unfold fourierSeries
  rw [← Summable.tsum_sub (weightedFourierSummable_series_summable hs hb (x + ξ))
    (weightedFourierSummable_series_summable hs hb x)]
  apply tsum_congr
  intro k
  exact rotationCohomology_term hC hB ha0 k x

end HYM034.Foundation.Construction
