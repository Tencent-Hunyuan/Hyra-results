module

public import HYM034.Foundation.Proofs.ComplexRotationCohomology

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace HYM034.Foundation.Construction

def RealFourierCoefficients (a : ℤ → ℂ) : Prop := ∀ k, a (-k) = star (a k)

theorem star_unitRotation (x : ℝ) : star (unitRotation x) = unitRotation (-x) := by
  unfold unitRotation
  rw [show star (Complex.exp (Complex.I * (2 * Real.pi * x : ℝ))) =
      Complex.exp (star (Complex.I * (2 * Real.pi * x : ℝ))) from
    (Complex.exp_conj _).symm]
  congr 1
  simp

theorem realFourierCoefficients_cohomology {a : ℤ → ℂ}
    (ha : RealFourierCoefficients a) (ξ : ℝ) :
    RealFourierCoefficients (rotationCohomologyCoeff ξ a) := by
  intro k
  by_cases hk : k = 0
  · simp [hk, rotationCohomologyCoeff]
  · have hnk : -k ≠ 0 := neg_ne_zero.mpr hk
    simp only [rotationCohomologyCoeff, ite_eq_right hk, ite_eq_right hnk,
      ha k, star_div₀, star_sub, star_one, star_unitRotation, Int.cast_neg, neg_mul]

theorem fourierSeries_real {a : ℤ → ℂ} (ha : RealFourierCoefficients a) (x : ℝ) :
    star (fourierSeries a x) = fourierSeries a x := by
  unfold fourierSeries
  rw [tsum_star, ← (Equiv.neg ℤ).tsum_eq]
  apply tsum_congr
  intro k
  simp only [star_mul, star_unitRotation, Equiv.neg_apply, Int.cast_neg, neg_mul, neg_neg]
  rw [ha k, star_star]
  ring

theorem real_rotation_cohomology {ξ C s δ : ℝ} {K : ℕ} {a : ℤ → ℂ}
    (hC : 0 < C) (hB : DiophantineLowerBound ξ C K) (hK : 1 ≤ K)
    (hs : 0 ≤ s) (hδ : 0 < δ) (ha : WeightedFourierSummable (s + δ) a)
    (ha0 : a 0 = 0) (har : RealFourierCoefficients a) :
    ∃ u : ℝ → ℝ, (∀ x, u (x + 1) = u x) ∧
      (∀ x, (u x : ℂ) = fourierSeries (rotationCohomologyCoeff ξ a) x) ∧
      ∀ x, u (x + ξ) - u x = (fourierSeries a x).re := by
  let u : ℝ → ℝ := fun x => (fourierSeries (rotationCohomologyCoeff ξ a) x).re
  refine ⟨u, ?_, ?_, ?_⟩
  · intro x
    exact congrArg Complex.re (fourierSeries_periodic _ x)
  · intro x
    have hr := fourierSeries_real (realFourierCoefficients_cohomology har ξ) x
    exact Complex.conj_eq_iff_re.mp hr
  · intro x
    exact congrArg Complex.re (rotationCohomology_equation hC hB hK hs hδ ha ha0 x)

end HYM034.Foundation.Construction
