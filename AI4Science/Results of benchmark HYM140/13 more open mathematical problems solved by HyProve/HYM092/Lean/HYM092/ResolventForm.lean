module

public import HYM092.HilbertResolvent
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! The test-range argument for a unit-parameter resolvent. Only the value
coordinate of an energy jet is paired with the drift. Skew cancellation
on smooth tests is sufficient; the drift form need not be bounded on pairs
of arbitrary energy elements. -/

public section
namespace HYM092

/-- Auxiliary test equations can be enforced in the ambient Hilbert
product. They do not change the estimate if they vanish on smooth jets. -/
theorem solveConstrainedTestResolvent {X Y E L : Type*}
    [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L]
    (jet : X →ₗ[ℝ] E) (val : E →L[ℝ] L) (drift : X →ₗ[ℝ] L) (forcing : L)
    (constraint : Y →ₗ[ℝ] E)
    (contract : ∀ w, ‖val w‖ ≤ ‖w‖)
    (skew : ∀ φ, inner ℝ (val (jet φ)) (drift φ) = 0)
    (orthogonal : ∀ φ ψ, inner ℝ (jet φ) (constraint ψ) = 0) :
    ∃ w, (∀ φ, inner ℝ w (jet φ) - inner ℝ (val w) (drift φ) =
      inner ℝ forcing (val (jet φ))) ∧ ∀ ψ, inner ℝ w (constraint ψ) = 0 := by
  let j := jet.comp (LinearMap.fst ℝ X Y)
  let d := ((ContinuousLinearMap.adjoint val).toLinearMap.comp drift).comp
      (LinearMap.fst ℝ X Y) - constraint.comp (LinearMap.snd ℝ X Y)
  let A : X × Y →ₗ[ℝ] E := j - d
  let F := (innerSL ℝ forcing).toLinearMap.comp (val.toLinearMap.comp j)
  have hA (w : E) (x : X × Y) : inner ℝ w (A x) =
      inner ℝ w (jet x.1) - inner ℝ (val w) (drift x.1) + inner ℝ w (constraint x.2) := by
    change inner ℝ w (jet x.1 - (ContinuousLinearMap.adjoint val (drift x.1) - constraint x.2)) = _
    rw [inner_sub_right, inner_sub_right, ContinuousLinearMap.adjoint_inner_right]
    abel
  have hj (x : X × Y) : ‖jet x.1‖ ≤ ‖A x‖ := by
    by_cases h : ‖jet x.1‖ = 0
    · rw [h]
      exact norm_nonneg _
    have hpos : 0 < ‖jet x.1‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h)
    apply (mul_le_mul_iff_right₀ hpos).mp
    calc
      ‖jet x.1‖ * ‖jet x.1‖ = inner ℝ (jet x.1) (A x) := by
        rw [hA, skew, orthogonal, sub_zero, add_zero, real_inner_self_eq_norm_sq, pow_two]
      _ ≤ ‖jet x.1‖ * ‖A x‖ := real_inner_le_norm _ _
  have hF (x : X × Y) : ‖F x‖ ≤ ‖forcing‖ * ‖A x‖ :=
    (norm_inner_le_norm forcing (val (jet x.1))).trans
      (mul_le_mul_of_nonneg_left ((contract _).trans (hj x)) (norm_nonneg _))
  obtain ⟨w, hw⟩ := representOnTestRange A F ‖forcing‖ hF
  refine ⟨w, ?_, ?_⟩
  · intro x
    have h := (hA w (x,0)).symm.trans (hw (x,0))
    change inner ℝ w (jet x) - inner ℝ (val w) (drift x) + inner ℝ w (constraint 0) =
      inner ℝ forcing (val (jet x)) at h
    simpa using h
  · intro y
    have h := (hA w (0,y)).symm.trans (hw (0,y))
    change inner ℝ w (jet 0) - inner ℝ (val w) (drift 0) + inner ℝ w (constraint y) =
      inner ℝ forcing (val (jet 0)) at h
    simpa using h

end HYM092
