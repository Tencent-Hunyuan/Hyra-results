import Formal.Spectral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace HYM072

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Nontrivial E]

theorem ground_isEigenvalue [FiniteDimensional ℂ E] (T : E →L[ℂ] E)
    (hT : T.IsSymmetric) : Module.End.HasEigenvalue T.toLinearMap (ground T : ℂ) :=
  hT.hasEigenvalue_iInf_of_finiteDimensional

theorem ground_le_test (T : E →L[ℂ] E) (x : E) (hx : x ≠ 0) :
    ground T ≤ T.rayleighQuotient x := by
  apply ciInf_le (c := (⟨x, hx⟩ : {y : E // y ≠ 0}))
  use -‖T‖
  rintro _ ⟨v, rfl⟩
  exact (abs_le.mp (T.rayleighQuotient_le_norm v)).1

theorem ground_perturbation (S T : E →L[ℂ] E) :
    |ground S - ground T| ≤ ‖S - T‖ := by
  have : Nonempty {x : E // x ≠ 0} := nonempty_subtype.mpr (exists_ne 0)
  have side (A B : E →L[ℂ] E) : ground A - ‖A-B‖ ≤ ground B := by
    apply le_ciInf
    intro x
    have e := ground_le_test A x x.property
    have q := (abs_le.mp ((A-B).rayleighQuotient_le_norm x)).2
    rw [sub_eq_add_neg, ContinuousLinearMap.rayleighQuotient_add,
      ContinuousLinearMap.rayleighQuotient_neg_apply] at q
    simp only [← sub_eq_add_neg] at q
    linarith
  have h := side T S
  rw [norm_sub_rev T S] at h
  exact abs_le.mpr ⟨by linarith, by linarith [side S T]⟩

theorem ground_nsmul (m : ℕ) (hm : 0 < m) (T : E →L[ℂ] E) :
    ground (m • T) = (m : ℝ) * ground T := by
  have : Nonempty {x : E // x ≠ 0} := nonempty_subtype.mpr (exists_ne 0)
  have hpos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have point (k : ℕ) (x : E) :
      (k • T).rayleighQuotient x = (k : ℝ) * T.rayleighQuotient x := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [succ_nsmul, ContinuousLinearMap.rayleighQuotient_add, ih, Nat.cast_succ, add_mul, one_mul]
  apply le_antisymm
  · rw [mul_comm, ← div_le_iff₀ hpos]
    apply le_ciInf
    intro x
    rw [div_le_iff₀ hpos, mul_comm]
    exact (ground_le_test _ (x : E) x.property).trans_eq (point _ _)
  · apply le_ciInf
    intro x
    rw [point]
    exact mul_le_mul_of_nonneg_left (ground_le_test _ (x : E) x.property) hpos.le

/-- Scalar quadratic-form comparison on the two orthogonal blocks (§2.1). -/
theorem shiftedBlock_nonnegative (δ Γ b x y : ℝ) (hδ : 0 ≤ δ) (hΓ : 0 ≤ Γ)
    (hdet : b^2 ≤ δ*(Γ+δ)) :
    0 ≤ δ*x^2 - 2*b*x*y + (Γ+δ)*y^2 := by
  by_cases hz : δ = 0
  · subst δ
    have hb : b = 0 := by nlinarith [sq_nonneg b]
    simp [hb, mul_nonneg hΓ (sq_nonneg y)]
  · have hdpos : 0 < δ := lt_of_le_of_ne hδ (Ne.symm hz)
    by_contra! hn
    have hneg := mul_neg_of_pos_of_neg hdpos hn
    nlinarith [sq_nonneg (δ*x-b*y), mul_nonneg (sub_nonneg.mpr hdet) (sq_nonneg y)]

end HYM072
