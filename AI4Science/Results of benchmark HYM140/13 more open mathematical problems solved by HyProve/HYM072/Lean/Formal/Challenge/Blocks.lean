import Formal.Blocks

namespace HYM072
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Nontrivial E]

theorem ground_lower_of_form (T : E →L[ℂ] E) (a : ℝ)
    (h : ∀ x, a*‖x‖^2 ≤ quad T x) : a ≤ ground T := by
  sorry


theorem orthogonal_block_bound (K : Submodule ℂ E) [K.HasOrthogonalProjection]
    (T : E →L[ℂ] E) (ht : T.IsSymmetric) (a Γ b δ : ℝ)
    (hδ : 0 ≤ δ) (hΓ : 0 ≤ Γ) (det : b^2 ≤ δ*(Γ+δ))
    (low : ∀ x ∈ K, a*‖x‖^2 ≤ quad T x)
    (high : ∀ y ∈ Kᗮ, (a+Γ)*‖y‖^2 ≤ quad T y)
    (cross : ∀ x ∈ K, ∀ y ∈ Kᗮ, ‖inner ℂ (T x) y‖ ≤ b*‖x‖*‖y‖) :
    a-δ ≤ ground T := by
  sorry


theorem clamping_budget (w Γ : ℝ) (hw : 0 ≤ w) (hΓ : 0 < Γ) (h : 4*w ≤ Γ) :
    let δ := 2*w^2/Γ
    0 ≤ δ ∧ 0 ≤ Γ-2*w ∧ w^2 ≤ δ*(Γ-2*w+δ) := by
  sorry

end HYM072
