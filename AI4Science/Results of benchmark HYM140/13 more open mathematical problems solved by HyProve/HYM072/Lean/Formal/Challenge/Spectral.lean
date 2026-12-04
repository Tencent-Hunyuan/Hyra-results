import Formal.Spectral

namespace HYM072

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Nontrivial E]

theorem ground_isEigenvalue [FiniteDimensional ℂ E] (T : E →L[ℂ] E)
    (hT : T.IsSymmetric) : Module.End.HasEigenvalue T.toLinearMap (ground T : ℂ) := by
  sorry

theorem ground_le_test (T : E →L[ℂ] E) (x : E) (hx : x ≠ 0) :
    ground T ≤ T.rayleighQuotient x := by
  sorry

theorem ground_perturbation (S T : E →L[ℂ] E) :
    |ground S - ground T| ≤ ‖S - T‖ := by
  sorry

theorem ground_nsmul (m : ℕ) (hm : 0 < m) (T : E →L[ℂ] E) :
    ground (m • T) = (m : ℝ) * ground T := by
  sorry

theorem shiftedBlock_nonnegative (δ Γ b x y : ℝ) (hδ : 0 ≤ δ) (hΓ : 0 ≤ Γ)
    (hdet : b^2 ≤ δ*(Γ+δ)) :
    0 ≤ δ*x^2 - 2*b*x*y + (Γ+δ)*y^2 := by
  sorry

end HYM072
