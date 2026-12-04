import Formal.Selector

namespace HYM072
open Matrix
open scoped Pointwise
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem matrixPeak_isGreatest (A : Matrix ι ι ℂ) (ha : A.IsHermitian) :
    IsGreatest (spectrum ℝ A) (matrixPeak A) := by
  sorry


theorem matrixGround_real_smul (A : Matrix ι ι ℂ) (ha : A.IsHermitian) (c : ℝ) (hc : 0 ≤ c) :
    matrixGround (c • A) = c*matrixGround A := by
  sorry


theorem selector_matrix {M : ℕ} (idle : ℕ) (hD : 0 < M+idle) (Γ t : ℝ)
    (H : Fin M → Matrix ι ι ℂ) :
    let σ : ℝ := M/(M+idle)
    selectorAverage idle Γ t H =
      (3/4:ℝ) • 1 + (σ/(2*Γ)) • (t • 1 - ∑ i, H i) := by
  sorry


theorem selector_maximum {M : ℕ} (idle : ℕ) (hD : 0 < M+idle) (Γ t : ℝ) (hΓ : 0 < Γ)
    (H : Fin M → Matrix ι ι ℂ) (hh : ∀ i, (H i).IsHermitian) :
    matrixPeak (selectorAverage idle Γ t H) =
      selectorPeak ((M:ℝ)/(M+idle)) Γ t (matrixGround (∑ i, H i)) := by
  sorry

end HYM072
