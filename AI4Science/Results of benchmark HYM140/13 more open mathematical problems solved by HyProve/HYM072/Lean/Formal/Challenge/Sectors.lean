import Formal.Sectors

namespace HYM072
open Matrix
open scoped Kronecker ComplexOrder
variable {W I : Type*} [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]

theorem sector_decomposition (A : W → Matrix I I ℂ) :
    sectors A = ∑ x, diagonal (fun y : W => if x=y then (1:ℂ) else 0) ⊗ₖ A x := by
  sorry


theorem sector_positivity (A : W → Matrix I I ℂ) (h : ∀ i, (A i).PosSemidef) :
    (sectors A).PosSemidef := by
  sorry


theorem sector_ground [Nonempty W] [Nonempty I] (A : W → Matrix I I ℂ) (ha : ∀ i, (A i).IsHermitian) :
    matrixGround (sectors A) = Finset.univ.inf' Finset.univ_nonempty (fun i => matrixGround (A i)) := by
  sorry

end HYM072
