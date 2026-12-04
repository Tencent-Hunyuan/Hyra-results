import Formal.MatrixBlocks

namespace HYM072
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype κ] [DecidableEq κ] [Nonempty κ]

theorem psd_diagonal_blocks (A : Matrix ι ι ℂ) (D : Matrix κ κ ℂ)
    (ha : A.PosSemidef) (hd : D.PosSemidef) :
    (fromBlocks A (0 : Matrix ι κ ℂ) 0 D).PosSemidef := by
  sorry


theorem matrix_two_block_lower (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ) (D : Matrix κ κ ℂ)
    (a Γ δ : ℝ) (hδ : 0<δ) (low : (A-a • 1).PosSemidef)
    (high : (D-(a+Γ) • 1).PosSemidef) (cross : ((δ*(Γ+δ)) • 1-Bᴴ*B).PosSemidef) :
    (fromBlocks A B Bᴴ D - (a-δ) • 1).PosSemidef := by
  sorry


theorem matrix_block_lower_of_leakage (A : Matrix ι ι ℂ) (V : Matrix κ ι ℂ) (D : Matrix κ κ ℂ)
    (a Γ δ : ℝ) (h : 0<Γ+δ) (low : (A-a • 1).PosSemidef)
    (high : (D-(a+Γ) • 1).PosSemidef) (cross : ((δ*(Γ+δ)) • 1-Vᴴ*V).PosSemidef) :
    (fromBlocks A Vᴴ V D - (a-δ) • 1).PosSemidef := by
  sorry


theorem uniform_two_level_clamp (A B D : Matrix ι ι ℂ) (ha : A.IsHermitian) (hd : D.IsHermitian)
    (w Γ : ℝ) (hw : 0≤w) (hg : 0<Γ) (sep : 4*w≤Γ)
    (haNorm : ‖A‖ ≤ w) (hbNorm : ‖B‖ ≤ w) (hdNorm : ‖D‖ ≤ w) :
    ∀ (Y : Matrix ι ι ℂ), Y.IsHermitian →
      0 ≤ matrixGround (Y+A) - matrixGround (clampedBlocks Γ Y A B D) ∧
      matrixGround (Y+A) - matrixGround (clampedBlocks Γ Y A B D) ≤ 2*w^2/Γ := by
  sorry

end HYM072
