import Formal.SectorBlocks

namespace HYM072
open Matrix
open scoped ComplexOrder Kronecker
variable {W I : Type*} [Fintype W] [DecidableEq W] [Nonempty W]
    [Fintype I] [DecidableEq I] [Nonempty I]

theorem split_matrix_blocks (i : I) (H : Matrix (W × I) (W × I) ℂ) (hh : H.IsHermitian) :
    H.submatrix (sectorCoords W i) (sectorCoords W i) = fromBlocks (sectorLow i H) (sectorLeak i H)ᴴ
      (sectorLeak i H) (sectorHigh i H) := by
  sorry


theorem sector_low_upper (i : I) (H : Matrix (W × I) (W × I) ℂ) (hh : H.IsHermitian) :
    matrixGround H ≤ matrixGround (sectorLow i H) := by
  sorry


theorem sector_block_energy (i : I) [Nonempty (Away i)] (H : Matrix (W × I) (W × I) ℂ) (hh : H.IsHermitian)
    (Γ δ : ℝ) (pos : 0<Γ+δ)
    (high : (sectorHigh i H - (matrixGround (sectorLow i H)+Γ) • 1).PosSemidef)
    (leak : ((δ*(Γ+δ)) • (1 : Matrix W W ℂ)-(sectorLeak i H)ᴴ*sectorLeak i H).PosSemidef) :
    matrixGround (sectorLow i H)-δ ≤ matrixGround H ∧ matrixGround H ≤ matrixGround (sectorLow i H) := by
  sorry


theorem sector_high_floor (i : I) (H : Matrix (W × I) (W × I) ℂ) (Y : Matrix W W ℂ)
    (hy : Y.IsHermitian) (c γ : ℝ) (floor :
      (H - Y ⊗ₖ (1 : Matrix I I ℂ) - c • 1 - γ • ((1 : Matrix W W ℂ) ⊗ₖ pinOutside i)).PosSemidef) :
    (sectorHigh i H - (matrixGround Y+c+γ) • 1).PosSemidef := by
  sorry

end HYM072
