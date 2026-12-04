import Formal.ExternalPin

namespace HYM072
open Matrix
open scoped Kronecker ComplexOrder
variable {W I E : Type*} [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]

theorem external_pin_low (i : I) (H : Matrix (W × I) (W × I) ℂ) (Y : Matrix (W × E) (W × E) ℂ) :
    sectorLow i (externalMix H Y) = (sectorLow i H) ⊗ₖ (1 : Matrix E E ℂ) + Y := by
  sorry


theorem external_pin_floor (i : I) (H : Matrix (W × I) (W × I) ℂ) (Y : Matrix (W × E) (W × E) ℂ)
    (c γ : ℝ) (bound : (H-c • 1-γ • ((1 : Matrix W W ℂ) ⊗ₖ pinOutside i)).PosSemidef) :
    (externalMix H Y - Y ⊗ₖ (1 : Matrix I I ℂ) - c • 1 -
      γ • ((1 : Matrix (W × E) (W × E) ℂ) ⊗ₖ pinOutside i)).PosSemidef := by
  sorry


theorem off_column_gram (i : I) (H : Matrix (W × I) (W × I) ℂ) :
    (sectorLeak i H)ᴴ * sectorLeak i H = (offColumn i H)ᴴ * offColumn i H := by
  sorry


theorem external_leak_matrix (i : I) (H : Matrix (W × I) (W × I) ℂ) (Y : Matrix (W × E) (W × E) ℂ) :
    sectorLeak i (externalMix H Y) = ((sectorLeak i H) ⊗ₖ (1 : Matrix E E ℂ)).submatrix moveSpectator id := by
  sorry


theorem external_leak_budget (i : I) (H : Matrix (W × I) (W × I) ℂ) (Y : Matrix (W × E) (W × E) ℂ)
    (b : ℝ) (bound : (b • (1 : Matrix W W ℂ)-(offColumn i H)ᴴ*offColumn i H).PosSemidef) :
    (b • (1 : Matrix (W × E) (W × E) ℂ) -
      (sectorLeak i (externalMix H Y))ᴴ * sectorLeak i (externalMix H Y)).PosSemidef := by
  sorry

end HYM072
