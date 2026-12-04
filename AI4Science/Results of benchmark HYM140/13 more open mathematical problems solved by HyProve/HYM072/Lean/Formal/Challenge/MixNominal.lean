import Formal.MixNominal

namespace HYM072
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {W : Type*} [Fintype W] [DecidableEq W]

theorem nominal_local_matrices (r s f : ℝ) :
    nominalOne r s f 0 = r • 1+ancillaA ∧
    nominalOne r s f 1 = plusOffset r s f • 1+plusStrength r s f • ancillaZ ∧
    nominalOne r s f 2 = s • 1+f • ancillaZ := by
  sorry


theorem nominal_global_matrix {a p n : ℕ} (wa : Fin a → W) (wp : Fin p → W) (wn : Fin n → W) (r s f : ℝ) :
    activeNominal wa wp wn r s f = nominalOffset a p n r s f • 1+nominalFields wa wp wn r s f := by
  sorry


theorem nominal_global_ceiling {a p n : ℕ} (wa : Fin a → W) (wp : Fin p → W) (wn : Fin n → W)
    (r s f : ℝ) (hf : f < 0) (sep : 5/4 < r-s-f) :
    (nominalBound a p n r s f • (1 : Matrix (Spin W) (Spin W) ℂ) - nominalFields wa wp wn r s f).PosSemidef := by
  sorry

end HYM072
