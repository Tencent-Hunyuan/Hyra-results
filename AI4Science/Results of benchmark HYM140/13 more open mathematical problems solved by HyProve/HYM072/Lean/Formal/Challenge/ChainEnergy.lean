import Formal.ChainEnergy

namespace HYM072
open Matrix
open scoped Matrix.Norms.L2Operator

theorem complexification_spectrum (A : Matrix (Fin 4) (Fin 4) ℝ) :
    spectrum ℝ (A.map Complex.ofRealHom) = spectrum ℝ A := by
  sorry


theorem complexification_ground (A : Matrix (Fin 4) (Fin 4) ℝ) (ha : A.IsHermitian) :
    matrixGround (A.map Complex.ofRealHom) = realMinimum A := by
  sorry


theorem matrixGround_sub_scalar {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : Matrix ι ι ℂ) (ha : A.IsHermitian) (c : ℝ) :
    matrixGround (A - c • 1) = matrixGround A - c := by
  sorry


theorem effective_chain_norm (L : ℝ) (hL : 100 ≤ L) :
    ‖effectiveChain L - idealChain L‖ ≤ 80000/L^4 := by
  sorry

end HYM072
