import Formal.Spectral
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.UnitaryGroup

namespace HYM072
open scoped Kronecker

noncomputable def matrixGround {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) : ℝ := ground (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A)

noncomputable def tensorSum {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) : Matrix (ι × κ) (ι × κ) ℂ :=
  A ⊗ₖ 1 + 1 ⊗ₖ B

end HYM072
