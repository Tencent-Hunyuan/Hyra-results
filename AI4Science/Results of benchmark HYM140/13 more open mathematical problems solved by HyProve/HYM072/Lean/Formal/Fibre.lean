import Formal.FibreApprox
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.Rayleigh

namespace HYM072

noncomputable def realMinimum (A : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  ⨅ v : {x : EuclideanSpace ℝ (Fin 4) // x ≠ 0},
    (Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ) A).rayleighQuotient v

end HYM072
