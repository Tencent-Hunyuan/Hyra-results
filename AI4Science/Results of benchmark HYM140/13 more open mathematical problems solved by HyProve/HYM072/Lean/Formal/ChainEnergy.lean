import Formal.Vectors
import Formal.Tensor
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

namespace HYM072
open Matrix

noncomputable def fibreMatrix (L : ℝ) (p r : Bool) : Matrix (Fin 4) (Fin 4) ℂ :=
  ((rawFibre L (bitValue p) (bitValue r)).map Complex.ofRealHom) -
    (etaU L*(2*bitValue p-1)+etaV L*(2*bitValue r-1)) • 1

/-- The indices are physical work bits; a zero physical bit denotes indicator one. -/
noncomputable def effectiveChain (L : ℝ) : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  diagonal fun b => (matrixGround (fibreMatrix L (!b.1) (!b.2)) : ℂ)

noncomputable def idealChain (L : ℝ) : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  diagonal fun b => ((chi L + alpha L*(2*bitValue (!b.1)-1)*(2*bitValue (!b.2)-1) : ℝ) : ℂ)
end HYM072
