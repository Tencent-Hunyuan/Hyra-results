import Formal.ComplexFibre
import Formal.Tensor
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
namespace HYM072
noncomputable def vectorProjector {I : Type*} (v : I → ℂ) : Matrix I I ℂ :=
  Matrix.vecMulVec v (star v)
end HYM072
