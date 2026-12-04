import Formal.FibreProduct
import Formal.Pauli
import Formal.Tensor
namespace HYM072
variable {W I : Type*} [DecidableEq W]

/-- Encode a work string alongside its own mediator vector, keeping the work label. -/
noncomputable def fibreIsometry (v : W → I → ℝ) : Matrix (W × I) W ℂ :=
  fun x y => if x.1 = y then (v y x.2 : ℂ) else 0

end HYM072
