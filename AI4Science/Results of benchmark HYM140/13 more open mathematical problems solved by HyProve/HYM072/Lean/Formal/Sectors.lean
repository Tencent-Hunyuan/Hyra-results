import Formal.Tensor
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
namespace HYM072
open Matrix
noncomputable def sectors {W I : Type*} [DecidableEq W] (A : W → Matrix I I ℂ) :
    Matrix (W × I) (W × I) ℂ := fun x y => if x.1=y.1 then A x.1 x.2 y.2 else 0
end HYM072
