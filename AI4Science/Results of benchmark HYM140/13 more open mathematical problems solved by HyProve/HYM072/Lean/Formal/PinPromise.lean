import Formal.PositiveWireReduction
namespace HYM072.PinRows
open Polynomial
def evalReal (P : Polynomial ℕ) (n : ℕ) : ℝ := ((P.eval n : ℕ) : ℝ)
end HYM072.PinRows
