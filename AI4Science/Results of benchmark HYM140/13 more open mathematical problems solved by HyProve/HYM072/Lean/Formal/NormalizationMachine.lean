import Formal.CopyMachine
import Formal.GraphWire
import Formal.WireLength
import Formal.Expansion
import Formal.GraphLabels
import Formal.BitGuard
namespace HYM072
open Polynomial
noncomputable def coefficientPolynomial {d : ℕ} (c : Fin (d+1) → ℚ) : Polynomial ℚ :=
  ∑ i, monomial i.val (c i)
end HYM072
