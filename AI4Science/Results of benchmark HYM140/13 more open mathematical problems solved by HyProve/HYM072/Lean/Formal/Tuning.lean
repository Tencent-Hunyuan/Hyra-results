import Formal.Port
import Mathlib.Algebra.Order.Floor.Ring
namespace HYM072
def axialR (t : ℚ) := -5+(25/4-t)/(1+t^2)
def transverseR (t : ℚ) := 1/(1+t^2)

/-- Bounded search on a rational grid, returning the first satisfactory positive numerator. -/
def gridSearch (f : ℚ → ℚ) (target error : ℚ) (den bound : ℕ) : Option ℕ :=
  (List.range (bound+1)).find? fun a => decide (0 < a ∧ |f ((a:ℚ)/den)-target| ≤ error)
end HYM072
