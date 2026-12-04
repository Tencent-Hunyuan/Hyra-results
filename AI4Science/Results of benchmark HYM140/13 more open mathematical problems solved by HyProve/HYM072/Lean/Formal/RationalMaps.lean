import Formal.GraphMapReader
import Formal.BoundedFamily
import Formal.PortDyadicWords
import Formal.PortArithmeticWords
namespace HYM072.PolynomialMaps
/-- A computable signed rational is represented by two natural numerators and
a positive denominator. Reduction to lowest terms is unnecessary. -/
def RatMap (A : Format) (f : A.Val→ℚ) : Prop :=
  ∃ p n d : A.Val→ℕ,Maps A natural p ∧ Maps A natural n ∧ Maps A natural d ∧
    ∀ x,0<d x ∧ ((p x:ℚ)-n x)/d x=f x
end HYM072.PolynomialMaps
