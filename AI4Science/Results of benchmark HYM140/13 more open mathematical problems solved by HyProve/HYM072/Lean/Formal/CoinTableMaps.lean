import Formal.FormulaFamily
import Formal.BoundedFamily
import Formal.PortDyadicWords
import Formal.CoinCircuit
namespace HYM072.PortableFormula
open Circuit PolynomialMaps
/-- Uniform access to the sixteen binary numerators. R is the number of physical
coin wires, so its value must be bounded in terms of the input length. -/
structure TableAccess (A : Format) (R : A.Val→ℕ) (T : (x : A.Val)→CoinTable (2^(R x))) : Prop where
  precision : Maps A natural R
  bound : Small A R
  entry : ∀ a b,Maps A natural (fun x => (T x).count a b)
end HYM072.PortableFormula
