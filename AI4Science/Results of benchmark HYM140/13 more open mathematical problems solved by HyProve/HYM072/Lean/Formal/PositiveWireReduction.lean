import Formal.PinSemantics
namespace HYM072.PinRows
open Encoding Polynomial WeightSummary
def coefficientCap (L : ℕ) (xs : List (Fraction × α)) := ∀ e∈xs,0≤e.1.value ∧ e.1.value≤L
end HYM072.PinRows
