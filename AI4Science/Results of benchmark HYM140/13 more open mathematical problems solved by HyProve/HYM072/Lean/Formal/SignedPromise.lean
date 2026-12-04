import Formal.SignedSpecification
import Formal.PinPromise
namespace HYM072.SignedTotals
open Encoding WeightSummary WeightedRecords PinRows Polynomial
def SignedPromise (P : Polynomial ℕ) (N : ℕ) (z : WeightedWire) : Prop :=
  let L : ℚ := (P.eval N : ℕ)
  0<WeightSummary.gap z ∧ 1/WeightSummary.gap z≤L ∧
  (∀ e∈z.2.1,e.2<z.1 ∧ 0≤e.1.value ∧ |e.1.value|≤L) ∧
  (∀ e∈z.2.2.1,e.2.1<z.1 ∧ e.2.2<z.1 ∧ e.2.1≠e.2.2 ∧ |e.1.value|≤L)
noncomputable def mediatorBound (P : Polynomial ℕ) : Polynomial ℕ :=
  let A := X+P+1
  1+2*A+5*A*(A*(1+16*A^4+1)^2)
end HYM072.SignedTotals
