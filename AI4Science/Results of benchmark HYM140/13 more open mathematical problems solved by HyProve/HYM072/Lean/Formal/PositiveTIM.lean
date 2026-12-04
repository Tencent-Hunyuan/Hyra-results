import Formal.TIMBits
namespace HYM072
def PauliListing.dropZeroFields {n : ℕ} (p : PauliListing n) : PauliListing n :=
  {p with fields:=p.fields.filter (fun x => x.1≠0)}
def positivePinOutput {n : ℕ} (p : PauliListing n) (a b : ℚ) : WeightedWire :=
  let y := p.dropZeroFields
  if y.fields.isEmpty then p.wire a b else pinWire y a b (5/4*isingBudget y)
def positivePinOffset {n : ℕ} (p : PauliListing n) (a b : ℚ) : ℚ :=
  let y := p.dropZeroFields
  let m := y.fields.length
  Neg.neg ((5/4:ℚ)*commonPinWeight m (5/4*isingBudget y) ((b-a)/8)*m)
end HYM072
