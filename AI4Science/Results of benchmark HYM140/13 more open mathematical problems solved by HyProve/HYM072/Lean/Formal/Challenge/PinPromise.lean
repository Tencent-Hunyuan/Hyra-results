import Formal.PinPromise

namespace HYM072.PinRows
open Encoding WeightSummary PinArithmetic WeightedRecords Polynomial

theorem pin_budget (z : WeightedWire) (P : Polynomial ℕ) (g : 0<WeightSummary.gap z)
    (inv : 1/WeightSummary.gap z≤P.eval (inputSize z)) :
    let L := P.eval (inputSize z)
    let U := (pinBound P).eval (inputSize z)
    2*L≤U ∧ weightAt z L≤U := by
  sorry


theorem pin_length_nondecreasing (z : WeightedWire) (L : ℕ) : inputSize z≤ inputSize (encodedOutput z L) := by
  sorry


theorem pin_target_promise (P : Polynomial ℕ) (z : WeightedWire)
    (h : WeightedPromise (evalReal P) (evalReal P) (inputSize z) z) :
    let w := compiledWire P z
    WeightedPromise (evalReal (pinBound P)) (evalReal (pinBound P)) (inputSize w) w := by
  sorry

end HYM072.PinRows
