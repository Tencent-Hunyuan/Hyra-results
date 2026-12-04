import Formal.SignedPromise

namespace HYM072.SignedTotals
open Encoding WeightSummary WeightedRecords PinRows Polynomial

theorem signed_transfer (P : Polynomial ℕ) (z : WeightedWire) (pr : SignedPromise P (inputSize z) z) :
    let w := signedOutput z
    inputSize z≤ inputSize w ∧ WeightedPromise (evalReal (mediatorBound P)) (evalReal (mediatorBound P)) (inputSize w) w ∧
    |transverseEnergy w-(transverseEnergy z-(shiftedAt z:ℝ))|≤((WeightSummary.gap z:ℝ)/4) ∧
    (transverseEnergy z≤z.2.2.2.1.value → transverseEnergy w≤w.2.2.2.1.value) ∧
    ((z.2.2.2.2.value:ℝ)≤transverseEnergy z → (w.2.2.2.2.value:ℝ)≤transverseEnergy w) ∧
    WeightSummary.gap w=WeightSummary.gap z/2 := by
  sorry

end HYM072.SignedTotals
