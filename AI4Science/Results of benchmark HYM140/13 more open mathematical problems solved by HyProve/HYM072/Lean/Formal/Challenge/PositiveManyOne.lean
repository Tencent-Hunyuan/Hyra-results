import Formal.PositiveManyOne

namespace HYM072.PinRows
open Encoding WeightSummary WeightedRecords Polynomial Turing

theorem no_transverse_iff (z : WeightedWire) : noTransverse z ↔ numActive z=0 := by
  sorry


theorem positive_weight_many_one (P : Polynomial ℕ) :
    ∃ f : Bits→Bits,Nonempty (TM2ComputableInPolyTime id id f) ∧ ∃ D : Polynomial ℕ,
    (∀ x,(f x).length≤D.eval x.length) ∧ ∀ x z,weightedField.decode x=some z →
    WeightedPromise (evalReal P) (evalReal P) x.length z →
    let L := P.eval x.length
    let y := encodedOutput z L
    weightedField.decode (f x)=some y ∧ x.length≤(f x).length ∧
    WeightedPromise (evalReal (pinBound P)) (evalReal (pinBound P)) (f x).length y ∧
    |weightedEnergy y-(transverseEnergy z+pinOffset z L)|≤((WeightSummary.gap z/8:ℚ):ℝ) ∧
    (transverseEnergy z≤z.2.2.2.1.value → weightedEnergy y≤y.2.2.2.1.value) ∧
    ((z.2.2.2.2.value:ℝ)≤transverseEnergy z → (y.2.2.2.2.value:ℝ)≤weightedEnergy y) ∧
    3/4*WeightSummary.gap z≤WeightSummary.gap y ∧
    (noTransverse z → f x=x ∧ weightedEnergy y=transverseEnergy z) := by
  sorry

end HYM072.PinRows
