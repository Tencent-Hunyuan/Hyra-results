import Formal.PositiveWireReduction

namespace HYM072.PinRows
open Encoding WeightSummary WeightedRecords PinArithmetic Polynomial

theorem raw_pin_energy (z : WeightedWire) (L : ℕ) (ab : z.2.2.2.1.value<z.2.2.2.2.value)
    (us : ∀ e∈z.2.1,e.2<z.1) (es : ∀ e∈z.2.2.1,e.2.1<z.1 ∧ e.2.2<z.1 ∧ e.2.1≠e.2.2)
    (fs : coefficientCap L z.2.1) (bs : coefficientCap L z.2.2.1) :
    let w := encodedOutput z L
    let g := WeightSummary.gap z
    |weightedEnergy w-(transverseEnergy z+pinOffset z L)|≤((g/8:ℚ):ℝ) ∧
    (transverseEnergy z≤z.2.2.2.1.value → weightedEnergy w≤w.2.2.2.1.value) ∧
    ((z.2.2.2.2.value:ℝ)≤transverseEnergy z → (w.2.2.2.2.value:ℝ)≤weightedEnergy w) ∧
    3/4*g≤WeightSummary.gap w ∧ (numActive z=0 → w=z ∧ weightedEnergy w=transverseEnergy z) := by
  sorry

end HYM072.PinRows
