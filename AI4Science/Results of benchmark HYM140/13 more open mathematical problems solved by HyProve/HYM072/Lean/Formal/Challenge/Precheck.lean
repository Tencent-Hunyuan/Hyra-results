import Formal.Precheck

namespace HYM072
open Encoding

theorem occurrence_check_iff (z : OccWire) : occurrenceCheck z = true ↔ legalOcc z := by
  sorry


theorem occurrence_precheck_iff (P : ℕ → ℚ) (w : Bits) (z : OccWire) :
    checkedOccurrence P w = some z ↔ occField.decode w = some z ∧ legalOcc z ∧
      1 ≤ (z.2.2.2.2.value-z.2.2.2.1.value)*P w.length := by
  sorry


theorem occurrence_guard_preserves (P : ℕ → ℚ) (simulate : OccWire → GraphWire)
    (w : Bits) (z : OccWire) (read : occField.decode w = some z) (legal : legalOcc z)
    (hp : 0<P w.length) (gap : 1/P w.length ≤ z.2.2.2.2.value-z.2.2.2.1.value) :
    guardOccurrenceReduction P simulate w = graphField.write (simulate z) ∧
      ⌈1/(z.2.2.2.2.value-z.2.2.2.1.value)⌉₊ ≤ ⌈P w.length⌉₊ := by
  sorry


theorem occurrence_guard_fallback (P : ℕ → ℚ) (simulate : OccWire → GraphWire) (w : Bits)
    (reject : checkedOccurrence P w = none) : guardOccurrenceReduction P simulate w =
      graphField.write (2,[],fractionOf 0,fractionOf 1) := by
  sorry

end HYM072
