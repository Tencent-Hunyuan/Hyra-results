import Formal.AssemblyInput

namespace HYM072.AssemblyInput
open RegisterAction BitArithmetic Encoding PortGridScan Polynomial

theorem wire_data (z : OccWire) : occField.write z=unarySize z.1++afterQubits z := by
  sorry


theorem save_list_eval (p : Bool) (b : Bank) (m : ℕ) (t : Bits) :
    straightEval (saveOps p) (start (Function.update b (key .text) (uint m++t)))=some (state (savedList b p m t) (wordNat m) 0 0) := by
  sorry


theorem fraction_fields_eval (b : Bank) (lo hi : Fraction) :
    straightEval readFractions (start (Function.update b (key .text) (lo.bits++hi.bits)))=some (start (afterFractions b lo hi)) := by
  sorry


theorem measure_occurrence_header : ∃ a : Action R,∃ P : Polynomial ℕ,∀ z : OccWire,
    Runs a (Function.update (fun _ => []) src (occField.write z)) (start (measured z)) (P.eval (N z)) := by
  sorry

end HYM072.AssemblyInput
