import Formal.PlainRecordFold

namespace HYM072.AssemblyInput
open Encoding PortGridScan RegisterAction BitArithmetic Polynomial

theorem occurrence_input_program : ∃ a : Action R,∃ P : Polynomial ℕ,∀ z : OccWire,
    Runs a (Function.update (fun _ => []) src (occField.write z)) (start (collected z)) (P.eval (N z)) := by
  sorry

end HYM072.AssemblyInput
