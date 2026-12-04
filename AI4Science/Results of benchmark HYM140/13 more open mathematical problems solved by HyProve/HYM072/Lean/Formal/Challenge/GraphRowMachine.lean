import Formal.GraphRowMachine

namespace HYM072.AssemblyInput
open Encoding RegisterAction BitArithmetic PortGridScan OccurrenceTiles PortEdgeRows Polynomial
attribute [local irreducible] tilePort tileRows tileSetting

theorem graph_row_program (Q : Polynomial ℕ) : ∃ a : Action R,∃ P : Polynomial ℕ,∀ u : goodWire Q,
    let z := u.val
    Runs a (Function.update (fun _ => []) src (occField.write z)) (start (finalRows z)) (P.eval (N z)) ∧
    availableTiles (countK z) (outerExp z) (finalRows z) := by
  sorry

end HYM072.AssemblyInput
