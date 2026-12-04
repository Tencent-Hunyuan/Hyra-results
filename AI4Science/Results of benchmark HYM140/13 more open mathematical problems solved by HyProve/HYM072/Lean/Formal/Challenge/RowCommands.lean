import Formal.RowCommands

namespace HYM072.AssemblyInput
open Encoding RegisterAction BitArithmetic PortGridScan OccurrenceTiles PortEdgeRows Polynomial
attribute [local irreducible] tilePort tileRows tileSetting

theorem command_sites (q : RowCommand) (K k : ℕ) (b : Bank) (ys : List Job) :
    q.jobs K (advance K k b ys)=q.jobs K b := by
  sorry


theorem row_command_program (q : RowCommand) : ∃ a : Action R,∃ P : Polynomial ℕ,
    ∀ (K k B : ℕ) (b : Bank),canonicalCursor b → availableTiles K k b → value (b (workKey .k))=K → K≤B →
    fitsStream K k b (q.jobs K b) B → Runs a (start b) (start (advance K k b (q.jobs K b))) (P.eval B) := by
  sorry

end HYM072.AssemblyInput
