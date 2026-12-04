import Formal.EdgeVisit

namespace HYM072
namespace EdgeVisit
open Encoding StackProgram BitArithmetic LabelReader Polynomial

theorem key_injective : Function.Injective (fun e : EdgeLabel => key e.1 e.2) := by
  sorry


theorem edge_visit_execution (u v N : ℕ) (tail table flags : Bits) (hu : u≤N) (hv : v≤N)
    (length : (edgeField.write (u,v)++tail).length≤N) :
    Within visit ⟨arithmetic.put (packBit none),mem (edgeField.write (u,v)++tail) [] [] [] table flags⟩ (cost.eval N)
      ⟨arithmetic.put (packBit none),mem tail [] [] [] (VisitedTable.insertAt (key u v) table) (VisitedTable.readAt (key u v) table::flags)⟩ := by
  sorry

end EdgeVisit
end HYM072
