import Formal.RegisterProgram

namespace HYM072
namespace StackProgram

theorem register_allocation_execution [DecidableEq K] [DecidableEq L] (a : Allocation K L)
    (frame : L → List Bool) {p : Program K V} {s t : Memory K V} {n : ℕ}
    (h : Executes p s n t) :
    Executes (p.allocate a) (a.extend s frame) n (a.extend t frame) := by
  sorry


theorem register_allocation_bound [DecidableEq K] [DecidableEq L] (a : Allocation K L)
    (frame : L → List Bool) {p : Program K V} {s t : Memory K V} {n : ℕ}
    (h : Within p s n t) :
    Within (p.allocate a) (a.extend s frame) n (a.extend t frame) := by
  sorry

end StackProgram
end HYM072
