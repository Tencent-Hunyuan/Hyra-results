import Formal.StackProgram
import Mathlib.Algebra.Group.Nat.Defs

namespace HYM072
namespace StackProgram

/-- A static allocation of the registers of a subprogram in a larger machine. -/
structure Allocation (K L : Type) where
  slot : K → L
  source : L → Option K
  lookup : ∀ j k, source j = some k ↔ slot k = j

def Allocation.extend (a : Allocation K L) (s : Memory K V) (frame : L → List Bool) : Memory L V :=
  ⟨s.state, fun j => (a.source j).elim (frame j) s.tapes⟩

def Op.allocate (a : Allocation K L) : Op K V → Op L V
  | .push k f => .push (a.slot k) f
  | .pop k f => .pop (a.slot k) f
  | .peek k f => .peek (a.slot k) f
  | .load f => .load f

def Program.allocate (a : Allocation K L) : Program K V → Program L V
  | .op x => .op (x.allocate a)
  | .seq p q => .seq (p.allocate a) (q.allocate a)
  | .branch b p q => .branch b (p.allocate a) (q.allocate a)
  | .loop b p => .loop b (p.allocate a)

def Within [DecidableEq K] (p : Program K V) (s : Memory K V) (bound : ℕ) (t : Memory K V) : Prop :=
  ∃ steps, steps ≤ bound ∧ Executes p s steps t

end StackProgram
end HYM072
