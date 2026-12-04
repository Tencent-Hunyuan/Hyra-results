import Formal.RegisterProgram
namespace HYM072
namespace StackProgram

/-- Represent the finite control of a subroutine inside the caller's finite control. -/
structure StateAllocation (A B : Type) where
  put : A → B
  get : B → A
  retract : Function.LeftInverse get put

def Op.allocateState (e : StateAllocation A B) : Op K A → Op K B
  | .push k f => .push k (f ∘ e.get)
  | .pop k f => .pop k (fun b x => e.put (f (e.get b) x))
  | .peek k f => .peek k (fun b x => e.put (f (e.get b) x))
  | .load f => .load (e.put ∘ f ∘ e.get)

def Program.allocateState (e : StateAllocation A B) : Program K A → Program K B
  | .op x => .op (x.allocateState e)
  | .seq p q => .seq (p.allocateState e) (q.allocateState e)
  | .branch b p q => .branch (b ∘ e.get) (p.allocateState e) (q.allocateState e)
  | .loop b p => .loop (b ∘ e.get) (p.allocateState e)

def StateAllocation.mem (e : StateAllocation A B) (s : Memory K A) : Memory K B := ⟨e.put s.state,s.tapes⟩
end StackProgram
end HYM072
