import Formal.ParserStage
namespace HYM072
namespace ParserStage
open StackProgram LabelReader

structure Routing (K : Type) where
  shared : K → Option Shared
  localSlot : Shared → Option K
  agrees : ∀ k i, shared k=some i ↔ localSlot i=some k

def Routing.allocation (r : Routing K) : Allocation K (Shared ⊕ K) where
  slot k := (r.shared k).elim (.inr k) Sum.inl
  source
    | .inl i => r.localSlot i
    | .inr k => if (r.shared k).isNone then some k else none
  lookup j k := by
    rcases j with i|l
    · rw [← r.agrees]; cases h : r.shared k <;> simp
    · by_cases eq : k=l
      · subst k; cases h : r.shared l <;> simp [h]
      · cases h : r.shared l <;> cases t : r.shared k <;> simp [eq,Ne.symm eq]

def Routing.input (r : Routing K) (c : Cursor) : K → Bits := fun k => (r.shared k).elim [] c
def Routing.output (r : Routing K) (c : Cursor) (ts : K → Bits) : Cursor := fun i => (r.localSlot i).elim (c i) ts

def setText (c : Cursor) (w : Bits) : Cursor
  | .text => w
  | .size => c .size
  | .vertices => c .vertices

end ParserStage
end HYM072
