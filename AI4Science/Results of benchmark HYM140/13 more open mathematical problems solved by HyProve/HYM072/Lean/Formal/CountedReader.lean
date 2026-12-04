import Formal.StateAllocation
import Formal.BinaryCounter
import Formal.BinaryTransfer
import Formal.Wire

namespace HYM072
namespace CountedReader
open BitArithmetic StackProgram

def counter : Allocation Slot (Slot ⊕ K) where
  slot := Sum.inl
  source := Sum.elim some (fun _ => none)
  lookup j k := by cases j <;> simp [eq_comm]

def fields : Allocation K (Slot ⊕ K) where
  slot := Sum.inr
  source := Sum.elim (fun _ => none) some
  lookup j k := by cases j <;> simp [eq_comm]

def memory (x : Bits) (t : K → Bits) : Slot ⊕ K → Bits := Sum.elim (tapes x [] [] []) t

def bad : Control Bool := (true,some false,none)
def emptyCount : Control Bool := (true,none,none)
def clean : Control Bool := (false,none,none)

def check (a : StateAllocation (Control Bool) V) (K : Type) : Program (Slot ⊕ K) V :=
  (decrement.allocate counter).allocateState a

def afterField (a : StateAllocation (Control Bool) V) (K : Type) : Program (Slot ⊕ K) V :=
  .branch (fun s => (a.get s).1) (.op (.load (fun _ => a.put bad))) (check a K)

def body (a : StateAllocation (Control Bool) V) (p : Program K V) : Program (Slot ⊕ K) V :=
  .seq (p.allocate fields) (afterField a K)

def loop (a : StateAllocation (Control Bool) V) (p : Program K V) :=
  Program.loop (fun v => !(a.get v).1) (body a p)

/-- On normal completion, erase the exhausted binary counter. Failures leave a distinct flag. -/
def finishBase (K : Type) : Program (Slot ⊕ K) (Control Bool) :=
  .branch (fun v => v.2.1.isSome) (.op (.load (fun _ => bad)))
    (pour (.inl Slot.left) [])

def read (a : StateAllocation (Control Bool) V) (p : Program K V) :=
  Program.seq (check a K) (.seq (loop a p) ((finishBase K).allocateState a))

def skip (one : A → Option A) : ℕ → A → Option A
  | 0,w => some w
  | n+1,w => (one w).bind (skip one n)

end CountedReader
end HYM072
