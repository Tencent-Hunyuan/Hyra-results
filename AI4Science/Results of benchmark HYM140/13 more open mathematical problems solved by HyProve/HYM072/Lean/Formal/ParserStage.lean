import Formal.LabelList
import Formal.MachineCleanup

namespace HYM072
namespace ParserStage
open StackProgram LabelReader

set_option backward.isDefEq.respectTransparency false
inductive Shared | text | vertices | size deriving DecidableEq,Fintype
abbrev Cursor := Shared → Bits

def bounded (c : Cursor) (N : ℕ) := ∀ i,(c i).length≤N

def bank (c : Cursor) (scratch : W → Bits) : Shared ⊕ W → Bits := Sum.elim c scratch

def fresh (c : Cursor) : Shared ⊕ W → Bits := bank c (fun _ => [])

def good := arithmetic.put CountedReader.clean
def bad := arithmetic.put CountedReader.bad

def Post (z : Memory (Shared ⊕ W) Ctl) (N : ℕ) : Option Cursor → Prop
  | none => z.state=bad
  | some c => z.state=good ∧ (∀ i,z.tapes (.inl i)=c i) ∧ bounded c N

/-- A parser can leave scratch data behind after either outcome. Each subsequent stage owns disjoint scratch. -/
structure Stage (f : Cursor → Option Cursor) where
  W : Type
  fin : Fintype W
  eq : DecidableEq W
  code : Program (Shared ⊕ W) Ctl
  cost : Polynomial ℕ
  runs : ∀ c N, bounded c N → ∃ z j,j≤cost.eval N ∧
    @Executes (Shared ⊕ W) (@instDecidableEqSum Shared W inferInstance eq) Ctl code ⟨good,fresh c⟩ j z ∧ Post z N (f c)
attribute [instance] Stage.fin Stage.eq

def side (a : Allocation W U) : Allocation (Shared ⊕ W) (Shared ⊕ U) where
  slot := Sum.map id a.slot
  source
    | .inl i => some (.inl i)
    | .inr j => (a.source j).map Sum.inr
  lookup j k := by
    rcases j with i|j <;> rcases k with l|k <;> simp [eq_comm,a.lookup]
    exact (eq_comm.trans (a.lookup j k)).trans eq_comm

def leftSide (A B : Type) : Allocation (Shared ⊕ A) (Shared ⊕ (A ⊕ B)) :=
  side {slot:=Sum.inl,source:=Sum.elim some (fun _ => none),lookup:=by intro i k; cases i <;> simp [eq_comm]}
def rightSide (A B : Type) : Allocation (Shared ⊕ B) (Shared ⊕ (A ⊕ B)) :=
  side {slot:=Sum.inr,source:=Sum.elim (fun _ => none) some,lookup:=by intro i k; cases i <;> simp [eq_comm]}

end ParserStage
end HYM072
