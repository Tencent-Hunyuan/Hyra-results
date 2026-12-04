import Formal.FieldWriter
import Formal.LabelReader
import Formal.ParserStage
import Formal.WordWriter

set_option backward.isDefEq.respectTransparency false
namespace HYM072
namespace RegisterAction
open StackProgram BitArithmetic LabelReader

abbrev Store (R : Type) := R → Bits
def fresh (s : Store R) : Store (R ⊕ W) := Sum.elim s (fun _ => [])
def ready := arithmetic.put (packBit none)

structure Action (R : Type) where
  W : Type
  finite : Fintype W
  eq : DecidableEq W
  code : Program (R ⊕ W) Ctl
attribute [instance] Action.finite Action.eq

def Runs [DecidableEq R] (a : Action R) (s t : Store R) (cost : ℕ) : Prop :=
  Within a.code ⟨ready,fresh s⟩ cost ⟨ready,fresh t⟩

def side (R : Type) (a : Allocation W U) : Allocation (R ⊕ W) (R ⊕ U) where
  slot := Sum.map id a.slot
  source | .inl r => some (.inl r) | .inr u => (a.source u).map Sum.inr
  lookup i j := by rcases i with r|u <;> rcases j with s|w <;> simp [a.lookup,eq_comm]

def Action.seq (a b : Action R) : Action R where
  W := a.W ⊕ b.W
  finite := inferInstance
  eq := inferInstance
  code := .seq (a.code.allocate (side R (WordWriter.leftBank a.W b.W))) (b.code.allocate (side R (WordWriter.rightBank a.W b.W)))

/-- Loop count comes from one public binary register and is consumed before the first iteration. -/
def reorder (R W : Type) : Allocation (Slot ⊕ (R ⊕ W)) (R ⊕ (Slot ⊕ W)) where
  slot | .inl k => .inr (.inl k) | .inr (.inl r) => .inl r | .inr (.inr w) => .inr (.inr w)
  source | .inl r => some (.inr (.inl r)) | .inr (.inl k) => some (.inl k) | .inr (.inr w) => some (.inr (.inr w))
  lookup i j := by rcases i with r|(k|w) <;> rcases j with k|(r|w) <;> simp [eq_comm]

def Action.counted (c : R) (a : Action R) : Action R where
  W := Slot ⊕ a.W
  finite := inferInstance
  eq := inferInstance
  code := .seq ((pour (.inl c) [.inr (.inl .right)]).allocateState arithmetic)
    (.seq ((pour (.inr (.inl .right)) [.inr (.inl .left)]).allocateState arithmetic)
      ((CountedReader.read arithmetic a.code).allocate (reorder R a.W)))

def publicSlots (R W : Type) : Allocation R (R ⊕ W) where
  slot := Sum.inl
  source := Sum.elim some (fun _ => none)
  lookup i j := by cases i <;> simp [eq_comm]

def Action.primitive (code : Program R (Control Bool)) : Action R where
  W := Empty
  finite := inferInstance
  eq := inferInstance
  code := (code.allocate (publicSlots R Empty)).allocateState arithmetic

end RegisterAction
end HYM072
