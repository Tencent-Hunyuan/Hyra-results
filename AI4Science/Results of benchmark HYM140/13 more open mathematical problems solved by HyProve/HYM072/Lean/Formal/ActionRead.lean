import Formal.ActionCost
import Formal.BinaryWriter
import Formal.EdgeHistory

set_option backward.isDefEq.respectTransparency false
namespace HYM072
namespace RegisterAction
open StackProgram LabelReader BitArithmetic

def uintPorts [DecidableEq R] (text dst : R) (ne : text≠dst) : Allocation UIntReader.Slot (R ⊕ Unit) where
  slot | .input => .inl text | .output => .inl dst | .length => .inr ()
  source | .inl k => if k=text then some .input else if k=dst then some .output else none | .inr _ => some .length
  lookup k j := by
    rcases k with k|u
    · by_cases e : k=text <;> by_cases h : k=dst <;> cases j <;> simp_all [eq_comm]
    · cases u; cases j <;> simp

def countPorts [DecidableEq R] (text dst : R) (ne : text≠dst) : Allocation BinaryWriter.Slot (R ⊕ Bool) where
  slot | .input => .inl text | .counter => .inl dst | .scratch => .inr false | .output => .inr true
  source | .inl k => if k=text then some .input else if k=dst then some .counter else none | .inr false => some .scratch | .inr true => some .output
  lookup k j := by
    rcases k with k|b
    · by_cases e : k=text <;> by_cases h : k=dst <;> cases j <;> simp_all [eq_comm]
    · cases b <;> cases j <;> simp

def Action.uint [DecidableEq R] (text dst : R) (ne : text≠dst) : Action R where
  W := Unit
  finite := inferInstance
  eq := inferInstance
  code := .seq (.op (.load (fun _ => parser.put UIntReader.start)))
    (.seq ((UIntReader.read.allocate (uintPorts text dst ne)).allocateState parser) (.op (.load (fun _ => ready))))

def Action.length [DecidableEq R] (text dst : R) (ne : text≠dst) : Action R where
  W := Bool
  finite := inferInstance
  eq := inferInstance
  code := ((BinaryWriter.countInput.allocate (countPorts text dst ne)).allocateState encoderControl).allocateState arithmetic

def Action.skipUnary (text : R) : Action R where
  W := Empty
  finite := inferInstance
  eq := inferInstance
  code := .seq (EdgeHistory.whileBit (.inl text) true) (.op (.load (fun _ => ready)))

def Action.sign (text dst : R) : Action R := Action.primitive (.seq (.op (.pop text (fun _ b => packBit b)))
  (.seq (.op (.push dst (fun v => v.2.1.getD false))) (.op (.load (fun _ => packBit none)))))

end RegisterAction
end HYM072
