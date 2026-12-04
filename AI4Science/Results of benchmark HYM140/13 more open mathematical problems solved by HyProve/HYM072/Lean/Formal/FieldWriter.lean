import Formal.BinaryWriter
import Formal.StateAllocation
import Formal.RatioExpressions

set_option backward.isDefEq.respectTransparency false
namespace HYM072
namespace BitArithmetic
open StackProgram Encoding

/-- A format with binary integer fields and sign bits depending on the input registers. -/
inductive FieldLayout (I : Type)
  | uint (e : WordExpr I)
  | compare (p q : WordExpr I)
  | literal (w : Bits)
  | append (left right : FieldLayout I)

def FieldLayout.write (f : FieldLayout I) (x : I → Bits) : Bits :=
  let v := fun i => value (x i)
  match f with
  | .uint e => Encoding.uint (e.eval v)
  | .compare p q => [decide (p.eval v<q.eval v)]
  | .literal w => w
  | .append a b => a.write x ++ b.write x

def RatioExpr.layout (r : RatioExpr I) : FieldLayout I :=
  .append (.compare r.pos r.neg) (.append (.uint r.magnitude) (.uint r.den))

structure FieldWriter (I : Type) [DecidableEq I] (f : (I → Bits) → Bits) where
  W : Type
  finite : Fintype W
  eq : DecidableEq W
  code : Program (Port I W) (Control Bool)
  time : Polynomial ℕ
  correct : letI := eq; ∀ (x : I → Bits) (L : ℕ) (budget : ∀ i,(x i).length≤L) (out : Bits),
    Within code ⟨packBit none,bank x out⟩ (time.eval L) ⟨packBit none,bank x (f x++out)⟩
attribute [instance] FieldWriter.finite FieldWriter.eq

def expressionInput (I W : Type) : Allocation (Port I W) (Port I (W ⊕ BinaryWriter.Slot)) where
  slot
    | .input i => .input i
    | .work j => .work (.inl j)
    | .output => .work (.inr .input)
  source
    | .input i => some (.input i)
    | .work (.inl j) => some (.work j)
    | .work (.inr .input) => some .output
    | _ => none
  lookup j k := by cases j with
                   | work w => rcases w with w|s <;> cases k <;> simp [eq_comm] <;> cases s <;> simp
                   | input | output => cases k <;> simp [eq_comm]

def encoderPorts (I W : Type) : Allocation BinaryWriter.Slot (Port I (W ⊕ BinaryWriter.Slot)) where
  slot s := if s=.output then .output else .work (.inr s)
  source
    | .output => some .output
    | .work (.inr s) => if s=.output then none else some s
    | _ => none
  lookup j k := by cases j with
                   | work w => rcases w with w|s <;> cases k <;> simp [eq_comm] <;> cases s <;> simp
                   | input | output => cases k <;> simp

def encoderControl : StateAllocation BinaryWriter.V (Control Bool) where
  put := packBit
  get := fun v => v.2.1
  retract _ := rfl

def fieldSide (a : Allocation W U) : Allocation (Port I W) (Port I U) where
  slot
    | .input i => .input i
    | .output => .output
    | .work w => .work (a.slot w)
  source
    | .input i => some (.input i)
    | .output => some .output
    | .work u => (a.source u).map Port.work
  lookup j k := by cases j <;> cases k <;> simp [a.lookup,eq_comm]

end BitArithmetic
end HYM072
