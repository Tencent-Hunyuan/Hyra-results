import Formal.RegisterAction
namespace HYM072
namespace RegisterAction
open StackProgram BitArithmetic LabelReader
set_option backward.isDefEq.respectTransparency false

def producerPorts (R W : Type) : Allocation (Port R W) (R ⊕ (W ⊕ Bool)) where
  slot | .input r => .inl r | .output => .inr (.inr false) | .work w => .inr (.inl w)
  source | .inl r => some (.input r) | .inr (.inl w) => some (.work w) | .inr (.inr false) => some .output | _ => none
  lookup i j := by rcases i with r|(w|b) <;> cases j <;> simp [eq_comm] <;> cases b <;> simp

def Action.storeResult {W : Type} [Fintype W] [DecidableEq W] (dest : R) (p : Program (Port R W) (Control Bool)) : Action R where
  W := W ⊕ Bool
  finite := inferInstance
  eq := inferInstance
  code :=
    let src := Sum.inr (α:=R) (Sum.inr (α:=W) false)
    let tmp := Sum.inr (α:=R) (Sum.inr (α:=W) true)
    (Program.seq (p.allocate (producerPorts R W)) (.seq (pour (.inl dest) []) (.seq (pour src [tmp]) (pour tmp [.inl dest])))).allocateState arithmetic

def Action.setExpr (dest : R) (e : WordExpr R) := Action.storeResult dest e.program

def Action.format [DecidableEq R] {f : Store R → Bits} (dest : R) (F : FieldWriter R f) := Action.storeResult dest F.code

def Action.pour (source : R) (destinations : List R) : Action R := Action.primitive (BitArithmetic.pour source destinations)

end RegisterAction
end HYM072
