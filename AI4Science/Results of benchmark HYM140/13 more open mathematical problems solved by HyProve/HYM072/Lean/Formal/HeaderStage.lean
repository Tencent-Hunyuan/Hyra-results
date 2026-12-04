import Formal.ParserRouting
import Formal.BinaryWriter
set_option backward.isDefEq.respectTransparency false
namespace HYM072
namespace HeaderStage
open ParserStage LabelReader StackProgram BitArithmetic Encoding

inductive Reg | text | vertices | size | mirror | copy | marks | spare deriving DecidableEq,Fintype

def tapes (w n N rev dup scratch out : Bits) : Reg → Bits
  | .text => w | .vertices => n | .size => N | .mirror => rev | .copy => dup | .marks => scratch | .spare => out

def route : Routing Reg where
  shared | .text => some .text | .vertices => some .vertices | .size => some .size | _ => none
  localSlot | .text => some .text | .vertices => some .vertices | .size => some .size
  agrees k i := by cases k <;> cases i <;> decide

def copyWords (k : Reg) (ks : List Reg) := (pour k ks).allocateState arithmetic

def counter (header : Bool) : Allocation BinaryWriter.Slot Reg where
  slot
    | .input => if header then .text else .copy
    | .counter => if header then .vertices else .size
    | .scratch => .marks
    | .output => .spare
  source
    | .text => if header then some .input else none
    | .copy => if header then none else some .input
    | .vertices => if header then some .counter else none
    | .size => if header then none else some .counter
    | .marks => some .scratch | .spare => some .output
    | .mirror => none
  lookup j k := by cases header <;> cases j <;> cases k <;> decide

def bitState : StateAllocation (Option Bool) Ctl := ⟨fun b => arithmetic.put (packBit b),fun s => s.1.2.1,fun _ => rfl⟩
def countSize := (BinaryWriter.countInput.allocate (counter false)).allocateState bitState
def countVertices := (BinaryWriter.countPrefix.allocate (counter true)).allocateState bitState

def tag := Op.load (K:=Reg) (fun s : Ctl => if s.1.2.1.isSome then good else bad)
def prepare : Program Reg Ctl :=
  .seq (copyWords .vertices []) (.seq (copyWords .size [])
    (.seq (copyWords .text [.mirror]) (.seq (copyWords .mirror [.text,.copy])
      (.seq countSize (.seq countVertices (.op tag))))))

def result (w : Bits) (n : ℕ) (r : Bits) : Cursor
  | .text => r | .vertices => n.bits | .size => w.length.bits

def header (c : Cursor) : Option Cursor := (readUnary (c .text)).map (fun (n,r) => result (c .text) n r)

end HeaderStage
end HYM072
