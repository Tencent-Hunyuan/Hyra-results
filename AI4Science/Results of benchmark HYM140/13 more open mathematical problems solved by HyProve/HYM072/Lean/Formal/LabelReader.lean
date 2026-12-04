import Formal.UIntReader
import Formal.CountedReader
import Formal.SourceGap
set_option backward.isDefEq.respectTransparency false
namespace HYM072
namespace LabelReader
open BitArithmetic StackProgram Encoding

inductive Input | n | u | v deriving DecidableEq,Fintype

def expression (pair : Bool) : WordExpr Input :=
  let u := WordExpr.input Input.u
  let v := WordExpr.input Input.v
  let n := WordExpr.input Input.n
  let lt := WordExpr.bin Operation.lt
  if pair then
    lt (.numeral 0) (.bin .mul (lt u n) (.bin .mul (lt v n) (.bin .add (lt u v) (lt v u))))
  else lt u n

abbrev Ctl := Control Bool × UIntReader.V
def arithmetic : StateAllocation (Control Bool) Ctl := ⟨fun s => (s,UIntReader.start),Prod.fst,fun _ => rfl⟩
def parser : StateAllocation UIntReader.V Ctl := ⟨fun s => (packBit none,s),Prod.snd,fun _ => rfl⟩

inductive Buffer | input | marks deriving DecidableEq,Fintype
abbrev Reg (p : Bool) := Buffer ⊕ Port Input (expression p).workspace
def words (n u v : Bits) : Input → Bits | .n => n | .u => u | .v => v
def mem (p : Bool) (w n u v out : Bits) : Reg p → Bits :=
  Sum.elim (fun | .input => w | .marks => []) (bank (words n u v) out)

def wordReg (i : Input) : Reg p := .inr (.input i)
def textReg (p : Bool) (i : Input) : Allocation UIntReader.Slot (Reg p) where
  slot
    | .input => .inl .input
    | .length => .inl .marks
    | .output => wordReg i
  source
    | .inl .input => some .input
    | .inl .marks => some .length
    | .inr (.input j) => if j=i then some .output else none
    | _ => none
  lookup j k := by
    rcases j with z|z
    · cases z <;> cases k <;> simp [wordReg]
    · cases z with
      | input l => by_cases h : l=i <;> cases k <;> simp_all [wordReg,eq_comm]
      | output | work => cases k <;> simp [wordReg]

def bankReg (p : Bool) : Allocation (Port Input (expression p).workspace) (Reg p) where
  slot := Sum.inr
  source := Sum.elim (fun _ => none) some
  lookup j k := by cases j <;> simp [eq_comm]

abbrev Cmd (p : Bool) := Program (Reg p) Ctl

def fail (p : Bool) : Cmd p := .op (.load (fun _ => arithmetic.put CountedReader.bad))
def parse (p : Bool) (i : Input) : Cmd p :=
  .seq (.op (.load (fun _ => parser.put UIntReader.start))) ((UIntReader.read.allocate (textReg p i)).allocateState parser)
def test (p : Bool) : Cmd p :=
  .seq (.op (.load (fun _ => arithmetic.put (packBit none))))
    ((((expression p).program.allocate (bankReg p)).allocateState arithmetic))
def clear (p : Bool) (i : Input) : Cmd p := (pour (wordReg (p:=p) i) []).allocateState arithmetic

def decideLabel (p : Bool) : Cmd p :=
  .seq (test p) (.seq (.op (.pop (.inr .output) (fun _ b => arithmetic.put (packBit b))))
    (.branch (fun s => s.1.2.1.getD false) (.seq (clear p .u) (clear p .v)) (fail p)))

def checkSecond (p : Bool) : Cmd p :=
  if p then .seq (parse p .v) (.branch (fun s => s.2.valid) (decideLabel p) (fail p)) else decideLabel p

def read (p : Bool) : Cmd p := .seq (parse p .u) (.branch (fun s => s.2.valid) (checkSecond p) (fail p))

def valid (p : Bool) (n u v : ℕ) : Bool := decide (u<n) && (!p || decide (v<n ∧ u≠v))
def residual (p : Bool) (n : ℕ) (w : Bits) : Option Bits := do
  let (u,r) ← readUInt w
  let (v,t) ← if p then readUInt r else some (0,r)
  if valid p n u v then some t else none

end LabelReader
end HYM072
