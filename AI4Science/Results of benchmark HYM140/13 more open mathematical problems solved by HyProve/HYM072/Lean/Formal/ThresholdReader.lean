import Formal.ParserRouting
import Formal.FractionReader
import Formal.SourceGap
set_option backward.isDefEq.respectTransparency false
namespace HYM072
namespace ThresholdReader
open ParserStage StackProgram LabelReader BitArithmetic Encoding Polynomial

inductive Buffer | text | marks deriving DecidableEq,Fintype
abbrev Reg (e : WordExpr SourcePort) := Buffer ⊕ Port SourcePort e.workspace
def route (e : WordExpr SourcePort) : Routing (Reg e) where
  shared | .inl .text => some .text | .inr (.input .size) => some .size | _ => none
  localSlot | .text => some (.inl .text) | .size => some (.inr (.input .size)) | .vertices => none
  agrees k i := by
    rcases k with k|k
    · cases k <;> cases i <;> simp
    · cases k with
      | input j => cases j <;> cases i <;> simp
      | output | work => cases i <;> simp

def fracPorts (e : WordExpr SourcePort) (second : Bool) : Allocation FractionReader.Slot (Reg e) where
  slot
    | .input => .inl .text | .marks => .inl .marks
    | .sign => .inr (.input (if second then .signB else .signA))
    | .num => .inr (.input (if second then .numB else .numA))
    | .den => .inr (.input (if second then .denB else .denA))
  source
    | .inl .text => some .input | .inl .marks => some .marks
    | .inr (.input .signA) => if second then none else some .sign
    | .inr (.input .numA) => if second then none else some .num
    | .inr (.input .denA) => if second then none else some .den
    | .inr (.input .signB) => if second then some .sign else none
    | .inr (.input .numB) => if second then some .num else none
    | .inr (.input .denB) => if second then some .den else none
    | _ => none
  lookup j k := by
    rcases j with j|j
    · cases j <;> cases second <;> cases k <;> simp
    · cases j with
      | input i => cases i <;> cases second <;> cases k <;> simp
      | output | work => cases second <;> cases k <;> simp

def arithmeticPorts (e : WordExpr SourcePort) : Allocation (Port SourcePort e.workspace) (Reg e) where
  slot := Sum.inr
  source := Sum.elim (fun _ => none) some
  lookup i k := by cases i <;> simp [eq_comm]

abbrev Cmd (e : WordExpr SourcePort) := Program (Reg e) Ctl
def parse (e : WordExpr SourcePort) (second : Bool) : Cmd e :=
  .seq (.op (.load (fun _ => parser.put UIntReader.start))) ((FractionReader.read.allocate (fracPorts e second)).allocateState parser)
def reject (e : WordExpr SourcePort) : Cmd e := .op (.load (fun _ => bad))
def evaluate (e : WordExpr SourcePort) : Cmd e :=
  .seq (.op (.load (fun _ => good))) (.seq ((e.program.allocate (arithmeticPorts e)).allocateState arithmetic)
    (.op (.pop (.inr .output) (fun _ b => if b.getD false then good else bad))))
def last (e : WordExpr SourcePort) : Cmd e :=
  .seq (.op (.peek (.inl .text) (fun _ b => arithmetic.put (packBit b)))) (.branch (fun s => s.1.2.1.isNone) (evaluate e) (reject e))
def read (e : WordExpr SourcePort) : Cmd e :=
  .seq (parse e false) (.branch (fun v => v.2.valid) (.seq (parse e true) (.branch (fun v => v.2.valid) (last e) (reject e))) (reject e))

def passes (Q : Polynomial ℚ) (c : Cursor) : Option Cursor := do
  let (a,t) ← readFraction (c .text)
  let (b,r) ← readFraction t
  if r.isEmpty && decide (1≤Q.eval (value (c .size):ℚ)*(b.value-a.value)) then some (setText c []) else none

def passesTest (test : Fraction → Fraction → Bits → Bool) (c : Cursor) : Option Cursor := do
  let (a,t) ← readFraction (c .text)
  let (b,r) ← readFraction t
  if r.isEmpty && test a b (c .size) then some (setText c []) else none

def partialWords (a b : Option Fraction) (size : Bits) : SourcePort → Bits
  | .signA => a.elim [] (fun f => [f.negative])
  | .numA => a.elim [] (fun f => (payload f.numerator).reverse)
  | .denA => a.elim [] (fun f => (payload f.denominator).reverse)
  | .signB => b.elim [] (fun f => [f.negative])
  | .numB => b.elim [] (fun f => (payload f.numerator).reverse)
  | .denB => b.elim [] (fun f => (payload f.denominator).reverse)
  | .size => size

def mem (e : WordExpr SourcePort) (w size : Bits) (a b : Option Fraction) (out : Bits) : Reg e → Bits :=
  Sum.elim (fun | .text => w | .marks => []) (BitArithmetic.bank (partialWords a b size) out)

end ThresholdReader
end HYM072
