import Formal.LabelReader
import Formal.ValidatedList
namespace HYM072
namespace LabelList
open BitArithmetic StackProgram Encoding LabelReader

abbrev Reg (p : Bool) := Slot ⊕ LabelReader.Reg p
def tapes (p : Bool) (w n count : Bits) : Reg p → Bits := CountedReader.memory count (mem p w n [] [] [])
def headReg (p : Bool) : Allocation UIntReader.Slot (Reg p) where
  slot
    | .input => .inr (.inl .input)
    | .length => .inr (.inl .marks)
    | .output => .inl .left
  source
    | .inr (.inl .input) => some .input
    | .inr (.inl .marks) => some .length
    | .inl .left => some .output
    | _ => none
  lookup j k := by
    rcases j with j|(j|j)
    · cases j <;> cases k <;> simp
    · cases j <;> cases k <;> simp
    · cases k <;> simp

def count (p : Bool) : Program (Reg p) Ctl :=
  .seq (.op (.load (fun _ => parser.put UIntReader.start))) ((UIntReader.read.allocate (headReg p)).allocateState parser)

def read (p : Bool) : Program (Reg p) Ctl :=
  .seq (count p) (.branch (fun s => s.2.valid)
    (.seq (.op (.load (fun _ => arithmetic.put CountedReader.clean))) (CountedReader.read arithmetic (LabelReader.read p)))
    (.op (.load (fun _ => arithmetic.put CountedReader.bad))))

def residual (p : Bool) (n : ℕ) (w : Bits) : Option Bits := do
  let (k,r) ← readUInt w
  CountedReader.skip (LabelReader.residual p n) k r

noncomputable def budget (p : Bool) : Polynomial ℕ :=
  let X := Polynomial.X
  (X+2)*((expression p).bounds.2+38*X+50)+8*X+10

end LabelList
end HYM072
