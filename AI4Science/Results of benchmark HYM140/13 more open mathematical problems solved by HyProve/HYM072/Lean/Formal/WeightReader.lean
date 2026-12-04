import Formal.SupportListCore
import Formal.FractionReader
import Formal.Precheck
namespace HYM072
namespace WeightReader
open BitArithmetic StackProgram Encoding LabelReader Polynomial

def ports (p : Bool) : Allocation FractionReader.Slot (LabelReader.Reg p) where
  slot | .input => .inl .input | .marks => .inl .marks | .sign => .inr .output | .num => wordReg .u | .den => wordReg .v
  source | .inl .input => some .input | .inl .marks => some .marks | .inr .output => some .sign
         | .inr (.input .u) => some .num | .inr (.input .v) => some .den | _ => none
  lookup j k := by
    rcases j with i|i
    · cases i <;> cases k <;> simp [wordReg]
    · cases i with
      | input l => cases l <;> cases k <;> simp [wordReg]
      | output | work => cases k <;> simp [wordReg]

def fetch (p : Bool) : Cmd p := .seq (.op (.load (fun _ => parser.put UIntReader.start))) ((FractionReader.read.allocate (ports p)).allocateState parser)
def consume (p : Bool) : Cmd p := .seq (.op (.pop (.inr .output) (fun _ _ => arithmetic.put (packBit none))))
  (.seq (clear p .u) (.seq (clear p .v) (LabelReader.read p)))
def read (p : Bool) : Cmd p := .seq (fetch p) (.branch (fun s => s.2.valid) (consume p) (fail p))
def tailOf (p : Bool) (n : ℕ) (w : Bits) : Option Bits := do
  let (_,r) ← readFraction w
  LabelReader.residual p n r
noncomputable def cost (p : Bool) : Polynomial ℕ := (expression p).bounds.2+50*X+70

end WeightReader
end HYM072
