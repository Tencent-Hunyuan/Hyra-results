import Formal.PortGridScan
import Formal.CanonicalRegister
namespace HYM072.PortGridScan
open Encoding RegisterAction BitArithmetic

def edgeStep (out : X) (u v : WordExpr (Reg X)) : List (Instruction (Reg X)) :=
  [.format .tmp (.append (.uint u) (.uint v)),.pour .tmp [.slot out] (by simp) (by simp)] ++
    storeUInt .tmp .index (by intro h; cases h) (.bin .add (.input .index) (.numeral 1))
def edgePrefix (f : ℕ → EdgeLabel) (j : ℕ) :=
  (List.range j).flatMap fun i => edgeField.write (f i)
def edgeState [DecidableEq X] (b : X → Bits) (dst : X) (f : ℕ → EdgeLabel) (j : ℕ) :=
  state (Function.update b dst ((edgePrefix f j).reverse++b dst)) [] j 0
end HYM072.PortGridScan
