import Formal.PortArithmeticWords
import Formal.WeightedRecords
namespace HYM072.PortGridScan
open BitArithmetic Encoding RegisterAction
inductive Reg (X : Type) | clock | index | found | tmp | slot (x : X) deriving DecidableEq,Fintype
def state (b : X → Bits) (cnt : Bits) (i r : ℕ) : Store (Reg X)
  | .clock => cnt | .index => (payload i).reverse | .found => (payload r).reverse | .tmp => [] | .slot j => b j

def selectWord (c x y : WordExpr R) : WordExpr R :=
  .bin .add (.bin .mul c x) (.bin .mul (.bin .sub (.numeral 1) c) y)

def remember (test : WordExpr (Reg X)) : WordExpr (Reg X) :=
  selectWord (andWord (.bin .lt (.input .found) (.numeral 1)) test) (.input .index) (.input .found)
def iteration (test : WordExpr (Reg X)) : List (Instruction (Reg X)) :=
  [.format .tmp (.uint (remember test)),.uint .tmp .found (by intro h; cases h),
   .format .tmp (.uint (.bin .add (.input .index) (.numeral 1))),.uint .tmp .index (by intro h; cases h)]

def firstMatch (test : ℕ → Bool) (n : ℕ) := ((List.range n).find? test).getD 0
end HYM072.PortGridScan
