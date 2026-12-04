import Formal.QuotientKernel

namespace HYM072
namespace BitArithmetic
open StackProgram

inductive Operation | add | mul | lt | sub | div | mod deriving DecidableEq

def Operation.apply : Operation → ℕ → ℕ → ℕ
  | .sub => Nat.sub
  | .div => Nat.div
  | .mod => Nat.mod
  | .add => Nat.add
  | .mul => Nat.mul
  | .lt => fun a b => (decide (a<b)).toNat

def Operation.result : Operation → List Bool → List Bool → List Bool
  | .add => fun x y => sumDigits x y false
  | .sub => fun x y => let r := subtractDigits x y false; if r.1 then [] else r.2
  | .div => quotientWord false
  | .mod => quotientWord true
  | .mul => productDigits
  | .lt => fun x y => [(subtractDigits x y false).1]

def kernelSlots : Allocation Slot MulSlot where
  slot
    | .left => .factor
    | .right => .digits
    | .reversed => .rev
    | .output => .output
  source
    | .factor => some .left
    | .digits => some .right
    | .rev => some .reversed
    | .output => some .output
    | _ => none
  lookup i j := by cases i <;> cases j <;> decide

def compareAndClear : MulCmd :=
  .seq ((scan binaryDifference).allocate kernelSlots)
    (.seq (.op (.push .output Prod.fst)) (pour .rev []))

def Operation.kernel : Operation → MulCmd
  | .add => addition.allocate kernelSlots
  | .mul => .seq multiply (pour .factor [])
  | .lt => compareAndClear
  | .div => quotientKernel false
  | .mod => quotientKernel true
  | .sub => .seq ((scan binaryDifference).allocate kernelSlots) (.branch Prod.fst (pour .rev []) (pour .rev [.output]))

def initial (x y out : List Bool) := mulTapes x y [] [] [] [] [] [] out

end BitArithmetic
end HYM072
