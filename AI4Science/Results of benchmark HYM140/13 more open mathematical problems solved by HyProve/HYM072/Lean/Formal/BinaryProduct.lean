import Formal.BinaryTransfer
import Formal.BinaryDifference

set_option backward.isDefEq.respectTransparency false
namespace HYM072
namespace BitArithmetic
open StackProgram

inductive MulSlot | factor | digits | scanBits | acc | duplicate | temp | rev | next | output deriving DecidableEq,Fintype
abbrev MulCmd := Program MulSlot (Control Bool)
def mulTapes (f d scan a copy tmp rev next out : List Bool) : MulSlot → List Bool
  | .factor => f
  | .digits => d
  | .scanBits => scan
  | .acc => a
  | .duplicate => copy
  | .temp => tmp
  | .rev => rev
  | .next => next
  | .output => out

def adderSlots : Allocation Slot MulSlot where
  slot
    | .left => .acc
    | .right => .duplicate
    | .reversed => .rev
    | .output => .next
  source
    | .acc => some .left
    | .duplicate => some .right
    | .rev => some .reversed
    | .next => some .output
    | _ => none
  lookup i j := by cases i <;> cases j <;> decide

def addFactor : MulCmd :=
  .seq (pour .factor [.temp]) (.seq (pour .temp [.factor,.duplicate])
    (.seq (addition.allocate adderSlots) (.seq (pour .next [.temp]) (pour .temp [.acc]))))

def mulDigit : MulCmd :=
  .seq (.op (.push .acc (fun _ => false))) (.branch (fun v => v.2.1.getD false) addFactor (.op (.load id)))

def multiply : MulCmd :=
  .seq (pour .digits [.scanBits]) (.seq (foldStack .scanBits packBit (fun v => v.2.1.isSome) mulDigit)
    (.seq (pour .acc [.temp]) (pour .temp [.output])))

def stepProduct (x acc : List Bool) (bit : Bool) :=
  if bit then sumDigits (false::acc) x false else false::acc

def partialProduct (x bits : List Bool) := bits.foldl (stepProduct x) []
def productDigits (x y : List Bool) := partialProduct x y.reverse

end BitArithmetic
end HYM072
