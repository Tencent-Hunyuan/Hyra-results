import Formal.DenseLists
import Formal.RepeatWriter
namespace HYM072.DenseRows
open Encoding BitArithmetic RegisterAction WeightSummary WeightedRecords PinRows
/-- The three counted arrays have the two vector lengths and the square matrix length. -/
def shape (z : TIMWire) := z.2.1.length=z.1 ∧ z.2.2.1.length=z.1 ∧ z.2.2.2.1.length=z.1*z.1
abbrev Input := { z : TIMWire // shape z }
def input (z : Input) := timField.write z.val
def asField (xs : List Entry) := xs.map fun e => (e.1,e.2.1)
def trans (z : TIMWire) := z.2.1.mapIdx (Section.transverse.record z.1)
def long (z : TIMWire) := z.2.2.1.mapIdx (Section.longitudinal.record z.1)
def mat (z : TIMWire) := z.2.2.2.1.mapIdx (Section.matrix.record z.1)
def denseOutput (z : TIMWire) : WeightedWire :=
  (z.1+1+(timField.write z).length,asField (trans z),long z++mat z,z.2.2.2.2)
def header : List (Instruction R) :=
  [.assign (.aux .tmp) (.input .text),.length (.aux .tmp) (.aux .size) (by decide),.skipUnary .text,
   .assign (.aux .tmp) (.input .text),.uint (.aux .tmp) (.aux .times) (by decide),.assign (.aux .tmp) (.constant []),
   .format (.aux .tmp) (.uint (.input (.aux .times))),.pour (.aux .tmp) [.aux .leftOut] (by decide) (by decide)]
def base (z : TIMWire) : Base
  | .size => (timField.write z).length.bits | .times => wordNat z.1 | .leftOut => (uint z.1).reverse | _ => []
def b1 (z : TIMWire) := progress (begin (base z)) .transverse z.1 z.2.1
def b2 (z : TIMWire) := Function.update (b1 z) .leftOut ((uint (z.1+z.1*z.1)).reverse++b1 z .leftOut)
def b3 (z : TIMWire) := progress (begin (b2 z)) .longitudinal z.1 z.2.2.1
def b4 (z : TIMWire) := progress (begin (b3 z)) .matrix z.1 z.2.2.2.1
def limits (z : TIMWire) := z.2.2.2.2.1.bits++z.2.2.2.2.2.bits
def sectionData (l : List Fraction) (t : Bits) := uint l.length++(l.flatMap Fraction.bits++t)
def secM (z : TIMWire) := sectionData z.2.2.2.1 (limits z)
def secL (z : TIMWire) := sectionData z.2.2.1 (secM z)
def secT (z : TIMWire) := sectionData z.2.1 (secL z)
def pairsHeader : List (Instruction R) :=
  let n := WordExpr.input (Reg.aux Aux.times:R)
  emit .leftOut (by decide) (.uint (.bin .add n (.bin .mul n n)))
def nodes : WordExpr R := .bin .add (.bin .add (.input (.aux .times)) (.numeral 1)) (.input (.aux .size))
def finish : List (Instruction R) :=
  [.assign .count nodes,.pour (.aux .leftOut) [.text] (by decide) (by decide),.push .text false,.assign (.aux .label) (.constant [true])]
def finished (z : TIMWire) :=
  clean (Function.update (Function.update (b4 z) .leftOut []) .label [true])
    (false::((b4 z .leftOut).reverse++limits z)) (nodes.digits (clean (b4 z) (limits z) []))
end HYM072.DenseRows
