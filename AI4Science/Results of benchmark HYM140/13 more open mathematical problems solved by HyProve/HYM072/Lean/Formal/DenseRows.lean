import Formal.TIMInput
import Formal.SignedPacket
namespace HYM072.DenseRows
open Encoding BitArithmetic RegisterAction WeightSummary WeightedRecords PinRows
inductive Section | transverse | longitudinal | matrix deriving DecidableEq
def Section.pair : Section→Bool | .transverse => false | _ => true
def Section.record (k : Section) (n j : ℕ) (q : Fraction) : Entry :=
  match k with
  | .transverse => (⟨false,q.numerator,q.denominator,q.positive⟩,j+1,0)
  | .longitudinal => (q,0,j+1)
  | .matrix =>
    let i := j/n; let v := j%n
    let flag := (decide (i<v)).toNat
    (⟨q.negative,q.numerator*flag,q.denominator,q.positive⟩,(i+1)*flag,v+1)
def Section.layout (k : Section) : FieldLayout R :=
  let j := WordExpr.input (Reg.aux Aux.total:R); let n := WordExpr.input (Reg.aux Aux.times:R)
  let inc (e : WordExpr R) := WordExpr.bin .add e (.numeral 1)
  let u := WordExpr.bin .div j n; let v := WordExpr.bin .mod j n
  let flag := WordExpr.bin .lt u v
  let sg : FieldLayout R := if k=.transverse then .literal [false] else bitField
  let num : WordExpr R := if k=.matrix then .bin .mul (.input .num) flag else .input .num
  let tags : FieldLayout R := match k with
    | .transverse => .uint (inc j)
    | .longitudinal => .append (.uint (.numeral 0)) (.uint (inc j))
    | .matrix => .append (.uint (.bin .mul (inc u) flag)) (.uint (inc v))
  .append (.append sg (.append (.uint num) (.uint (.input .den)))) tags
def parseFraction : List (Instruction R) :=
  [.sign .text .sign (by decide),.uint .text .num (by decide),.uint .text .den (by decide)]
def saved (b : Base) (t : Bits) (q : Fraction) : Store R
  | .sign => [q.negative] | .num => wordNat q.numerator | .den => wordNat q.denominator
  | i => clean b t [] i
def Section.write (k : Section) : List (Instruction R) :=
  parseFraction++emit .leftOut (by decide) k.layout++SignedTotals.increase++eraseFields
def Section.bytes (k : Section) (n : ℕ) (xs : List Fraction) :=
  (xs.mapIdx (k.record n)).flatMap (code k.pair)
def progress (b : Base) (k : Section) (n : ℕ) (xs : List Fraction) : Base
  | .leftOut => (k.bytes n xs).reverse++b .leftOut | .total => wordNat xs.length | i => b i
def suffix (xs : List Fraction) (rest : Bits) (j : ℕ) := (xs.drop j).flatMap Fraction.bits++rest
end HYM072.DenseRows
