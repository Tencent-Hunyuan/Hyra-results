import Formal.SignedSettings
namespace HYM072.SignedTotals
open Encoding BitArithmetic RegisterAction WeightSummary WeightedRecords PinRows

inductive Kind | single | mediator | old | left | right deriving DecidableEq

def Kind.inputPair : Kind → Bool | .single => false | _ => true
def Kind.outputPair : Kind → Bool | .single | .mediator => false | _ => true
def Kind.dest : Kind → Aux | .single | .mediator => .leftOut | .old => .rightOut | .left => .label | .right => .out
def Kind.factor (k : Kind) (sign : Bool) (d : ℕ) : ℕ :=
  match k with
  | .single => 1
  | .old => (!sign).toNat
  | .mediator => sign.toNat*(d*d-1)
  | .left | .right => sign.toNat*d
def Kind.record (k : Kind) (n d j : ℕ) (e : Entry) : Entry :=
  let q : Fraction := ⟨false,e.1.numerator*k.factor e.1.negative d,e.1.denominator,e.1.positive⟩
  match k with
  | .single => (q,e.2.1,0)
  | .mediator => (q,n+j,0)
  | .old => (q,e.2)
  | .left => (q,e.2.1,n+j)
  | .right => (q,e.2.2,n+j)
def Kind.factorWord (k : Kind) : WordExpr R :=
  let d := WordExpr.input (Reg.aux Aux.scale:R)
  match k with
  | .single => .numeral 1
  | .old => .bin .lt (.input .sign) (.numeral 1)
  | .mediator => .bin .mul (.input .sign) (.bin .sub (.bin .mul d d) (.numeral 1))
  | .left | .right => .bin .mul (.input .sign) d
def Kind.layout (k : Kind) : FieldLayout R :=
  let q : FieldLayout R := .append (.literal [false]) (.append (.uint (.bin .mul (.input .num) k.factorWord)) (.uint (.input .den)))
  let u : FieldLayout R := .uint (.input .u)
  let v : FieldLayout R := .uint (.input .v)
  let w : FieldLayout R := .uint current
  .append q (match k with
    | .single => u | .mediator => w | .old => .append u v | .left => .append u w | .right => .append v w)
def Kind.write (k : Kind) := emit k.dest (by cases k <;> decide) k.layout
def increase : List (Instruction R) := storeUInt (.aux .tmp) (.aux .total) (by decide : (Reg.aux Aux.tmp:R)≠.aux .total)
  (.bin .add (.input (.aux .total)) (.numeral 1))
def writeStep (pair : Bool) := if pair then Kind.mediator.write++Kind.old.write++Kind.left.write++Kind.right.write++increase else Kind.single.write
def Kind.bytes (k : Kind) (n d : ℕ) (xs : List Entry) :=
  (xs.mapIdx (k.record n d)).flatMap (code k.outputPair)
def progress (p : Bool) (b : Base) (n d : ℕ) (xs : List Entry) : Base
  | .leftOut => ((if p then Kind.mediator else Kind.single).bytes n d xs).reverse++b .leftOut
  | .rightOut => if p then (Kind.old.bytes n d xs).reverse++b .rightOut else b .rightOut
  | .label => if p then (Kind.left.bytes n d xs).reverse++b .label else b .label
  | .out => if p then (Kind.right.bytes n d xs).reverse++b .out else b .out
  | .total => if p then wordNat xs.length else b .total
  | i => b i
end HYM072.SignedTotals
