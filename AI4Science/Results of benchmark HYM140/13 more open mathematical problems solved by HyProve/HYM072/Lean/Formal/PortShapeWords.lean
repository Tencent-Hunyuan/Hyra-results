import Formal.RectangleWords
import Formal.CalibrationStages
import Formal.RatHeight
namespace HYM072.PortEdgeRows
open BitArithmetic RegisterAction Encoding

structure ShapeInput (I : Type) where
  den : WordExpr I
  x : WordExpr I
  z : WordExpr I
  plus : WordExpr I
  minus : WordExpr I
  precision : WordExpr I

def pinWords (a d e : WordExpr I) : RatioExpr I :=
  let mul := WordExpr.bin (I:=I) .mul
  let add := WordExpr.bin (I:=I) .add
  let q := mul (.numeral 4) e
  ⟨mul q (mul a a),add (mul q (mul d d)) (mul (mul (mul (.numeral 6) e) d) a),.numeral 1⟩

def pinCopies (negativePins : Bool) (c : RatioExpr I) : WordExpr I :=
  let sign := WordExpr.bin .lt c.pos c.neg
  let k := if negativePins then WordExpr.bin .add (.numeral 2) sign else .bin .add (.numeral 9) (.bin .mul (.numeral 4) sign)
  .bin .mul k c.magnitude

def shapeWords (s : ShapeInput I) : Counts (WordExpr I) :=
  let e := WordExpr.bin .mul (.numeral 128) s.precision
  let add := WordExpr.bin (I:=I) .add
  let mul := WordExpr.bin (I:=I) .mul
  let t := mul (mul (.numeral 2) e) s.den
  let tx := mul t s.x
  let tz := mul t s.z
  let x := pinWords s.x s.den e
  let z := pinWords s.z s.den e
  let px := pinCopies false x
  let pz := pinCopies false z
  let nx := pinCopies true x
  let nz := pinCopies true z
  let a := add tx tz
  let p := add (add s.plus px) pz
  let n := add (add s.minus nx) nz
  let S := add (add (add (mul (.numeral 6) a) (mul (.numeral 5) p)) (mul (.numeral 22) n))
    (add (mul (mul (.numeral 2) p) s.precision) (.numeral 2))
  ⟨S,tx,tz,s.plus,px,pz,s.minus,nx,nz⟩

def ShapeInput.matches (s : ShapeInput I) (v : I → ℕ) (c : PortSettings) (b : ℕ) : Prop :=
  s.den.eval v=c.den ∧ s.x.eval v=c.xNum ∧ s.z.eval v=c.zNum ∧ s.plus.eval v=c.plus ∧ s.minus.eval v=c.minus ∧ s.precision.eval v=b
end HYM072.PortEdgeRows
