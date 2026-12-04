import Formal.FieldWriter
import Formal.Expansion

set_option backward.isDefEq.respectTransparency false
namespace HYM072
namespace BitArithmetic
open Encoding

inductive FractionPart | sign | numerator | denominator deriving DecidableEq,Fintype
def fractionWords (a : Fraction) : FractionPart → Bits
  | .sign => [a.negative]
  | .numerator => (payload a.numerator).reverse
  | .denominator => (payload a.denominator).reverse

def fractionExpr (i : J) : RatioExpr (J × FractionPart) :=
  RatioExpr.fraction (.input (i,.sign)) (.input (i,.numerator)) (.input (i,.denominator))

inductive AffinePort | offset | scale | error | lower | upper deriving DecidableEq,Fintype

def affineExpr (upper : Bool) : RatioExpr (AffinePort × FractionPart) :=
  let read := fractionExpr (J:=AffinePort)
  let t := read (if upper then .upper else .lower)
  let delta := read .error
  ((read .offset).add ((read .scale).mul t)).add (if upper then delta.swap else delta)

def affineLayout : FieldLayout (AffinePort × FractionPart) :=
  .append (affineExpr false).layout (affineExpr true).layout

def RatioExpr.toFraction (r : RatioExpr I) (x : I → ℕ) (h : 0<r.den.eval x) : Fraction :=
  ⟨decide (r.pos.eval x<r.neg.eval x),r.magnitude.eval x,r.den.eval x,h⟩

end BitArithmetic
end HYM072
