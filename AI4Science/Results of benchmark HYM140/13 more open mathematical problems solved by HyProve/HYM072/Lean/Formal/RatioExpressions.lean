import Formal.Rounding
import Formal.SourceGap

namespace HYM072
namespace BitArithmetic
open Encoding

/-- The numerator is represented by a difference of unsigned integers. -/
structure RatioExpr (I : Type) where
  pos : WordExpr I
  neg : WordExpr I
  den : WordExpr I

namespace RatioExpr
def ofWord (n : WordExpr I) : RatioExpr I := ⟨n,.numeral 0,.numeral 1⟩
def fraction (sign num den : WordExpr I) : RatioExpr I :=
  ⟨.bin .mul num (.bin .lt sign (.numeral 1)),.bin .mul num sign,den⟩
def swap (a : RatioExpr I) : RatioExpr I := ⟨a.neg,a.pos,a.den⟩
def add (a b : RatioExpr I) : RatioExpr I :=
  ⟨.bin .add (.bin .mul a.pos b.den) (.bin .mul b.pos a.den),
   .bin .add (.bin .mul a.neg b.den) (.bin .mul b.neg a.den),.bin .mul a.den b.den⟩
def mul (a b : RatioExpr I) : RatioExpr I :=
  ⟨.bin .add (.bin .mul a.pos b.pos) (.bin .mul a.neg b.neg),
   .bin .add (.bin .mul a.pos b.neg) (.bin .mul a.neg b.pos),.bin .mul a.den b.den⟩
def magnitude (a : RatioExpr I) : WordExpr I :=
  .bin .add (.bin .sub a.pos a.neg) (.bin .sub a.neg a.pos)
def signBit (a : RatioExpr I) : WordExpr I := .bin .lt a.pos a.neg
def eval (a : RatioExpr I) (x : I → ℕ) : ℚ := ((a.pos.eval x : ℚ)-a.neg.eval x)/a.den.eval x
end RatioExpr

def scaleExpression (terms : WordExpr I) (gap : RatioExpr I) : WordExpr I :=
  let d := WordExpr.bin .sub gap.pos gap.neg
  let n := WordExpr.bin .mul (.bin .mul (.numeral 8) terms) gap.den
  let c := WordExpr.bin .div (.bin .sub (.bin .add n d) (.numeral 1)) d
  .bin .add c (.bin .lt c (.numeral 1))

def repeatExpression (scale : WordExpr I) (w : RatioExpr I) : WordExpr I :=
  let n := WordExpr.bin .sub w.pos w.neg
  .bin .div (.bin .add (.bin .mul (.bin .mul (.numeral 2) scale) n) w.den)
    (.bin .mul (.numeral 2) w.den)

end BitArithmetic
end HYM072
