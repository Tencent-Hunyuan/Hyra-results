import Formal.PortArithmeticWords
import Formal.TransverseSystem
import Formal.AffineFields
namespace HYM072.PinArithmetic
open Encoding BitArithmetic OffsetFormula

/-- Inputs are the active field count, the bound on each unscaled field,
the two source thresholds and the selected pin. -/
def pinFormula : OffsetFormula :=
  let m := input 0
  let g := (input 3).sub (input 2)
  -- After substituting B = 5 hmax / 4 the two coefficients are 16/5 and 3/5.
  let h := input 1
  ((((const 16).mul (m.mul h.sq)).div g).add ((const 3).mul h)).div (const 5)
def thresholdFormula (upper : Bool) : OffsetFormula :=
  let eps := ((input 3).sub (input 2)).div (const 8)
  let shift := ((((const 5).mul (input 4)).mul (input 0)).div (const 4))
  let shifted := (input (if upper then 3 else 2)).sub shift
  if upper then shifted.sub eps else shifted.add eps

def outputFraction (r : RatioExpr I) (s : I → Bits) : Fraction :=
  let v := fun i => value (s i)
  if d : 0<r.den.eval v then r.toFraction v d else fractionOf 0

def scaledFraction (q : Fraction) : Fraction :=
  ⟨q.negative,5*q.numerator,4*q.denominator,Nat.mul_pos (by decide) q.positive⟩

end HYM072.PinArithmetic
