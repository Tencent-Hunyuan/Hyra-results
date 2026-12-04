import Formal.PortCertificate
import Formal.OccurrenceGraph
namespace HYM072
open Polynomial
/-- Budget in bits for a rational expression evaluated with binary integer arithmetic. -/
def OffsetFormula.exponent (b : ℕ) : OffsetFormula → ℕ
  | .input _ => b
  | .const n => n+1
  | .neg a | .inv a => a.exponent b
  | .add a c | .mul a c => a.exponent b+c.exponent b

noncomputable def OffsetFormula.exponentPoly (p : Polynomial ℕ) : OffsetFormula → Polynomial ℕ
  | .input _ => p
  | .const n => C (n+1)
  | .neg a | .inv a => a.exponentPoly p
  | .add a c | .mul a c => a.exponentPoly p+c.exponentPoly p

open OffsetFormula in
def thresholdExpression (upper : Bool) : OffsetFormula :=
  let L := ((const 11).mul (input 0)).div (const 2)
  let α := ((const 16).mul (L.sq.mul L)).inv
  let η := (α.mul ((input 3).sub (input 2))).div (const 16)
  if upper then ((input 1).add (α.mul (input 3))).sub η
  else ((input 1).add (α.mul (input 2))).add η
end HYM072
