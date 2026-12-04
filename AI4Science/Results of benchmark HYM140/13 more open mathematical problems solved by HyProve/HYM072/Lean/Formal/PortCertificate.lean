import Formal.PlacedPort
import Formal.PortResources
import Formal.RatHeight
namespace HYM072
open Polynomial
/-- A polynomial for the integer height bound of a fixed arithmetic expression. -/
noncomputable def OffsetFormula.poly (q : OffsetFormula) (p : Polynomial ℕ) : Polynomial ℕ :=
  match q with
  | .input _ => p
  | .const n => C (n+1)
  | .neg a | .inv a => a.poly p
  | .add a b | .mul a b => a.poly p*b.poly p

/-- Vertex count, edge count and offset encoding length for dyadic precision b. -/
noncomputable def portResourcePolys : Polynomial ℕ × Polynomial ℕ × Polynomial ℕ :=
  let b : Polynomial ℕ := X
  let d := 512*b
  let e := 128*b
  let a := d^2+1+11*d
  let h := 4*e*(a^2+d^2)+6*e*d*a
  let l := 2*e*d*a+102+32*h
  let s := 2*((13+b)*l+1)
  let edge := s^2+s*l+l+2
  let input := 1+d+(d^2+1)+11*d+e+edge+l
  (2+2*s+l,edge,2*portOffsetFormula.poly input+7)
end HYM072
