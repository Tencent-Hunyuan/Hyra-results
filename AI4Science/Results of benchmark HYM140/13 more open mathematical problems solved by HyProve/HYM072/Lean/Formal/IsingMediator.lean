import Formal.WorkFibres
import Formal.TransverseSystem
namespace HYM072
open Matrix

def isingField (f d : ℚ) := f*(d^2-1)
def isingCoupling (f d : ℚ) := f*d
noncomputable def isingSign (a b : Bool) : ℝ := (spinSign a+spinSign b)/2

/-- A transverse-field mediator with equal, nonnegative ZZ couplings to two endpoints. -/
noncomputable def isingFibre (f d t : ℝ) : Matrix Bool Bool ℂ := fun x y =>
  if x=y then ((2*f*d*t*spinSign x:ℝ):ℂ) else (-(f*(d^2-1)):ℝ)

def isingFloor (f d t : ℝ) := -(f*(d^2-1)+2*f*t^2)
noncomputable def isingAmplitude (d t : ℝ) (b : Bool) :=
  (d-t*spinSign b)/(Real.sqrt 2*Real.sqrt (d^2+t^2))
end HYM072
