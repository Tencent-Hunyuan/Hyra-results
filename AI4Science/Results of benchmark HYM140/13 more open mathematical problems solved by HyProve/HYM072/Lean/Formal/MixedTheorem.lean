import Formal.MixNominal
import Formal.ExternalPin
namespace HYM072
open Matrix
def pinEdgeCount (S a p n : ℕ) := S^2+S*(a+p+n)
noncomputable def pinOffset (S a p n : ℕ) (r s f : ℝ) : ℝ := pinEdgeCount S a p n*(s+f)+nominalOffset a p n r s f

def mixedPinScale (a p n : ℕ) (r s f ε : ℚ) : ℕ :=
  let γ := min (r-s-f-5/4) (-2*f)
  let Δ := a*r+p*((r+3/4+s+f)/2)+n*s
  let B := a*(5/4)+p*((r+3/4-s-f)/2)-n*f
  ⌈(-(s+f)*(a+p+n:ℕ)+|Δ|+B+p/ε+1)/γ⌉₊
end HYM072
