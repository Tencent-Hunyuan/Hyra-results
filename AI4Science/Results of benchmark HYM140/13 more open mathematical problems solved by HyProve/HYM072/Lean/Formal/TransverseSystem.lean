import Formal.ProductPin
import Formal.Controlled
namespace HYM072
noncomputable def pinEmbedding (n m : ℕ) := fibreIsometry (fun _ : Config n => pinState m)

/-- No-field inputs retain their original rational thresholds. -/
def transverseThresholds (m : ℕ) (a b : ℚ) (W : ℕ) : ℚ × ℚ :=
  if m=0 then (a,b) else (a+(b-a)/8-5/4*W*m,b-(b-a)/8-5/4*W*m)

noncomputable def transverseResultEnergy {n m : ℕ} (D : QMatrix n) (u : Fin m → Fin n)
    (h : Fin m → ℚ) (W : ℕ) : ℝ :=
  if m=0 then matrixGround D else matrixGround (transverseOutput D u (fun i => (h i:ℝ)) W)
end HYM072
