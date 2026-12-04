import Formal.SignedIsing
import Formal.Longitudinal
namespace HYM072
open Matrix
noncomputable def signPhase {n : ℕ} (t : Fin n→ℚ) (x : Config n) : ℂ :=
  ∏ i, if 0<t i then zSign i x else 1
noncomputable def transverseGauge {n : ℕ} (t : Fin n→ℚ) := diagonal (signPhase t)
end HYM072
