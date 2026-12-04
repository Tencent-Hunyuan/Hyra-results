import Formal.IsingCouplings

namespace HYM072
open Matrix
open scoped Kronecker

theorem ising_physical_couplings {n m : ℕ} (T : QMatrix n) (f : Fin m→ℝ) (d : ℝ) (u v : Fin m→Fin n) :
    isingPhysical T f d u v=isingEdges T f d u v := by
  sorry


theorem transverse_sign_gauge {n : ℕ} (t : Fin n→ℚ) :
    let U := transverseGauge t
    Uᴴ*U=1 ∧ U*Uᴴ=1 ∧ (∀ z : Config n→ℂ,Uᴴ*diagonal z*U=diagonal z) ∧
    ∀ i, Uᴴ*((t i:ℝ) • pauliX i)*U= -((|t i|:ℚ):ℝ) • pauliX i := by
  sorry

end HYM072
