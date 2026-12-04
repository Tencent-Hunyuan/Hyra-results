import Formal.WeightedPinSystem

namespace HYM072
open Matrix
open scoped Kronecker ComplexOrder

theorem ancilla_site_paulis {m : ℕ} (i : Fin m) : atSite i ancillaA=localA i ∧ atSite i ancillaZ=pauliZ i := by
  sorry


theorem correctingTerm_tensors {n m : ℕ} (u : Fin n) (i : Fin m) (W v : ℝ) :
    correctingTerm u i W v = W • ((1 : QMatrix n) ⊗ₖ (localA i+(5/4:ℝ) • 1)) +
      v • (pauliZ u ⊗ₖ (pauliZ i+(3/5:ℝ) • 1)) := by
  sorry


theorem correctingTerm_lower {n m : ℕ} (u : Fin n) (i : Fin m) (W v ε : ℝ) (he : 0<ε)
    (hv : 0≤v) (hW : (4/5)^2*v^2/ε+(6/5)*v ≤ 2*(5/4)*W) :
    (correctingTerm u i W v + ε • 1).PosSemidef := by
  sorry


theorem transverse_global_decomposition {n m : ℕ} (D : QMatrix n) (u : Fin m → Fin n)
    (h : Fin m → ℝ) (W : ℝ) : transverseOutput D u h W + (5/4*W*m : ℝ) • 1 =
      transverseInput D u h ⊗ₖ (1 : QMatrix m) + ∑ i, correctingTerm (u i) i W (5/4*h i) := by
  sorry

end HYM072
