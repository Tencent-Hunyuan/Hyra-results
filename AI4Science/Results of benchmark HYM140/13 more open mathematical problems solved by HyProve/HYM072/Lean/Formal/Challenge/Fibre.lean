import Formal.Fibre

namespace HYM072
open Matrix

theorem realMin_le_diag (A : Matrix (Fin 4) (Fin 4) ℝ) (i : Fin 4) :
    realMinimum A ≤ A i i := by
  sorry


theorem raw_fibre_symmetric (L p r : ℝ) : (rawFibre L p r).IsHermitian := by
  sorry


theorem low_eigenvector_concentrates (L E : ℝ) (hL : 100 ≤ L) (hE : E ≤ -L+9)
    (p r : Bool) (v : Fin 4 → ℝ) (hv : v ≠ 0)
    (he : rawFibre L (bitValue p) (bitValue r) *ᵥ v = E • v) :
    v 0 ≠ 0 ∧ (∀ i, |v i| ≤ |v 0|) ∧ ∀ i ≠ 0, |v i| ≤ (6/L)*|v 0| := by
  sorry


theorem fibre_minimum_vector (L : ℝ) (hL : 100 ≤ L) (p r : Bool) :
    let A := rawFibre L (bitValue p) (bitValue r)
    ∃ v : Fin 4 → ℝ, v 0 = 1 ∧ A *ᵥ v = realMinimum A • v ∧
      (∀ i, |v i| ≤ 1) ∧ ∀ i ≠ 0, |v i| ≤ 6/L := by
  sorry


theorem fibre_ground_expansion (L : ℝ) (hL : 100 ≤ L) (p r : Bool) :
    |realMinimum (rawFibre L (bitValue p) (bitValue r)) -
      chainTarget L (bitValue p) (bitValue r)| ≤ 80000/L^4 := by
  sorry


theorem fibre_spectral_gap (L : ℝ) (hL : 100 ≤ L) (p r : Bool) (E : ℝ)
    (w : Fin 4 → ℝ) (hw : w ≠ 0)
    (hew : rawFibre L (bitValue p) (bitValue r) *ᵥ w = E • w)
    (hneq : E ≠ realMinimum (rawFibre L (bitValue p) (bitValue r))) :
    realMinimum (rawFibre L (bitValue p) (bitValue r)) + L ≤ E := by
  sorry

end HYM072
