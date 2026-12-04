import Formal.ManyFibres

namespace HYM072
open Matrix
open scoped ComplexOrder Kronecker

theorem chain_vector_split {m : ℕ} (v : Fin (m+1) → Fin 4 → ℂ) (x : ChainConfig (m+1)) :
    chainVector v x = vectorTensor (v 0) (chainVector (fun j => v j.succ)) (splitChain x) := by
  sorry


theorem chain_vector_unit {m : ℕ} (v : Fin m → Fin 4 → ℂ) (hv : ∀ j, star (v j) ⬝ᵥ v j=1) :
    star (chainVector v) ⬝ᵥ chainVector v=1 := by
  sorry


theorem many_fibre_order {m : ℕ} (A : Fin m → Matrix (Fin 4) (Fin 4) ℂ) (v : Fin m → Fin 4 → ℂ)
    (a : Fin m → ℝ) (L : ℝ) (hL : 0≤L) (hv : ∀ j, star (v j) ⬝ᵥ v j=1)
    (floor : ∀ j, (A j-a j • 1-L • (1-vectorProjector (v j))).PosSemidef) :
    (fibreSum A-(∑ j, a j) • 1-L • (1-vectorProjector (chainVector v))).PosSemidef := by
  sorry


theorem physical_many_fibre_order {m : ℕ} (L : ℝ) (hL : 100≤L) (p r : Fin m → Bool)
    (v : Fin m → Mediator) (hn : ∀ j, ‖v j‖=1) (hp : ∀ j, 0<v j 0)
    (hv : ∀ j, rawFibre L (bitValue (p j)) (bitValue (r j)) *ᵥ WithLp.ofLp (v j) =
      realMinimum (rawFibre L (bitValue (p j)) (bitValue (r j))) • WithLp.ofLp (v j)) :
    let A := fun j => fibreMatrix L (p j) (r j)
    (fibreSum A-(∑ j, matrixGround (A j)) • 1-
      L • (1-vectorProjector (chainVector (fun j => WithLp.ofLp (complexVector (v j)))))).PosSemidef := by
  sorry


theorem fibre_sum_hermitian {m : ℕ} (A : Fin m → Matrix (Fin 4) (Fin 4) ℂ)
    (ha : ∀ j, (A j).IsHermitian) : (fibreSum A).IsHermitian := by
  sorry


theorem fibre_sum_ground {m : ℕ} (A : Fin m → Matrix (Fin 4) (Fin 4) ℂ)
    (ha : ∀ j, (A j).IsHermitian) : matrixGround (fibreSum A)=∑ j, matrixGround (A j) := by
  sorry


theorem chain_vector_eigen {m : ℕ} (A : Fin m → Matrix (Fin 4) (Fin 4) ℂ) (v : Fin m → Fin 4 → ℂ)
    (a : Fin m → ℂ) (ha : ∀ j, A j *ᵥ v j=a j • v j) :
    fibreSum A *ᵥ chainVector v=(∑ j, a j) • chainVector v := by
  sorry

end HYM072
