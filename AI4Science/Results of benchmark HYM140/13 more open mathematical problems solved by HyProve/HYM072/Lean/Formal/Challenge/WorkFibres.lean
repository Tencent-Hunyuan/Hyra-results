import Formal.WorkFibres

namespace HYM072
open Matrix WithLp
open scoped ComplexOrder Kronecker
variable {W I : Type*} [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]

theorem work_fibres_hermitian (H : W → Matrix I I ℂ) (hh : ∀ s, (H s).IsHermitian) :
    (workFibres H).IsHermitian := by
  sorry


theorem work_fibres_action (H : W → Matrix I I ℂ) (v : W × I → ℂ) (s : W) (i : I) :
    (workFibres H *ᵥ v) (s,i) = (H s *ᵥ (fun j => v (s,j))) i := by
  sorry


theorem work_fibres_pos (H : W → Matrix I I ℂ) (hh : ∀ s, (H s).PosSemidef) :
    (workFibres H).PosSemidef := by
  sorry


theorem work_projectors (v : W → I → ℝ) :
    workFibres (fun s => vectorProjector (fun j => (v s j:ℂ))) =
      fibreIsometry v*(fibreIsometry v)ᴴ := by
  sorry


theorem work_fibre_floor (H : W → Matrix I I ℂ) (v : W → I → ℝ) (a : W → ℝ) (L : ℝ)
    (h : ∀ s, (H s-a s • 1-L • (1-vectorProjector (fun j => (v s j:ℂ)))).PosSemidef) :
    (workFibres H-diagonal (fun s => (a s:ℂ)) ⊗ₖ (1 : Matrix I I ℂ)-
      L • (1-fibreIsometry v*(fibreIsometry v)ᴴ)).PosSemidef := by
  sorry


theorem work_fibres_ground_columns (H : W → Matrix I I ℂ) (v : W → I → ℝ) (a : W → ℝ)
    (hv : ∀ s, H s *ᵥ (fun j => (v s j:ℂ)) = (a s:ℂ) • (fun j => (v s j:ℂ))) :
    workFibres H*fibreIsometry v=fibreIsometry v*diagonal (fun s => (a s:ℂ)) := by
  sorry

end HYM072
