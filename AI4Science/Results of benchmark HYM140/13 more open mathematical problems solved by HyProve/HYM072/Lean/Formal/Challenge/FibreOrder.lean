import Formal.FibreOrder

namespace HYM072
open Matrix WithLp
open scoped ComplexOrder
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

theorem projector_action (v w : I → ℂ) :
    vectorProjector v *ᵥ w = (star v ⬝ᵥ w) • v := by
  sorry


theorem projector_hermitian (v : I → ℂ) : (vectorProjector v).IsHermitian := by
  sorry


theorem ground_projector_gap (A : Matrix I I ℂ) (ha : A.IsHermitian) (L : ℝ) (v : I → ℂ)
    (hv : star v ⬝ᵥ v=1) (ev : A *ᵥ v=(matrixGround A:ℂ) • v)
    (line : ∀ w : I → ℂ, A *ᵥ w=(matrixGround A:ℂ) • w → ∃ c : ℂ, w=c • v)
    (gap : ∀ t : ℝ, ∀ w : I → ℂ, w≠0 → A *ᵥ w=(t:ℂ) • w → t≠matrixGround A → matrixGround A+L≤t) :
    (A-(matrixGround A) • 1-L • (1-vectorProjector v)).PosSemidef := by
  sorry


theorem physical_fibre_order (L : ℝ) (hL : 100≤L) (p r : Bool) (v : Mediator)
    (hn : ‖v‖=1) (h₀ : 0<v 0)
    (hv : rawFibre L (bitValue p) (bitValue r) *ᵥ ofLp v =
      realMinimum (rawFibre L (bitValue p) (bitValue r)) • ofLp v) :
    let A := fibreMatrix L p r
    (A-matrixGround A • 1-L • (1-vectorProjector (ofLp (complexVector v)))).PosSemidef := by
  sorry

end HYM072
