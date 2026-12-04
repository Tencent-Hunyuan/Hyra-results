import Formal.ChainTheorem

namespace HYM072
open Matrix WithLp
open scoped Matrix.Norms.L2Operator

theorem lemma_three_five (L : ℝ) (hL : 100 ≤ L) :
    ‖effectiveChain L-idealChain L‖ ≤ 80000/L^4 ∧
    (∀ p r (E : ℝ) (w : Fin 4 → ℂ), w ≠ 0 → fibreMatrix L p r *ᵥ w = (E:ℂ) • w →
      E ≠ matrixGround (fibreMatrix L p r) → matrixGround (fibreMatrix L p r)+L ≤ E) ∧
    ∃ ψ : Bool → Bool → CMediator,
      (∀ p r, IsFibreGround L p r (ψ p r) ∧ ∀ w, IsFibreGround L p r w → w=ψ p r) ∧
      ∀ p r q s, ∃ a : ℝ, inner ℂ (ψ q s) (ψ p r) = (a:ℂ) ∧
        0 ≤ 1-a ∧ 1-a ≤ 1152/L^2 ∧ ‖(Submodule.span ℂ {ψ q s})ᗮ.starProjection (ψ p r)‖ ≤ 48/L := by
  sorry

end HYM072
