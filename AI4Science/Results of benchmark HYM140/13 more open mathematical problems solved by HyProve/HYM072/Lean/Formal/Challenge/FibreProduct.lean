import Formal.FibreProduct

namespace HYM072
open WithLp
variable {M : ℕ}

theorem mediator_product_inner (v w : Fin M → Mediator) :
    inner ℝ (mediatorProduct v) (mediatorProduct w) = ∏ i, inner ℝ (v i) (w i) := by
  sorry


theorem mediator_product_unit (v : Fin M → Mediator) (h : ∀ i, ‖v i‖ = 1) :
    ‖mediatorProduct v‖ = 1 := by
  sorry


theorem mediator_product_leakage (L : ℝ) (hL : 100 ≤ L) (s : Finset (Fin M))
    (v w : Fin M → Mediator) (hv : ∀ i, ‖v i‖ = 1) (hw : ∀ i, ‖w i‖ = 1)
    (dv : ∀ i, ‖v i-basis00‖ ≤ 24/L) (dw : ∀ i, ‖w i-basis00‖ ≤ 24/L)
    (outside : ∀ i ∉ s, v i = w i) :
    let x := mediatorProduct v
    let y := mediatorProduct w
    0 ≤ 1-inner ℝ x y ∧ 1-inner ℝ x y ≤ 1152*s.card/L^2 ∧
      ‖(Submodule.span ℝ {y})ᗮ.starProjection x‖ ≤ 48*s.card/L := by
  sorry

end HYM072
