import Formal.Controlled

namespace HYM072
open Matrix WithLp
open scoped Kronecker Matrix.Norms.L2Operator
variable {W I : Type*} [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]

theorem fibre_compression (v : W → I → ℝ) (A : Matrix W W ℂ) (x y : W) :
    ( (fibreIsometry v)ᴴ * (A ⊗ₖ (1 : Matrix I I ℂ)) * fibreIsometry v) x y =
      A x y * ((inner ℝ (toLp 2 (v x)) (toLp 2 (v y)) : ℝ) : ℂ) := by
  sorry


theorem fibre_isometry_columns (v : W → I → ℝ) (hv : ∀ x, ‖toLp 2 (v x)‖ = 1) :
    (fibreIsometry v)ᴴ * fibreIsometry v = 1 := by
  sorry


theorem weighted_flip_norm {n : ℕ} (u : Fin n) (f : Config n → ℂ) :
    ‖diagonal f * pauliX u‖ = ‖f‖ := by
  sorry


theorem compressed_flip_difference {n M : ℕ} (u : Fin n) (v : Config n → Fin M → Mediator)
    (L : ℝ) (hL : 100 ≤ L) (s : Finset (Fin M))
    (unit : ∀ x i, ‖v x i‖ = 1) (near : ∀ x i, ‖v x i-basis00‖ ≤ 24/L)
    (same : ∀ x i, i ∉ s → v x i = v (flipBit u x) i) :
    let V := fibreIsometry fun x => ofLp (mediatorProduct (v x))
    ‖Vᴴ * (pauliX u ⊗ₖ (1 : Matrix (Fin M → Fin 4) (Fin M → Fin 4) ℂ)) * V - pauliX u‖
      ≤ 1152*s.card/L^2 := by
  sorry

end HYM072
