import Formal.Leakage

namespace HYM072
open Matrix WithLp
open scoped Kronecker Matrix.Norms.L2Operator

theorem leakage_gram {W I : Type*} [Fintype W] [Fintype I] [DecidableEq W] [DecidableEq I]
    (U : Matrix I W ℂ) (X : Matrix I I ℂ) (hu : Uᴴ*U=1) (hx : Xᴴ*X=1) :
    (outsideStep U X)ᴴ * outsideStep U X = 1-(Uᴴ*X*U)ᴴ*(Uᴴ*X*U) := by
  sorry


theorem compressed_flip_leakage {n M : ℕ} (u : Fin n) (v : Config n → Fin M → Mediator)
    (L : ℝ) (hL : 100 ≤ L) (s : Finset (Fin M))
    (unit : ∀ x i, ‖v x i‖ = 1) (near : ∀ x i, ‖v x i-basis00‖ ≤ 24/L)
    (same : ∀ x i, i ∉ s → v x i = v (flipBit u x) i) :
    let U := fibreIsometry fun x => ofLp (mediatorProduct (v x))
    let X := pauliX u ⊗ₖ (1 : Matrix (Fin M → Fin 4) (Fin M → Fin 4) ℂ)
    ‖outsideStep U X‖ ≤ 48*s.card/L := by
  sorry

end HYM072
