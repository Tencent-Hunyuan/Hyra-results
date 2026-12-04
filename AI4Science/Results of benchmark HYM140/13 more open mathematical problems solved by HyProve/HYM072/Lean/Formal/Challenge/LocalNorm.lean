import Formal.LocalNorm

namespace HYM072
open Matrix
open scoped Kronecker Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {J I E : Type*} [Fintype J] [DecidableEq J] [Nonempty J] [Fintype I] [DecidableEq I]
    [Nonempty I] [Fintype E] [DecidableEq E] [Nonempty E]

theorem norm_bound_of_gram (T : Matrix J J ℂ) (r : ℝ) (hr : 0≤r)
    (gram : ((r^2) • 1 - Tᴴ*T).PosSemidef) : ‖T‖ ≤ r := by
  sorry


theorem lifted_gram_norm (A : Matrix I I ℂ) (e : J ≃ I × E) (r : ℝ) (hr : 0≤r)
    (h : ((r^2) • 1-Aᴴ*A).PosSemidef) :
    ‖(A ⊗ₖ (1 : Matrix E E ℂ)).submatrix e e‖ ≤ r := by
  sorry


theorem fixed_interaction_gram : ((10:ℝ)^2 • (1 : Interaction)-fixedInteractionᴴ*fixedInteraction).PosSemidef := by
  sorry


theorem oriented_port_edge_bound (reverse : Bool) : ‖orientedPortEdge reverse E‖ ≤ 10 := by
  sorry

end HYM072
