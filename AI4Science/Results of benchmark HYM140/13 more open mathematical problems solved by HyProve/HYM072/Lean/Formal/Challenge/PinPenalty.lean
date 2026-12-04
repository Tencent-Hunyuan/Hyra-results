import Formal.PinPenalty

namespace HYM072
open Matrix
open scoped Kronecker ComplexOrder
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem edge_positive (h : Interaction) (hp : h.PosSemidef) (e : V × V) :
    (edgeOp h e).PosSemidef := by
  sorry


theorem anchor_penalty_gap (r s f : ℝ) (hf : f < 0) (hsep : 5/4 < r-s-f)
    (S a p n : ℕ) :
    (anchorPenalty r s f S a p n - (pinGap r s f * S) • outsidePin S a p n).PosSemidef := by
  sorry

end HYM072
