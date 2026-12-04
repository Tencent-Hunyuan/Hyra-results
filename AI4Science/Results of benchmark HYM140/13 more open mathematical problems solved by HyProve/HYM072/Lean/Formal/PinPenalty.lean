import Formal.Anchors
namespace HYM072
abbrev PinVertex (S a p n : ℕ) := PinZero S a p ⊕ PinOne S n

def anchorPair {S a p n : ℕ} (e : PinEdges S a p n) :
    PinVertex S a p n × PinVertex S a p n :=
  (.inl (pinEndpoints e).1,.inr (pinEndpoints e).2)

noncomputable def anchorPenalty (r s f : ℝ) (S a p n : ℕ) :
    Matrix (Spin (PinVertex S a p n)) (Spin (PinVertex S a p n)) ℂ :=
  ∑ e : PinEdges S a p n, edgeOp (palette r s f - (s+f) • 1) (anchorPair e)

def goodAnchor {S a p n : ℕ} (x : Spin (PinVertex S a p n)) : Prop :=
  (∀ i, x (.inl i) = false) ∧ ∀ i, x (.inr i) = true

noncomputable def outsidePin (S a p n : ℕ) :
    Matrix (Spin (PinVertex S a p n)) (Spin (PinVertex S a p n)) ℂ :=
  by classical exact Matrix.diagonal fun x => if goodAnchor x then 0 else 1
end HYM072
