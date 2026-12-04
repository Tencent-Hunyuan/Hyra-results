import Formal.Affine

namespace HYM072


theorem affine_identity (x : EnergyWindow) : AffineEstimate.identity.Fits x x := by
  sorry

theorem affine_compose (f g : AffineEstimate) (x y z : EnergyWindow)
    (hf : f.Fits x y) (hg : g.Fits y z) : (f.thenStep g).Fits x z := by
  sorry

theorem affine_preserves_decision (f : AffineEstimate) (x y : EnergyWindow)
    (hf : f.Fits x y) : (x.energy ≤ x.lower → y.energy ≤ y.lower) ∧
    (x.upper ≤ x.energy → y.upper ≤ y.energy) := by
  sorry

theorem affine_gap (f : AffineEstimate) (x y : EnergyWindow) (hf : f.Fits x y)
    (budget : f.error ≤ f.scale*(x.upper-x.lower)/8) :
    3/4*f.scale*(x.upper-x.lower) ≤ y.upper-y.lower := by
  sorry

theorem affine_iterate (x : ℕ → EnergyWindow) (f : ℕ → AffineEstimate)
    (h : ∀ i, (f i).Fits (x i) (x (i+1))) (k : ℕ) :
    (Nat.rec (motive := fun _ => AffineEstimate) AffineEstimate.identity (fun i acc => acc.thenStep (f i)) k).Fits (x 0) (x k) := by
  sorry

theorem affine_inverse_gap (f : AffineEstimate) (x y : EnergyWindow) (hf : f.Fits x y)
    (budget : f.error ≤ f.scale*(x.upper-x.lower)/8)
    (p q : ℝ) (hp : 0 < p) (hq : 0 < q)
    (hscale : 1/p ≤ f.scale) (hgap : 1/q ≤ x.upper-x.lower) :
    1 / (2*(1+p)*(1+q)) ≤ y.upper-y.lower := by
  sorry

end HYM072
