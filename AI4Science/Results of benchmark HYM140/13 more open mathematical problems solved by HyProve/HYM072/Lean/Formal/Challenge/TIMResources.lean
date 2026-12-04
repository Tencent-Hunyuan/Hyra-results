import Formal.TIMResources

namespace HYM072

theorem mediator_scale_resource {n : ℕ} (p : PauliListing n) (g : ℚ) (A : ℕ) (hg : 0<g)
    (f : p.fields.length≤A) (m : p.bonds.length≤A) (ginv : 1/g≤A)
    (hf : ∀ z∈p.fields,|z.1|≤A) (hz : ∀ z∈p.bonds,|z.1|≤A) :
    signedScale p.bonds.length (isingBudget p) g≤mediatorScaleBound A := by
  sorry


theorem mediator_listing_resources {n : ℕ} (p : PauliListing n) (d A : ℕ) (dpos : 1≤d) (ds : d≤mediatorScaleBound A)
    (f : p.fields.length≤A) (m : p.bonds.length≤A) (hf : ∀ z∈p.fields,|z.1|≤A) (hz : ∀ z∈p.bonds,|z.1|≤A) :
    let y := antiferroListing p d
    y.fields.length≤2*A ∧ y.bonds.length≤3*A ∧ isingBudget y≤mediatorMassBound A := by
  sorry


theorem pin_weight_resource (m A Y : ℕ) (B g : ℚ) (ma : m≤2*A) (bp : 0≤B) (by' : B≤2*Y) (hg : 0<g) (inv : 1/g≤A) :
    commonPinWeight m B (g/16)≤1+128*(A+1)^2*(Y+1)^2+2*Y := by
  sorry


theorem signed_description_resources {n : ℕ} (p : PauliListing n) (a b : ℚ) (A : ℕ) (size : n≤A) (ab : a<b)
    (f : p.fields.length≤A) (m : p.bonds.length≤A) (ginv : 1/(b-a)≤A)
    (hf : ∀ z∈p.fields,|z.1|≤A) (hz : ∀ z∈p.bonds,|z.1|≤A) :
    let z := signedDescription p a b
    let w := boundedWeightWire z.listing z.lower z.upper
    w.1≤finalTIMQubitBound A ∧ w.2.1.length+w.2.2.1.length≤9*A ∧
      isingBudget z.listing≤finalTIMMassBound A := by
  sorry


theorem dense_TIM_listing_resources {n : ℕ} (J : Fin n→Fin n→ℚ) (t g : Fin n→ℚ) (A : ℕ)
    (hn : n+1≤A) (hJ : ∀ i j,|J i j|≤A) (ht : ∀ i,|t i|≤A) (hg : ∀ i,|g i|≤A) :
    let p := timListing (anchorJ J g) (anchorT t)
    p.fields.length≤A^2 ∧ p.bonds.length≤A^2 ∧ (∀ z∈p.fields,|z.1|≤A) ∧ ∀ z∈p.bonds,|z.1|≤A := by
  sorry

end HYM072
